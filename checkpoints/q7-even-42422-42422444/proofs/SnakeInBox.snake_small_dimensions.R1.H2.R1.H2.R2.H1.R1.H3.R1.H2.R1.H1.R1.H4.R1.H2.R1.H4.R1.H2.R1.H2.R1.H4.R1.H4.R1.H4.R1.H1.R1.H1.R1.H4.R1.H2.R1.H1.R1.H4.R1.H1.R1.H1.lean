import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33005 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 8633895976193365557292) (lf 15369347237) (lf 15369347237)) (node (lf 129206509478091) (lf 9150611998930776129622) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 130849266253844) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1026922978950807610) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3020251173) (lf 8265096207105371308084) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898670224) (lf 101164196724744) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 972878685319921696) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 1144039658134208523) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 9372062982216054931510) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973385241) (lf 1071957875511640072) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 8855491081263790243864) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844192430) (lf 126458870415456) (lf 105015844192430) (lf 105015844192430)) (node (lf 1585320401457315872) (lf 8781415867995595816972) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211))) (node (node (node (lf 1335431) (lf 963853892201398296) (lf 1335431) (lf 1335431)) (node (lf 12282290339) (lf 8265060173910305767468) (lf 12282290339) (lf 12282290339)) (node (lf 1495239061920104516) (lf 9150666044325327929434) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207784521898) (lf 882806692101259286) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 139275) (lf 15436177510) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 8486484157588052852788) (lf 4228259887) (lf 4228259887)) (node (lf 8043744303020015894674) (lf 5903651732698609958920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 828755800930730020) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 8412526029114077249560) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505339063) (lf 8265123232001670463546) (lf 135802505339063) (lf 135802505339063)) (node (lf 1117015867454570708) (lf 7674755336560062316552) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 999917876880851032) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 8486313007608072929308) (lf 6375612447) (lf 6375612447)) (node (lf 6778626117) (lf 139653681234026) (lf 6778626117) (lf 6778626117)) (node (lf 7181475939) (lf 7674755338759085572108) (lf 7181475939) (lf 7181475939)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 9150638997438796218412) (lf 12416491657) (lf 12416491657)) (node (lf 6376005711) (lf 8855491123045232099428) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 8191327228716233981974) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1140957193) (lf 963886877550231636) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 9150620987438333214772) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 8191075019440519381000) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 1071957877524906022) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945329673) (lf 131951596797976) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 123158993305676) (lf 16711622839) (lf 16711622839)) (node (lf 122060489244874) (lf 76970511728652) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 909834881834991684) (lf 3211553) (lf 3211553))) (node (node (lf 88521156264080) (lf 131951865233436) (lf 88521156264080) (lf 88521156264080)) (node (lf 1026937276964839556) (lf 8634040113371674230868) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603336999258325028) (lf 855771894291628052) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391845))) (node (node (node (lf 1122313) (lf 981883683873701940) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 116560312827956) (lf 129204361732267) (lf 129204361732267)) (node (lf 6510223439) (lf 5903588682303826657288) (lf 6510223439) (lf 6510223439)) (node (lf 7584211025) (lf 972862187813519386) (lf 7584211025) (lf 7584211025))) (node (node (lf 14026940553) (lf 1026940570868416602) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 765686708141637640) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310257855) (lf 882806693846089776) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 972878685320454280) (lf 8265105198911463276568) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 104466155389082) (lf 119861129461846) (lf 104466155389082) (lf 104466155389082)) (node (lf 140202833862871) (lf 7453178237092054122508) (lf 140202833862871) (lf 140202833862871)) (node (lf 3424565) (lf 8191327257303536304202) (lf 3424565) (lf 3424565))) (node (node (lf 12013854883) (lf 9150593952646429409308) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 9150639019429028773972) (lf 5973352517) (lf 5973352517)) (node (lf 135255904018658) (lf 96761721258004) (lf 135255904018658) (lf 135255904018658)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3506559) (lf 548875) (lf 548875)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 129206509461699) (lf 9150666042126304673878) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098570) (lf 828750302432985110) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 95117487743109) (lf 14228217940) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 936823494652624904) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7674701306558673305632) (lf 1728691) (lf 1728691))) (node (node (lf 83418980732527781374738436) (lf 85772107743256) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148162724) (lf 119859250413626) (lf 12148162724) (lf 12148162724)) (node (lf 66526963769369) (lf 7969849198544423469064) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 1071964475802632260) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 6641602571436743295004) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 139653010145376) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 101164465569804) (lf 123710025179345) (lf 123710025179345)) (lf 3375437))) (node (node (node (lf 1597579) (lf 1026904287253135384) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 9150539918246993887276) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 8634112177562782056544) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574827) (lf 999900282413105174) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044590002182) (lf 16107266160) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 9371927873127721943092) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 7674539163777948139528) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16712130743) (lf 936849888569327652) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 9371756720948718764056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 8634085135074296856634) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 8191327221019652587528) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195157) (lf 7674728344649111994430) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 100066027552796) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504023779) (lf 720658405899026452) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 11074117765) (lf 11543863340) (lf 11074117765) (lf 11074117765)) (node (lf 96768164659336) (lf 7822239241346715402292) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731147) (lf 9372026978707803340900) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 7231844337501482516506) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 1144030862041055243) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672337) (lf 9150666023434607001652) (lf 62125695672337) (lf 62125695672337)) (node (lf 65426780905495) (lf 7231862342004387381256) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826438225983) (lf 936839987327451174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307817394327) (lf 8265060162915189489688) (lf 119307817394327) (lf 119307817394327)) (node (lf 136901614280857) (lf 131955086458956) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 999876089398591500) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1071964470836248644) (lf 3227943) (lf 3227943))) (node (node (lf 123156108083344) (lf 8855355975473992138780) (lf 123156108083344) (lf 123156108083344)) (node (lf 6912925767) (lf 9371927890719907987540) (lf 6912925767) (lf 6912925767)) (node (lf 125909249589412) (lf 972865486348091412) (lf 125909249589412) (lf 125909249589412)) (lf 3359083))) (node (node (node (lf 10268844169) (lf 1026919680415924276) (lf 10268844169) (lf 10268844169)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (node (lf 7583965261) (lf 6493884492663606050824) (lf 7583965261) (lf 7583965261)) (node (lf 1657386792661942320) (lf 828753601639006240) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7674638256168252833928) (lf 1026943869403299936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405043) (lf 9371909859828724056118) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 7231916385199915925512) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089201) (lf 855780690921766960) (lf 2089201) (lf 2089201))) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483373) (lf 128657222615126) (lf 483373) (lf 483373)) (node (lf 140202699579599) (lf 7231844329804901122060) (lf 140202699579599) (lf 140202699579599)) (lf 3424567)) (node (node (lf 8338730055520019054755) (lf 9150611967044938924060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973254153) (lf 9372062998708729348180) (lf 5973254153) (lf 5973254153)) (node (lf 135255904018598) (lf 12348604436) (lf 135255904018598) (lf 135255904018598)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947275) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 125355869110316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634004080183119200394) (lf 8486511200076538052698) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355938164155175485482) (lf 6272631657866327261206) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552868493) (lf 15033171975) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 8265105214304626065460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 5903633718300100444168) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 909815090625691680) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447000599) (lf 8486204919017992585240) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 128655343566906) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441764505) (lf 7674728314962298044424) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 122058139484230) (lf 3178765) (lf 3178765))) (node (node (lf 87971467575436) (lf 9371720694350722990108) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161584323) (lf 136354743648356) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 999900281742016524) (lf 123710025113761) (lf 123710025113761)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 1143997877296545816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637157) (lf 8412697176895033917484) (lf 11879637157) (lf 11879637157)) (node (lf 114362968260804) (lf 8855491120846208843872) (lf 114362968260804) (lf 114362968260804)) (node (lf 110621361578709332567638062) (lf 7969849206241004863510) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695889) (lf 17046757502) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 9150593965840568942644) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 6493974564656153624584) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781975) (lf 828759099599880230) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 9150422813661565763608) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 8855464078357723643962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 720652908340871180) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 972881979022819390) (lf 3227927) (lf 3227927))) (node (node (lf 53328528793625) (lf 112160655638556) (lf 53328528793625) (lf 53328528793625)) (node (lf 117111747289221) (lf 9150593979034708475980) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772475619) (lf 972859988789870612) (lf 15772475619) (lf 15772475619)) (lf 3318163))) (node (node (node (lf 1105927) (lf 1080958477897957420) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8412535051706494795828) (lf 1400875) (lf 1400875)) (node (lf 14027448523) (lf 9372026979807314968678) (lf 14027448523) (lf 14027448523)) (node (lf 140203773452463) (lf 101165405093914) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436088337) (lf 1026938372113596502) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 112162400469046) (lf 11879702701) (lf 11879702701)) (node (lf 135804653084887) (lf 7969732104954111623176) (lf 135804653084887) (lf 135804653084887)) (node (lf 1720444884026638398) (lf 8781650069469870669862) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715631349897) (lf 7896161310237346398232) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576050203) (lf 119860995244116) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 6493929530858903093260) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162411) (lf 972888576092618822) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 8855392004271011168284) (lf 2886000675) (lf 2886000675)) (node (lf 581701) (lf 8855464092651374805076) (lf 581701) (lf 581701)) (node (lf 6913024071) (lf 936838887815544852) (lf 6913024071) (lf 6913024071)) (lf 3506539))) (node (node (node (lf 221195) (lf 1116991672695062580) (lf 221195) (lf 221195)) (node (lf 8633859947400709554314) (lf 136351522422836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573325) (lf 7453115184498247565320) (lf 123709085573325) (lf 123709085573325)) (node (lf 16174948529) (lf 7010555469509138186272) (lf 16174948529) (lf 16174948529))) (node (node (lf 1812127763) (lf 1080987063388209163) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 8855446061760190873654) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348761) (lf 7969786148149640167432) (lf 53332287348761) (lf 53332287348761)) (node (lf 1974497) (lf 8781623053369664536624) (lf 1974497) (lf 1974497))) (node (node (lf 120409073885339) (lf 8855446045267516456984) (lf 120409073885339) (lf 120409073885339)) (node (lf 368669) (lf 123159932829786) (lf 368669) (lf 368669)) (node (lf 1144037465621446862) (lf 747674508655378444) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3350935)) (node (node (lf 10773348923200854310916) (lf 98967589650476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 663561) (lf 8855419057754612645974) (lf 663561) (lf 663561)) (node (lf 843877) (lf 130854232637460) (lf 843877) (lf 843877)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 819738704125280280) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 136350985551916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 747680006213517334) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 15301640203) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634421388) (lf 9150548929844295155764) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134467) (lf 675614715594063880) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 7674755349754201849888) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279848181766) (lf 94568200896536) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 8265060181606887161914) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 936823494653034504) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326221) (lf 999910180299456586) (lf 3326221) (lf 3326221))) (node (node (lf 10738704524) (lf 7896017197248293535772) (lf 10738704524) (lf 10738704524)) (node (lf 1017928978064244931) (lf 136354877866086) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15101272225) (lf 936825693676290060) (lf 15101272225) (lf 15101272225)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 10469212171) (lf 4630585349) (lf 4630585349)) (node (lf 11879637129) (lf 9150611975841031946284) (lf 11879637129) (lf 11879637129)) (node (lf 114362968211596) (lf 8634112179761805312100) (lf 114362968211596) (lf 114362968211596)) (node (lf 132507192090799) (lf 972859988790263830) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 1008918475777507404) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 8855464075059188760628) (lf 11745452199) (lf 11745452199)) (node (lf 14497259716) (lf 720650711867850760) (lf 14497259716) (lf 14497259716)) (node (lf 2039929) (lf 909828290939273254) (lf 2039929) (lf 2039929))) (node (node (lf 48930482233367) (lf 123155503644696) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639157) (lf 9150666026733141884986) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 792710503452540940) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 8191291221909447508030) (lf 3162395) (lf 3162395))) (node (node (lf 87046200935750735069642768) (lf 123155772080156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 954875284410613892) (lf 9372026965513663807564) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442787) (lf 882790193923571732) (lf 15772442787) (lf 15772442787)) (lf 3440993))) (node (node (node (lf 581639) (lf 12080734260) (lf 581639) (lf 581639)) (node (lf 90067113590792198824411146) (lf 8412553066105004310580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 9372063014101892137072) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762365821102) (lf 1071957876719599642) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879456909) (lf 1144031962157006934) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 123157516910646) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176150) (lf 7453232278088559411208) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17114718399) (lf 972878685991010346) (lf 17114718399) (lf 17114718399))) (node (node (lf 828750302635278472) (lf 8855392002071987912728) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015911211163) (lf 128657088397396) (lf 105015911211163) (lf 105015911211163)) (node (lf 105785658228184424395685918) (lf 828747003226963980) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 1071975465952673862) (lf 3211569) (lf 3211569))) (node (node (lf 11476967587) (lf 8412679153700431380508) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 8855473099850629562452) (lf 5436399625) (lf 5436399625)) (node (lf 61029808365639) (lf 972868784883023892) (lf 61029808365639) (lf 61029808365639)) (lf 3342703))) (node (node (node (lf 1269899) (lf 1035927978913873974) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 8855355988668131672116) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 675614712372822024) (lf 132505178579089) (lf 132505178579089)) (node (lf 974899) (lf 855785095008075808) (lf 974899) (lf 974899))) (node (node (lf 12013756563) (lf 1035953267681312868) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8855473083357955145782) (lf 12550824083) (lf 12550824083)) (node (lf 6510288981) (lf 909828288926007304) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 972881985465417790) (lf 3227907) (lf 3227907))) (node (node (lf 981886983818403978) (lf 8855464059666025971736) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911309487) (lf 131956025983066) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 765688907164893196) (lf 53332690018337) (lf 53332690018337)) (lf 3260743)) (node (node (lf 125905692565667) (lf 100067101294636) (lf 125905692565667) (lf 125905692565667)) (node (lf 99739700883462732043010058) (lf 8855446079352376918102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121098341) (lf 111055641034772) (lf 8121098341) (lf 8121098341)) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 102266124582956) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 9371972927815693402198) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076801099) (lf 972891874627551252) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000833945388945089052676) (lf 1080966174479351866) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8412670159695316156468) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 882780298318872584) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 999900283084193824) (lf 2023603) (lf 2023603))) (node (node (lf 46732801155093) (lf 1144039659006836836) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740197) (lf 112162668904506) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 7231979435594699227144) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 936856486981271620) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 9150638986443679940632) (lf 18143888236557) (lf 18143888236557)) (node (lf 139650796044470) (lf 128657893703776) (lf 139650796044470) (lf 139650796044470)) (node (lf 1585320401457250336) (lf 792710504929165324) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363))) (node (node (node (lf 1597575) (lf 981868290710913048) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 8855355984270085161004) (lf 15503515811) (lf 15503515811)) (node (lf 1495239061920104460) (lf 9372026973210245202010) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071985919098699946) (lf 101165136658454) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 15704342539) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8634058110177997701172) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 828747002958528520) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 765702101304426532) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 8486313005409049673752) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 9150566947541339553850) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905638552) (lf 7969903241739952013320) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293455) (lf 1071975470918910040) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 8855247889082935050268) (lf 2080595991) (lf 2080595991)) (node (lf 6778691653) (lf 136355548954736) (lf 6778691653) (lf 6778691653)) (node (lf 6778806339) (lf 8191264172823892541452) (lf 6778806339) (lf 6778806339)) (lf 3490135))) (node (node (node (lf 9463472261) (lf 1035913685262712860) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 9150666019036560490540) (lf 12416589961) (lf 12416589961)) (node (lf 7449747535) (lf 9150639028225121796196) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 6272613645666841002010) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 8855491096656953032756) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 8781370829800298774536) (lf 52232641470487) (lf 52232641470487)) (node (lf 16711884985) (lf 855775193363628070) (lf 16711884985) (lf 16711884985))) (node (node (lf 48930482233353) (lf 136349643374616) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 125358016593996) (lf 136901614297241) (lf 136901614297241)) (node (lf 122060489244826) (lf 909804095509004300) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 936856480001867844) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837687255184) (lf 136349911810076) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5839052867) (lf 9150548947436481200212) (lf 5839052867) (lf 5839052867)) (node (lf 125909316706469) (lf 882793492458504212) (lf 125909316706469) (lf 125909316706469)) (lf 3424613))) (node (node (node (lf 9739988966106397196292) (lf 981883684142137396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 117659824472116) (lf 102815948431523) (lf 102815948431523)) (node (lf 7583965263) (lf 6051162634893771505672) (lf 7583965263) (lf 7583965263)) (node (lf 7584210993) (lf 8191291202118238208026) (lf 7584210993) (lf 7584210993))) (node (node (lf 11879587985) (lf 1053962166686400523) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 7453250292487068925960) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 101166881488944) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 8486466127796380549144) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 123159664394326) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245099727) (lf 6272613637970259607564) (lf 122610245099727) (lf 122610245099727)) (node (lf 3506485) (lf 8191327260602071187536) (lf 3506485) (lf 3506485))) (node (node (lf 15235080355) (lf 9371954881531346681884) (lf 15235080355) (lf 15235080355)) (node (lf 663621) (lf 9371999948313946046548) (lf 663621) (lf 663621)) (node (lf 1108016365720846502) (lf 936845484885409812) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 129207314800843) (lf 9372026971011221946454) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098538) (lf 720658408449245206) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112709673787525) (lf 14362402902) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 972852292208459784) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 7969849211738563002400) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83418980840616371656237074) (lf 7895909108658213191704) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 12349513892) (lf 123157785346106) (lf 12349513892) (lf 12349513892)) (node (lf 8120901657) (lf 8191210127429340741640) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 111063023042630) (lf 3211529) (lf 3211529))) (node (node (lf 2214830101) (lf 94568469331996) (lf 2214830101) (lf 2214830101)) (node (lf 5033730115) (lf 126459138850916) (lf 5033730115) (lf 5033730115)) (node (lf 15101321433) (lf 909828289194442764) (lf 15101321433) (lf 15101321433)) (lf 3391821))) (node (node (node (lf 1335443) (lf 1035911486239457304) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8043744281021662281772) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 8855473106447699329120) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574823) (lf 1071957876451164182) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 7969687068957837836296) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783975) (lf 972878685588357156) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870386017198214) (lf 100065759117336) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505322647) (lf 8855446063959214129210) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554264) (lf 8781623031379431981064) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227925) (lf 7969876249829001691198) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 102265050841116) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 8265105227498765598796) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772459235) (lf 101165136265236) (lf 15772459235) (lf 15772459235)) (lf 3473755))) (node (node (node (lf 13221601413) (lf 1026915282100977708) (lf 13221601413) (lf 13221601413)) (node (lf 101166211170440) (lf 7896026217641687826484) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989319) (lf 9372063007504822370404) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485263) (lf 720660607472500762) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288473609) (lf 981902375571374166) (lf 3288473609) (lf 3288473609)) (node (lf 1369121227842879504) (lf 9372026952319524274228) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103367511432038939215151174) (lf 738665110377365512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563640414) (lf 972868784883286054) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462601) (lf 8412634115505134338072) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 136353133035596) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 1071933684510261260) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7969903274725300846660) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 9150503880653881835548) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 8412724220483030745172) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909249589412) (lf 1071944679626637332) (lf 125909249589412) (lf 125909249589412)) (lf 3391851))) (node (node (node (lf 684626317392527492) (lf 1053941277911760948) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192781) (lf 828739306377019400) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194321) (lf 747685503771656224) (lf 16175194321) (lf 16175194321))) (node (node (lf 1204243) (lf 1035951068658057312) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9150566945342316298294) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603545) (lf 792708305905909768) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089185) (lf 936845484885590064) (lf 2089185) (lf 2089185))) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 483357) (lf 131955757547606) (lf 483357) (lf 483357)) (node (lf 1008928926708973774) (lf 720652910891106316) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522871)) (node (node (lf 1351717) (lf 9371972895929856196636) (lf 1351717) (lf 1351717)) (node (lf 565257) (lf 8265123247394833252438) (lf 565257) (lf 565257)) (node (lf 1108016365720846502) (lf 114361557975060) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 702645113813434392) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 8634058124478226456714) (lf 8855446081551400173658) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 6493992586751244533782) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 15033171979) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768634470564) (lf 8412679166894570913844) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916739) (lf 6124994647185017716744) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 936836688792567840) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 8855139800492854706200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 131953878499386) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 7969876220142187741192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3195149) (lf 130854232637510) (lf 3195149) (lf 3195149))) (node (node (lf 10738704538) (lf 6715425576528734748700) (lf 10738704538) (lf 10738704538)) (node (lf 15235326147) (lf 139653278580836) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 7453340366678639755276) (lf 15101321377) (lf 15101321377)) (lf 3375445))) (node (node (node (lf 872488965) (lf 774704907143184412) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 8855419034664868462636) (lf 12416508069) (lf 12416508069)) (node (lf 936861435992506508) (lf 9150666047623862812768) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110621361578709332299202606) (lf 8191210135125922136086) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 17046683659) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 9371954894725486215220) (lf 11879702695) (lf 11879702695)) (node (lf 118761551708356) (lf 828750301493461000) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577781943) (lf 855785095410728998) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 116558433779736) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 9150611983537613340730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 738667307118788620) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 999903577189695550) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 116558702215196) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 9371954907919625748556) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 765696601867108372) (lf 15504007363) (lf 15504007363)) (lf 3342687))) (node (node (node (lf 73735) (lf 1116987274648551468) (lf 73735) (lf 73735)) (node (lf 58827026571307) (lf 8633895980591412068404) (lf 58827026571307) (lf 58827026571307)) (node (lf 14966989007) (lf 9372063008604333998182) (lf 14966989007) (lf 14966989007)) (node (lf 9372026984762366017742) (lf 936849887898239002) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5436219409) (lf 1035945571099918422) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 828753600028393480) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783967) (lf 828759099868315690) (lf 17114783967) (lf 17114783967))) (node (node (lf 119307817394313) (lf 8265096191712208519192) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584834533905444192282) (lf 123159530176596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701855) (lf 828744804203675660) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195179) (lf 972891874627551302) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 9150539909450900865052) (lf 3422871587) (lf 3422871587)) (node (lf 4765294601) (lf 9150611997831264501844) (lf 4765294601) (lf 4765294601)) (node (lf 7449927751) (lf 101166210138132) (lf 7449927751) (lf 7449927751)) (lf 3211631))) (node (node (node (lf 352267) (lf 954863185621057590) (lf 352267) (lf 352267)) (node (lf 8633913991695816810634) (lf 139650057355316) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132505178595533) (lf 7674476113383164837896) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507124760752) (lf 792721500045443104) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10403111059) (lf 1117015861950873696) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 8634103147273783115830) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 855785093397463048) (lf 8120901719) (lf 8120901719)) (node (lf 139654621692128) (lf 882809992917844030) (lf 139654621692128) (lf 139654621692128))) (node (node (lf 120409073868947) (lf 9150593950447406153752) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 125358956118106) (lf 1564735) (lf 1564735)) (node (lf 1144036915530088654) (lf 8191102043237306908684) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3547567)) (node (node (lf 11611185315) (lf 8264952087519248678956) (lf 11611185315) (lf 11611185315)) (node (lf 729097) (lf 9150566962934502342742) (lf 729097) (lf 729097)) (node (lf 8121098343) (lf 936853181466918932) (lf 8121098343) (lf 8121098343)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 139649520484396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 9371972930014716657754) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857656139978) (lf 6494019608349008805910) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 6346382602072256233604) (lf 15301959780) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 9371909858729212428340) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7674521149379438624776) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 8191291205416773091360) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517546408279781031942) (lf 9150359763266782461976) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 8265096210403906191418) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622493337) (lf 972852292208869384) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 972891881070067792) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 8043591149838238384156) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 139653412798566) (lf 1613893) (lf 1613893)) (node (lf 15101206689) (lf 972854491232124940) (lf 15101206689) (lf 15101206689)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 10470121500) (lf 1409392645) (lf 1409392645)) (node (lf 12416508041) (lf 8855473077860397006892) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 8855473108646722584676) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 999881586957139990) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695919) (lf 1008918473160097803) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 9150611980239078457396) (lf 12819226795) (lf 12819226795)) (node (lf 1761367) (lf 7453205256490795139080) (lf 1761367) (lf 1761367)) (node (lf 206716307161176) (lf 936849888703545382) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346057) (lf 125354526933016) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066955) (lf 101164465160204) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 8781587032269226901566) (lf 3195163) (lf 3195163))) (node (node (lf 88521223381137) (lf 125354795368476) (lf 88521223381137) (lf 88521223381137)) (node (lf 1026932878448541828) (lf 9372062994310682837068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8634112179769926238370) (lf 84667093172244) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145))) (node (node (node (lf 1122439) (lf 918833289090400308) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 8486340042399976734772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 630578715964833800) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762097385646) (lf 882790194058133530) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14026940557) (lf 1144031961552699403) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 125356540198966) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571222) (lf 7674593206973476683784) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114587327) (lf 999900283755282474) (lf 17114587327) (lf 17114587327))) (node (node (lf 972865490711134344) (lf 9150539907251877609496) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 102816351084699) (lf 131955623329876) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 1071978764487606342) (lf 3244337) (lf 3244337))) (node (node (lf 12013838499) (lf 8265123215508996046876) (lf 12013838499) (lf 12013838499)) (node (lf 729159) (lf 9150621005030519259220) (lf 729159) (lf 729159)) (node (lf 61029808136231) (lf 792726996127137812) (lf 61029808136231) (lf 61029808136231)) (lf 3375473))) (node (node (node (lf 1400971) (lf 12482723847) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 9150503893848021368884) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670284) (lf 693629111150739464) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811091) (lf 882806692772347936) (lf 811091) (lf 811091))) (node (node (lf 14161240211) (lf 1035953267949748324) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 9371981917422762115126) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769429) (lf 936849886690279432) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 999903583229689918) (lf 3260675) (lf 3260675))) (node (node (lf 8043618171440365453450) (lf 9150611964845915668504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200551866551) (lf 136354072559706) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 7453250294686092181516) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 125906229436579) (lf 8043600165833586163756) (lf 125906229436579) (lf 125906229436579)) (node (lf 99740291179273090748661770) (lf 9150593984532266614870) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925797) (lf 114354578571284) (lf 925797) (lf 925797)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 8486340038001930223660) (lf 15369412773) (lf 15369412773)) (node (lf 129206375243971) (lf 8855473100950141190230) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076801067) (lf 999913472794427412) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017446539126980612) (lf 13690830859) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8486457135990288580660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 74771488473096) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 1071957877122252832) (lf 1859795) (lf 1859795))) (node (node (lf 46732801187861) (lf 1117019160485757030) (lf 46732801187861) (lf 46732801187861)) (node (lf 101167217918116) (lf 116560715481146) (lf 101167217918116) (lf 101167217918116)) (node (lf 8120967257) (lf 855758700689211400) (lf 8120967257) (lf 8120967257)) (node (lf 3547567) (lf 972885284000301124) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 9150666008041444212760) (lf 15944730714125) (lf 15944730714125)) (node (lf 139650796044462) (lf 131956428636256) (lf 139650796044462) (lf 139650796044462)) (node (lf 12986944728738332016672) (lf 855785093665898508) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3293515))) (node (node (node (lf 1204363) (lf 1008889888475185176) (lf 1204363) (lf 1204363)) (node (lf 12282355879) (lf 9150503889449974857772) (lf 12282355879) (lf 12282355879)) (node (lf 1495237412451287052) (lf 9372063002007264231514) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1957999) (lf 936849887629803542) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 15704612970) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 8855419039062914973748) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 693629114103578632) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 828759099465662500) (lf 16712130791) (lf 16712130791))) (node (node (lf 819738705199775878) (lf 8855247886883911794712) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642841239) (lf 8412724206189379584058) (lf 105015642841239) (lf 105015642841239)) (node (lf 9150593986187843240088) (lf 7969930263337716285448) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3326223) (lf 1071978769453793374) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 139654083887216) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 8781559983183671934988) (lf 7181492323) (lf 7181492323)) (lf 3359067))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 11074084997) (lf 11074084997)) (node (lf 828759099600830600) (lf 9372062976718496792620) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302214727) (lf 9371999957110039068772) (lf 5302214727) (lf 5302214727)) (node (lf 140203773485287) (lf 828750302701420570) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 3288473613) (lf 1035944471588290644) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 9150639001836842729524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 47834326425623) (lf 6272631650169745866760) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708208312) (lf 8781505954281794551846) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 88520954929289) (lf 139648178307096) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 126457528238156) (lf 12416622745) (lf 12416622745)) (node (lf 122060489179290) (lf 936825693675880460) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195173) (lf 972885277557702724) (lf 3195173) (lf 3195173))) (node (node (lf 123156108116120) (lf 139648446742556) (lf 123156108116120) (lf 123156108116120)) (node (lf 5839118407) (lf 9371909876321398472788) (lf 5839118407) (lf 5839118407)) (node (lf 15369781444) (lf 87965628104724) (lf 15369781444) (lf 15369781444)) (lf 3457381))) (node (node (node (lf 9731907717) (lf 1008905281637974068) (lf 9731907717) (lf 9731907717)) (node (lf 129204227498147) (lf 119858847760436) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 6124949611188743929864) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856716849) (lf 828752502127362080) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14027071633) (lf 1117012563415990362) (lf 14027071633) (lf 14027071633)) (node (lf 3557187619) (lf 139650191573046) (lf 3557187619) (lf 3557187619)) (node (lf 53332287348821) (lf 7674611221371986198536) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148553160883421374) (lf 936849889374634032) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 50031738724379) (lf 9150548914451132366872) (lf 50031738724379) (lf 50031738724379)) (node (lf 855786745484361882) (lf 125358687682646) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202699612375) (lf 828750301761896460) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522869) (lf 8781623070961850581072) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 8486529180390187106332) (lf 12013887651) (lf 12013887651)) (node (lf 5436383241) (lf 9150666041026793046100) (lf 5436383241) (lf 5436383241)) (node (lf 130857387704486) (lf 104465953177620) (lf 130857387704486) (lf 130857387704486)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 117656804573195) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 119858310889516) (lf 125905692565637) (lf 125905692565637)) (node (lf 129207314768067) (lf 9372062999808240975958) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545428901930) (lf 7674566193072293806102) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 14630469639) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 999873890375335944) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 8191210140623480274976) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 8264843990133075312664) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 125356808634426) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 882780298453483528) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 114361557975110) (lf 3227913) (lf 3227913))) (node (node (lf 1946329101) (lf 7895981168451274506268) (lf 1946329101) (lf 1946329101)) (node (lf 5033746499) (lf 128658162139236) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 936849886958714892) (lf 123710025179297) (lf 123710025179297)) (lf 3440973))) (node (node (node (lf 1597587) (lf 1080947482513244184) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8412679162496524402732) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713566560397) (lf 9150621011627589025888) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324327) (lf 855766397270605846) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 16643981323) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 8634085131775761973300) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 6125039683181291503624) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114783959) (lf 936838887815823396) (lf 17114783959) (lf 17114783959))) (node (node (lf 963870385950048390) (lf 102264782405656) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 9150593969139103825978) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 675616911396077580) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 8781532989073698357310) (lf 3162391) (lf 3162391))) (node (node (lf 6375858207) (lf 8486340029205837201436) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 9150548943038434689100) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 82468069883924) (lf 15369789635) (lf 15369789635)) (lf 3490139))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 13221798021) (lf 13221798021)) (node (lf 101166882275464) (lf 8043600170231632674868) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731143) (lf 9150639029324633423974) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 828753601236353050) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5435957257) (lf 1008923973335646294) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 9372062981116543303732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151126) (lf 7453223270889304653832) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720444884563640382) (lf 999890383050162214) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 119307280507017) (lf 8855355973274968883224) (lf 119307280507017) (lf 119307280507017)) (node (lf 1116994424628740248) (lf 139651667968076) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825498701915) (lf 6051207673089068548108) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309863) (lf 7969930296323065118788) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 5436399685) (lf 9150593983432754987092) (lf 5436399685) (lf 5436399685)) (node (lf 15369535652) (lf 765702099425329172) (lf 15369535652) (lf 15369535652)) (lf 3441003))) (node (node (node (lf 1138699) (lf 1053941278180196404) (lf 1138699) (lf 1138699)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (node (lf 7584096337) (lf 7231754255613330292744) (lf 7584096337) (lf 7584096337)) (node (lf 16175194289) (lf 7010528447911373914144) (lf 16175194289) (lf 16175194289))) (node (node (lf 1543675923) (lf 1053965465221333003) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 8412724203990356328502) (lf 12148170915) (lf 12148170915)) (node (lf 6510288983) (lf 7453277314084833198088) (lf 6510288983) (lf 6510288983)) (node (lf 2040049) (lf 972874282441424944) (lf 2040049) (lf 2040049))) (node (node (lf 102814874558611) (lf 9371927857734559154200) (lf 102814874558611) (lf 102814874558611)) (node (lf 434221) (lf 136353804124246) (lf 434221) (lf 434221)) (node (lf 1144037465621479638) (lf 738667309400621068) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3391803)) (node (node (lf 55528894341157) (lf 8855473069064303984668) (lf 55528894341157) (lf 55528894341157)) (node (lf 729169) (lf 8412697199984778100822) (lf 729169) (lf 729169)) (node (lf 7584145509) (lf 118759604551700) (lf 7584145509) (lf 7584145509)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 810731504870522904) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 128654404042796) (lf 30239724199971) (lf 30239724199971)) (node (lf 8634058123378647646346) (lf 9150593986731289870426) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 828752501456273430) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112710479093893) (lf 15033524320) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470540) (lf 8634040095779488186420) (lf 96768634470540) (lf 96768634470540)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 972865486348402720) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 9150287705672744402968) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437260579116744491030) (lf 136351925076026) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509721) (lf 8191237149027105013768) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 87971467575436) (lf 98966515908636) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161633475) (lf 128658296356966) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 882782497476739084) (lf 15101272273) (lf 15101272273)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 810733703893778460) (lf 1409359877) (lf 1409359877)) (node (lf 11208532105) (lf 9150566939844758159404) (lf 11208532105) (lf 11208532105)) (node (lf 114362968260748) (lf 9372026976508780085344) (lf 114362968260748) (lf 114362968260748)) (node (lf 132507192090855) (lf 882787995034877974) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 963882479503720524) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 8486529193584326639668) (lf 12819243183) (lf 12819243183)) (node (lf 14497259730) (lf 7010483398720960593928) (lf 14497259730) (lf 14497259730)) (node (lf 16577650871) (lf 882806693175001126) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945346069) (lf 117657945423896) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 8855473085556978401338) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 747674506507747340) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 1071961172301365310) (lf 3293463) (lf 3293463))) (node (node (lf 53328528744465) (lf 117658213859356) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182341) (lf 9150611993433217990732) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007331) (lf 101165404733460) (lf 15504007331) (lf 15504007331)) (lf 3375457))) (node (node (node (lf 188423) (lf 12080701492) (lf 188423) (lf 188423)) (node (lf 58826892337187) (lf 102266661453876) (lf 58826892337187) (lf 58826892337187)) (node (lf 16040730831) (lf 9150666053121420951658) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017710) (lf 972878684917268506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731940489) (lf 1053959967663112203) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 117659958689846) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 7231871349203642138632) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783935) (lf 792726997603581994) (lf 17114783935) (lf 17114783935))) (node (node (lf 119309428072601) (lf 8412670144302153367576) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911276715) (lf 125358553464916) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 675616914617319436) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244331) (lf 999913472794427462) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 9371900838335818137628) (lf 6644097059) (lf 6644097059)) (node (lf 5973352519) (lf 9371972926716181774420) (lf 5973352519) (lf 5973352519)) (node (lf 7449927719) (lf 91264163037204) (lf 7449927719) (lf 7449927719)) (lf 3285391))) (node (node (node (lf 614411) (lf 963870384875814966) (lf 614411) (lf 614411)) (node (lf 8633913990596238000266) (lf 7822338320538517733428) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353741) (lf 7969624018563054534664) (lf 132506252353741) (lf 132506252353741)) (node (lf 974947) (lf 7674638256163890004000) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 1144037459715145824) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 8855464076158700388406) (lf 12282388627) (lf 12282388627)) (node (lf 5973401625) (lf 882806691161735176) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 104465953243198) (lf 3162371) (lf 3162371))) (node (node (lf 837755303000948874) (lf 9371954879332323426328) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 69823216705591) (lf 126458467762266) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 12148056227) (lf 8412526040109193527340) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8412724221582542372950) (lf 1663051) (lf 1663051)) (node (lf 925799) (lf 972881979022753812) (lf 925799) (lf 925799)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 918817895927611416) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 7896125292435443646508) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 8855473103149164445786) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139946) (lf 7010528442413815775254) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7526974222789667537028) (lf 15436144742) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 8265123228703135580212) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 7969669054559328321544) (lf 14698569923) (lf 14698569923)) (node (lf 7986798679) (lf 8781587015776552484896) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 9150539925943575281722) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 999873890375745544) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211535) (lf 999913478834339920) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 8264952078723155656732) (lf 2214846487) (lf 2214846487)) (node (lf 5167947843) (lf 131957099724906) (lf 5167947843) (lf 5167947843)) (node (lf 1859683) (lf 999876089399001100) (lf 1859683) (lf 1859683)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 954848891969896476) (lf 2483134469) (lf 2483134469)) (node (lf 12416589989) (lf 9150620983040286703660) (lf 12416589989) (lf 12416589989)) (node (lf 5436465227) (lf 9150621013826612281444) (lf 5436465227) (lf 5436465227)) (node (lf 132507192058063) (lf 7969930271034297679894) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927837190414745734) (lf 1053954470104891403) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16040452267) (lf 9371972909123995729972) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 7674566185375712411656) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130777) (lf 972878685722574886) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143619751945) (lf 126454038577176) (lf 18143619751945) (lf 18143619751945)) (node (lf 136901614297269) (lf 117661435084876) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245001371) (lf 855760899175251980) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8191327250706466537534) (lf 3244315) (lf 3244315))) (node (node (lf 123705863938201) (lf 126454307012636) (lf 123705863938201) (lf 123705863938201)) (node (lf 1026937276495052932) (lf 8043744303011894837332) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876069) (lf 765699900402040852) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 1237127) (lf 918833289358835764) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 9150422829054728552500) (lf 96218878664867) (lf 96218878664867)) (node (lf 1071978771065200842) (lf 5534653800828964536328) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 9372022478413690945710) (lf 7969876230037792391194) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805715081) (lf 1008926172358901850) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 126456051843126) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068054) (lf 7969741112153366380552) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310388959) (lf 1071957877793341482) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 972878685320454294) (lf 9371900836136794882072) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 104466155454634) (lf 136353669906516) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195727) (lf 7231817308207136849932) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309873) (lf 7969930299621600002122) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 8486484144393913319452) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 9371981933915436531796) (lf 5973270537) (lf 5973270537)) (node (lf 131407143526567) (lf 855777391849848852) (lf 131407143526567) (lf 131407143526567)) (lf 3408241))) (node (node (node (lf 1663115) (lf 12482723851) (lf 1663115) (lf 1663115)) (node (lf 3288703019) (lf 7896161325630509187124) (lf 3288703019) (lf 3288703019)) (node (lf 1008921229322190992) (lf 720650709317615624) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1666396739890462770) (lf 101165807747104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 945853788618670227) (lf 1080989264223535204) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482805) (lf 8855491097756464660534) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 972878683709308936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 1071961177267748926) (lf 3293443) (lf 3293443))) (node (node (lf 981886983751221386) (lf 8855473066865280729112) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866543) (lf 139652607492186) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 7969759128750899150860) (lf 53332287299617) (lf 53332287299617)) (lf 3342663)) (node (node (lf 12148121765) (lf 8264961094718503436332) (lf 12148121765) (lf 12148121765)) (node (lf 113813212455107) (lf 8634103164865969160278) (lf 113813212455107) (lf 113813212455107)) (node (lf 991333) (lf 118753161953300) (lf 991333) (lf 991333)) (lf 3416479))))) (node (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 129207314784459) (lf 9371981935014948159574) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 828747003898052630) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136196747268) (lf 14228185172) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288702989) (lf 8634031088580233429044) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 909801896485748744) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 855771894828744736) (lf 1859763) (lf 1859763))) (node (node (lf 83417800140907063963435012) (lf 1144046255204073483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12349513906) (lf 117660227125306) (lf 12349513906) (lf 12349513906)) (node (lf 6510288921) (lf 7674701293364533772296) (lf 6510288921) (lf 6510288921)) (node (lf 3383707) (lf 999906881764573252) (lf 3383707) (lf 3383707))) (node (node (lf 1946378261) (lf 9372062965723380514840) (lf 1946378261) (lf 1946378261)) (node (lf 139650796011694) (lf 136354475212896) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401054597152) (lf 882806691430170636) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667))) (node (node (node (lf 1335435) (lf 1026904286984699928) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 8265096202707324796972) (lf 15503581351) (lf 15503581351)) (node (lf 1495239061920055308) (lf 9371972933313251541088) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929895) (lf 972878684648833046) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647215) (lf 16107044875) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 9150566944242804670516) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 7453178234893030866952) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 792723699068698660) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 9150395792063801491480) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 100617327796375) (lf 8486511182484352008250) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117012018962530456) (lf 8191291192222633558024) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3178773) (lf 882809985267433534) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 9371756723147742019612) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 139654620758136) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459491) (lf 8781650055176219508748) (lf 7181459491) (lf 7181459491)) (lf 3391835))) (node (node (node (lf 13221568645) (lf 11543085067) (lf 13221568645) (lf 13221568645)) (node (lf 101166882275492) (lf 100067638165556) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989323) (lf 9150666049822886068324) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7010483408616565243930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 1117009264881107028) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 9371999930721760002100) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6493992579054663139336) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 882796791127900198) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349911) (lf 7822338305145354944536) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711622837) (lf 128656551526476) (lf 16711622837) (lf 16711622837)) (node (lf 120410617757850) (lf 972854491231715340) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211559) (lf 999906875724578884) (lf 3211559) (lf 3211559))) (node (node (lf 123156108116112) (lf 8265060165114212745244) (lf 123156108116112) (lf 123156108116112)) (node (lf 6912860231) (lf 8265123246295321624660) (lf 6912860231) (lf 6912860231)) (node (lf 15369781412) (lf 936836688792256532) (lf 15369781412) (lf 15369781412)) (lf 3506533))) (node (node (node (lf 10268778629) (lf 1008905281906409524) (lf 10268778629) (lf 10268778629)) (node (lf 129205167038635) (lf 123157382692916) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223437) (lf 6272523563778688778248) (lf 6510223437) (lf 6510223437)) (node (lf 7583965233) (lf 738678304516898848) (lf 7583965233) (lf 7583965233))) (node (node (lf 14027202705) (lf 1144034160575987723) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 9150548930943806783542) (lf 3959873587) (lf 3959873587)) (node (lf 5973401685) (lf 828759097586614280) (lf 5973401685) (lf 5973401685)) (node (lf 2089209) (lf 972878686393663536) (lf 2089209) (lf 2089209))) (node (node (lf 85231410240267290920763402) (lf 9371909843336049639448) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483381) (lf 126458199326806) (lf 483381) (lf 483381)) (node (lf 140202699612367) (lf 7010483400919983849484) (lf 140202699612367) (lf 140202699612367)) (lf 3359031)) (node (node (lf 15235113123) (lf 8855464061865049227292) (lf 15235113123) (lf 15235113123)) (node (lf 729157) (lf 9372026969911710318676) (lf 729157) (lf 729157)) (node (lf 135255434215590) (lf 107764488110100) (lf 135255434215590) (lf 135255434215590)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 8043708269824413548682) (lf 8412724223781565628506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630361895557480490) (lf 7969714098252183502870) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 14630469643) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 8043744285419708792884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 1071931485487005704) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 882793492593016864) (lf 8523817079) (lf 8523817079))) (node (node (lf 30238247673875) (lf 8412417942723020161048) (lf 30238247673875) (lf 30238247673875)) (node (lf 34638307680279) (lf 126456320278586) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762043093) (lf 7453367386077380771848) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293449) (lf 118759604551750) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 8486276978811053899804) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 131956697071716) (lf 13624713411) (lf 13624713411)) (node (lf 15101321425) (lf 972878683977744396) (lf 15101321425) (lf 15101321425)) (lf 3457357))) (node (node (node (lf 1597603) (lf 1116976279532273688) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 8265123224305089069100) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 9371981940512506298464) (lf 114912724033677) (lf 114912724033677)) (node (lf 110620845065368920025317422) (lf 7674701301061115166742) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 8855446060660679245876) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 6272613635771236352008) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17114783927) (lf 828755801064947750) (lf 17114783927) (lf 17114783927))) (node (node (lf 1253401) (lf 8264979098121896673304) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 9371954898024021098554) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905947) (lf 693631310173995020) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 936853181466984510) (lf 3211543) (lf 3211543))) (node (node (lf 1318945) (lf 9150422815860589019164) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 8265123241897275113548) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 936831191234035732) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 882795696314450053) (lf 1080958477629521964) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101166882259080) (lf 8264961099116549947444) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452495) (lf 882806692369694746) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288604689) (lf 1026938371845161046) (lf 3288604689) (lf 3288604689)) (node (lf 1369155862660497424) (lf 102266795671606) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 119311441748119) (lf 7674584199774221926408) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563509310) (lf 8191327237512327004198) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 119309428007063) (lf 9150503878454858579992) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 6272568601973985820684) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 8191327254005001420868) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 5973270597) (lf 9371954912317672259668) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 792723697592205332) (lf 1892455) (lf 1892455)) (lf 3457387))) (node (node (node (lf 106507) (lf 1080962875944468532) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 131953475846196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223377) (lf 630578719320277000) (lf 6510223377) (lf 6510223377)) (node (lf 132507191877809) (lf 765699902281170976) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 1080987064931844192) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 8486511180285328752694) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7674638242969750470664) (lf 66526963769431) (lf 66526963769431)) (node (lf 2040033) (lf 7969930285327948841008) (lf 2040033) (lf 2040033))) (node (node (lf 120407060603027) (lf 8412724187497681911832) (lf 120407060603027) (lf 120407060603027)) (node (lf 434205) (lf 139652339056726) (lf 434205) (lf 434205)) (node (lf 1144037465621479630) (lf 828753600296828940) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309887)) (node (node (lf 10773132750418740527108) (lf 9150666010240467468316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352457) (lf 8486484176279750525014) (lf 5973352457) (lf 5973352457)) (node (lf 8121016421) (lf 122058139484180) (lf 8121016421) (lf 8121016421)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 810731505138958360) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 131952938975276) (lf 56628540137507) (lf 56628540137507)) (node (lf 8634058124478159274122) (lf 8855464095949909688410) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 828753600967917590) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112711552835717) (lf 15301927012) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 8855401024664405458996) (lf 95119165653132) (lf 95119165653132)) (node (lf 14698602707) (lf 7231799291609604079624) (lf 14698602707) (lf 14698602707)) (node (lf 8523800679) (lf 999887084515278880) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546404981246148614) (lf 9371648634557661675544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 139650460008506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043033) (lf 909801896486158344) (lf 136903762043033) (lf 136903762043033)) (node (lf 3260685) (lf 972888582535184458) (lf 3260685) (lf 3260685))) (node (node (lf 10537353356) (lf 7527082315773431414812) (lf 10537353356) (lf 10537353356)) (node (lf 15235375299) (lf 131956831289446) (lf 15235375299) (lf 15235375299)) (node (lf 123709622460577) (lf 909804095509413900) (lf 123709622460577) (lf 123709622460577)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 10470088732) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 9150593961442522431532) (lf 12416589991) (lf 12416589991)) (node (lf 112713499443340) (lf 9372063005305799114848) (lf 112713499443340) (lf 112713499443340)) (node (lf 132507192090831) (lf 936831191234428950) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 981896874993221643) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 8634103146174271488052) (lf 16040468655) (lf 16040468655)) (node (lf 14295908548) (lf 7231844327605877866504) (lf 14295908548) (lf 14295908548)) (node (lf 9372063017957162926262) (lf 101166210400294) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619768329) (lf 119856968712216) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 9150620990736868098106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 765688905285664780) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326231) (lf 7969930293024530235454) (lf 3326231) (lf 3326231))) (node (node (lf 10625473221738958618640) (lf 119857237147676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1026937276964839618) (lf 9150666036628746534988) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15772442819) (lf 855768595756695572) (lf 15772442819) (lf 15772442819)) (lf 3408225))) (node (node (node (lf 319495) (lf 12080021515) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 8264979113515059462196) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9372063010803357253738) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 999900282681540634) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 1117010364392734806) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 119858981978166) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621101266) (lf 747672309632122888) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 17114718431) (lf 936849888971980842) (lf 17114718431) (lf 17114718431))) (node (node (lf 119309428007049) (lf 8486457120597125791768) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276699) (lf 126458065109076) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 6272586616372495335436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 999917870841004102) (lf 3178801) (lf 3178801))) (node (node (lf 11208532131) (lf 8265105201110486532124) (lf 11208532131) (lf 11208532131)) (node (lf 663623) (lf 8634112170965712289876) (lf 663623) (lf 663623)) (node (lf 6912794663) (lf 936839987327189012) (lf 6912794663) (lf 6912794663)) (lf 3309935))) (node (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8265060178308352278580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085556881) (lf 8190984947447971807240) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 8781442900588476366880) (lf 974931) (lf 974931))) (node (node (lf 14161207443) (lf 1144037459110920203) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9371972910223507357750) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882073) (lf 101164197134344) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195139) (lf 936853188446388286) (lf 3195139) (lf 3195139))) (node (node (lf 981870491076804746) (lf 8634103130781108699160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11732696719070564040734) (lf 128657491050586) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690018385) (lf 7010528436916257636364) (lf 53332690018385) (lf 53332690018385)) (lf 3227975)) (node (node (lf 15369281699) (lf 8486313016404165951532) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 8486511197877514797142) (lf 58829979623499) (lf 58829979623499)) (node (lf 991335) (lf 107756837699604) (lf 991335) (lf 991335)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 954846692946640920) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 8043699245025388494892) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 9371981937213971415130) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857655943338) (lf 855785094336987158) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 8412697181293080428596) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 8191029983444245594120) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 8191327234213792120864) (lf 7986798647) (lf 7986798647))) (node (node (lf 118207768879251) (lf 7896017195049270280216) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 8412679170193105797178) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 1071931485487415304) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244303) (lf 1071971072872398928) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 8412526031313100505116) (lf 4228128799) (lf 4228128799)) (node (lf 5704884293) (lf 136355146301546) (lf 5704884293) (lf 5704884293)) (node (lf 6913040483) (lf 1071933684510670860) (lf 6913040483) (lf 6913040483)) (lf 3359063))) (node (node (node (lf 2483200005) (lf 963856091224653852) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 9371981911925203976236) (lf 11879620745) (lf 11879620745)) (node (lf 5436465223) (lf 9371981942711529554020) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 8191291199919214952470) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 1144026463994478603) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 8855473082258443518004) (lf 12819226791) (lf 12819226791)) (node (lf 52232775720983) (lf 7969714090555602108424) (lf 52232775720983) (lf 52232775720983)) (node (lf 16712130745) (lf 999900283486847014) (lf 16712130745) (lf 16712130745))) (node (node (lf 48930482233365) (lf 128653061865496) (lf 48930482233365) (lf 48930482233365)) (node (lf 12416639129) (lf 119860458373196) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 882782497342128140) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 8781623061066245931070) (lf 3293467) (lf 3293467))) (node (node (lf 123705863938193) (lf 128653330300956) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172895966150788) (lf 8265105231896812109908) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 101165807435796) (lf 6778560549) (lf 6778560549)) (lf 3375461))) (node (node (node (lf 1368199) (lf 954862086109429812) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 112162266251316) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 5682227753418909384712) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 936833390257684506) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 1008926169741606923) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 128655075131446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568621101206) (lf 6494019600652427411464) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204310388927) (lf 936842186350706730) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972878684850667656) (lf 8043744270026546003992) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 104466155454618) (lf 139652204838996) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025162959) (lf 693631313126834188) (lf 123710025162959) (lf 123710025162959)) (node (lf 3375413) (lf 8191291228506517274698) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 8855446047466539712540) (lf 11476983971) (lf 11476983971)) (node (lf 581641) (lf 8855491114249139077204) (lf 581641) (lf 581641)) (node (lf 135805726941351) (lf 101166881308692) (lf 135805726941351) (lf 135805726941351)) (lf 3441009))) (node (node (node (lf 1155085) (lf 12483387450) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8043735278220454035508) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080978823360118928) (lf 747672307484491784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023651) (lf 936849888300892192) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 1117018060974129252) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 9372026953419035902006) (lf 3557072917) (lf 3557072917)) (node (lf 8120901717) (lf 999900281473581064) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 107764488126532) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9150620972045170425880) (lf 1286173) (lf 1286173)) (node (lf 140200551833775) (lf 125359358771296) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401457315920) (lf 8191120057635816423436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3162443)) (node (node (lf 11611185285) (lf 8412535047308448284716) (lf 11611185285) (lf 11611185285)) (node (lf 120410416455883) (lf 8855464093750886432854) (lf 120410416455883) (lf 120410416455883)) (node (lf 991345) (lf 122052099489812) (lf 991345) (lf 991345)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p33005 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe438d46f58ff21bd23b9c7f90efd1d963b987648f771ef43dd47ad8f7a1eb23d1c7bd0f451e6e3de879a8f231ef43c847cf8fc21f3a3c7c7e10f1d1f163f087c48df7200437d47c990021f223b8c7710fb11ece3b887b28f631ec43eb47af8faa1eba37bc7fb0ded1d163fd87448cfb1fa433e46fb8fc619f2008c6fb00211be637c80108def1bdc00846f58dea0042827c0c900a6413a800c057200141ee0cd907a9f6f01ec7db4fb980f63ee2207c07d081d027e03b809e882301f4208441580fa1052117c05f045d09de03d827684df01ec137427180f609c2139c07b04e53e0e03d8f8284eb01ec13a412580ba0492095c05d025504b602e812c813b01dc04e409b80ee026a094c05d0251049e02e81269eef01e47bb417780f205da0bac07902e905ee03c817aa107011c7cd4f6f80be3dba840c2c3207541fe02e8147024941f62d68398a09f413c031507b80e203bc0c08166a0f316dc018502f819640ba83bc2a1019e0b2a7fcc04300b63fe20e1c58d038541d60728480a0e715bc2b89071892e151a515c0e508fd1dbe3d8876e8f0f153c515474d8ee21e1a39cc7f90e711bf600886fd0e9941be076813102250efe01683bea0db00b400b83bca0d7047407e4f8580f63e127c6c0471f191d5e15e865c815302a433287568437015c10d506986d226aa833c0dd00d7016c03547218e4202a2825c05720954196073906388a602f280ad015015140061529000a0c31dd43c0c7fb0f01417e03d82b10179104e03e8412a0bb0b6c05e50178152405c08a441780fa105a82dc05f056602f2806c3132019021601980848eab1c343aa505988f202f2392c7250151415e029813702291c6e38d80a88eaf1d5c1675003a006086a3f2c7fd0fca19f201bc053006d4076386875a806f00dc0314ffb80a63fea806c053203a1ec43a682190016000c806501d80a61c3c39a901ca02b405410f43778d920dda825c0f1034601cc1a8831302ce412c82ac7310e79403e00880a9201e1bda809c07b2025414e05d8480a0a3076414a477d8ee21df238ec71d015140461a880a92022059a827d035036d41363868714a09703c408950498916152c29a5047856a0e1212cc07304b11db63fe876ca08b1cc43a1502180ee036414790208dfb1ec437e50438912140c7f947038e061e6a820c8030f4f1ff43d347f18fe61fc2391c723015140fe3d187bd10111e563fe8794a07b1a642a786ce8fff20043ff8feca077115405e503988b615ba813c0d5204d40de02e831f02491d463fc87508e931fac3a450358e861c363f5870ca05f015c817411b80aa02a480b811aa0672cd41b38abea06303942cb81c8a05f00d403147138ff61c4a7fecffd05994086024809a84b701cc02b81d12042096c3a387538ff61d4a80ad0150e9140b602b9020a057066c0c180a901061c6c3fc8710a053031414282cca04f01dc021809aa04b010c0cb471f8e3e02a23bbc7eb0eed408e2b784d6a043074410d501f871a131c1e5501d80c60004089475981020b2c38987fb0eb1406e03e901988a202f23aec75d01511cc63f58730a02f1cc480ac7eb0e3d1d763908fa702251bfe37f875c8e5b1fe43964ffb80c602a47fd87088e771fec39d501383b209da808c73b201f1fec38e417980f205e2399c7330faa1d2a806c11300c6402e39687f90e1140263a087298ff61ca27becf7d0fda20043f14fa180fa3e82803c6ff0e99401640187cb8ffa1f2a801c74d01521bfc391417d80f205f2800c1d1043105f6079817c9fff0b2c7fec0a90eaf1d5c7fdc7f90e353fe606a806a9fef117c218476b80f205f2382c4e30d75078e382876a83c307840f1868a9feb11b42bf4ff389563fc63cd86bb0e071c0c3fa47078e0e1ffa7f7c12106653fb634786ce8e0f1c1c3f686ba9fd703940e34fe98d3a0f242654fe785d20c1a7f2c3851fc702ec2b84fe18d1e1aea7efc79709553f76247850f09693f6e34d86ce8ecf20043b34fd985d60d261a483069faf15fc7eac7950ffa1eda7e9c1bb03253f4624585349f9f123c28884b49f9b0bac18347e78fce19f23cbc7f30f2d3f2e07c868a9f931e4c3d2c8010f493f1e3d288010fd91c06380876906313f1633e87a90fe61f9a7e1c4cb1f831e4c3cfc8010f3d3efe1af836105ee09c27decfbd0d151d863f987609f7b00ac01685ba9f771a84278811109993ee615d826e9f6f0ae41384fb5875e10c27d9c40708611f6e3ff88010fb5120e2bf87f10fe61ee223dc47b0162120a7d8c4e71f5f121c2544fad802e00b41dc41db83b607641b14fab86be0d8c03d81d9057609c27d4cfa91a4a0f5c68d4fa987da0f6c68c4fa78faa1cca7d2c2eb06093e8e05a80b9006107760ed81dd0d153e8622b84169f33016c0728f989f3f116c05e4f9d8d4a1b127cdc0dd00b63e660a9806a9f2f02b40e34f9588a612027c9c0e305bd3e4615b865a89bf137c34084d89f1701f41c78f8a9f1f114c2b74f8d80b603840354f8b885211442074f89841e07ec0184f878d2a142435d4f85857a09ca7c1c1df04dd1f063fe87c09f030fdc29c4f7f81f6064a7bec5a10cf93dee36687ed1ef320043ff4f7781f605da7bac6950d753dce1b88a169ee3124c24a80309edf077c15c822e9edb152c7b5c48b0a653da6279850516c53d9e5b684ed170d2ec6234846d1761) (ReplayFast.packedGroup 6 0x1c0440243199ab6391a0f1c1e306311fde18c86bb03c7078c3fb51f18fea3dd28f7c481086947b68f2887f06d620ea8f5c54d0a6947a603e807920e1479e03b80790329479603b8079032d36de3de88049ab736dc0c48d5aa3c706040c18d3ca3c3402c08951df8096027a8eec12123b7123c26e41e583ca079c34551d985ee475e34581e706c547563d387b70b01474e2c68570a3a3015c0e686f4a39f03c480b51cd80ea111c38d51cb855606b438f51c9818a033c63051c781b20a2c04f51c586b205d28e1c6970d99470607180bca37f0ac414491bd83b209ba3ffc7ff0fd946ee2448534a373017426f51b7892e44928dac50d226d46ce2d085c0a363469c05e807906c546be37583868cf31e5c3e6431ba08214d218ac3150cf20c6a8d6c6e7070d46ae05781c882cf068c0788166a353413404050b9818200cc858859108fa05fc85c51a780f60aec05e51a58196018a8d1c0ed01e234ba8d0c0f90ed5405e02a9016a0ab068c0b3905502291d563aa8258a33f09fc8cec1d104b1466e0268030a33316cc8cbc6b30d1546560488294a32703cc096438186b20aec1c0519186b23ee28c7c57f0f6e1e541e884aea31b182c1b9825106b9462e3d688090f561f3c31486090cea1b2a8c4c38506ae42ba8c3c50d0771461606c809ea30702640cc45d1a30a17441b386830692460a2e8c6a30d521a0c1a4918506ce29cc3538a63148e153c1ba82e7207a200c40287a10d4e298c3528a6b0d1a1a0435e84b50ba229828c2c6a30d060d2458b8a55230a1aa456782e30d4e2c1c3528b0f0d1a1a042a791870d96200c40287a10d7a12d458285d1890e13943f285d10995461e31586ed162546163778b0aa3071bbc5335181890e13942555179890e45e28bfc4e522fb153c81e858122f71eec404517989ca40f42558797100945de1a38306a2eb07f41825173868a0c1a8b8c4970a8545be31486cca2db1a142e2516b85760e1a8b4c50f22b5459e28c915a8783116c32d43b7876e006c1e05165885611ea8b1c0db013d4586025842d22bf0e3c1dc515d8a9a16028adc4910969456620390d0a2af0bac1b15155892212da8a9c599032545461058308a29f0bac1845111813244428a6c099229705c40cb513f8d1e16ac2038541227e186a8a4c6250d95451e1d784b6a28b1dfc3db51438d6a13828a0c6b5066144ae8959130a27f18942a486caa27b1f3c307513b8d0a171c2e2804d07220ee289cc1f7006144de24784b4a26b0ebc2e5513384ce0d8a7f9c4e91fe544c6314860ca25f16ac30d512d880e1502895c7c90f1144a63ca854f224f1edc2bf512582e2150a891c5af006144862a68536a23f12247efcfdf0f51447615d8384a2371fbc35d511983fa0c2288bc5af0b5a00c288ac45f0afd444e27d84a9073644460cc8439035e117c2c3510f8922150282ec2d320b9190e32180bca21b06fc05e510b840a0c12884c2670c39441e2d585c6a20b099c1ae51038f1e1eaa880c2eb06b943fe15e90fd83b209c287dc07500de108a87cc7f10f99108e2358422a1ef1b841af50f5a09243ce3d490f18fe21aea877c5a10c1d43b624485388ef71ab4372400780ae1dec3bb90070e3e001c10d50eb80ea112438d474180ee035c05e41b7836e1d0404050e980960272858c0e52161418e0729062a1cf00ec02a80c321ca1f643968710a1cb062404050e38b62186a870c0430139437e2b190dd892e150286dc5b10cb1436604087410371435e34581dd006216b410850d5867e04b2869c1a90626044a868c4970ab61502867c17502f203ec2a050cd8dfa086a865c099032943263378480a0f316e483c50c78b761a2a862c2b505bd404603982a72021400618980ed20021ccc08950c38ffa0ee2860c48f096542fe1748304a17b0adc33682dea17716ac2e250b98832020a85bc0c10066018a85ac0bb08f942ce2cd847ca16316440e3435186a206940b350af870a42b61c382f106c542ae06f806aa153196c32c90a78b621882852c6370179428e0dc80830e831c4c3a050a18ffa0ef284cc45b21310cae19583250d153e7e1618f9ea13f16ac310509d8e561c5284dc5b10bcd40d681a81b8a1331b8c8484f678e561cc47b350978b861a2a84ac02f077541162bc84bf0372411408a5093822a1cb439350918586196a847c11520aa05a2846c4d30255422e31085ab0b720842844c1dd0421421e022806aa10b1b8c1c2506f8ff6187a82bc2c30db20e12815c6e305860e1a80fc02b01ea0c1c1085015858602f2801c7a30cf91c3638680629ee7036c217809e9ed31d540314f678212139c08a4801a016018a3fec39307221a2a3fdc2c30db20e1a3fcc7bb0afd1d66062803d050a1d623f9c0e508f90cd61b38106865b0cb434183348eb301bc3ac47eb80ae400a3f4c05720291f9e061902a8fc7111c80f47e19ed23d9a3ecc19d20dd1f5e0ce9056810b01bc042425b854a096a031c05300c5059e03881668433015c10c408780de021a0b4c07102d105ae038816a810301bc04043fb80ea0fea1e5c0590795087602b821c843f015c10f411580aa045208bc055022d046602a81188227015408943f980ea0fe2041c06f01051f5623584208f873dcc4e047bd8fe61f9a3d0c7f30f411da63f987688f171fcc3e1477f8ffa1e2a37cc7eb0df11cae3f5872a8e37)) (q (ReplayFast.packedGroup 6 0x18942ea889d0bcb17a433f85e4a50302b4940528d87be37a2944c3f307be3c3a941c3eb213b0f7c77f500387a63c0a6afc6710499085e1eb805b042e27361f88cf69023062484e47718ee2392c0c28d6a8ee306240c08d5e8e4b02b40e4463380ba382c0998dc4842f0fc410b4631891e451a246c6b1249911be34786ca8623101c30d42179036085c271850509f213b446b9137118d085e236846707ae016c68e881100be335c02e8c9908c211bc40d80b900a2008c68d9289025e05546428cb901da06744e684bb0a4215ac2b8852d09221b1c25b92830eba1c7c38e872506220c4c3c087711a0a1b8c68f86310c6618042d282172006123437c83f90076345c637842d08214a0e02f805b19ae0ab41558d1f0dc634124e6c05b00ba32640ce80ed00be335c05c80b7202e0ab415282ab1a3e338468286e30ade0e142968359139a3292408c05b017201d403888111a2e329429e9282a5130f5c02d80ad25124a2e0e48cb8a513206c1eb805b1a3614ac02e8c9908ce0f8c6868c85026220bc40e92878bfa0ebc4135285813210e2941c6e90add495e3559256a50305540e45061a0c20fe28e7c07103460a8c8e7527f871a0fe283dc5db0c650cd624484a90f261e9429a8181066a41ea47fc6ad1d9d214e429887103da23fa93ec3130eb949ee62f8c7d18b6060c63d4c5f98be31840c28ca098bf06240c08c5ea4f302b409781c91eb549de3748570a13b020c84e8108901b405c406851110153a7e9378cf69037206c74f80ad025e07241f8926324da04c4939527580b60f5c67b527380b60f5c64252718dc60cda936c05d00b60f5c64c526380b60f5c65c4e9f903649b474f80b90dce1bb42b8851724c53d6e02e805b1eb549be1ec83e51dfd49b602d926987ae0fc468e5265820612ba74fce9f1036499402d8d2924cf0f647ab5263904a11b4416525d9d3e0d2c9328f209d3f3a7c02e805b0696057a74fce9f0d4e46b2924c6a9067a49228edc6a71d9d390627c84e71199327e02d8d2b0bb6346a40dcc9f1c82206c37391da9d3f49748d68ecf1d3d497641291ad1d9e13e440f51db817201742b892630add46b68d684f50a0e23328d6c82509da2082767c05d23b53a7e28085071185390605c86a724b9327e40d805f24de3b3c02e8e4124d2327c93380b7015a49b40e48e9f026e0d0440c8313235a3cf2937c81b24d249bc64f805d07ba38ea937d2691036327c09d926d09da2092936c34b24cd327e02e805b1a52327c2608d1ca4d3017440d9268a4d70174934c4df1115499e40d805b24ca33fc40d92651e420f7478852658172017437385710ade1a9c931c49709b9497635185709eb73b447ad8c8100ba016c86dc13119293d6e02e8ed100b632ca768ced1026e04f46d54ed19b7e04cc7044875993604c4644481b90361b0c09780b9015a1bb40e4848110e93b3602e805b193e33040988c8c90f333fc71481331bdd21ce4398ecd0ba63b42439c5d70baa3d6a40dc81b0696145c28e86e709c6497486d926310e621e2931c6e721b602e428b857109c63c4444e869f0792498a86dc0b9016e017c35285e70bd21bb486d526391b22334469857f0f6a3de42e986caa4c31b3c92fc7f91011497605b805f00ba0cb4354833305e20e1292dc1710325496621781989b5f04dc09e8daea4af017c31d85e8a4ab49341de4835a49a209a40ac8351029494e02f805d06f60bc419b52519fae12a2927c82b07922082924c05f00ba0ba4199487580ba016c7128cfb026e39fa439c87710ea4924439524d80be492e2d485e6a0071a748018fe8a493121c7f4857f0f3e1ed27e0c48723023f047dd518182064602923c6170c321782922c29f0fd5490e07c8192a48309dc91fc2f106bd48f60e6923b855a086a91cc0b10292072291bc6470b62178291ac42d071e103a919c2a3018a1c7a3c2c3fb0c5e1ec43c2416b8a6205aa918c499245f0e5c345508f87fe437a4e6c1a301e20604098908e8593176c03a860703a21fac10d825b0e9e0b243b8862e8c2711643098397082124863e787aa90bf217c490890f02062732490c0ff020a255242fc921133e040454148159026207c0828814906b217c41a81031079217e08080ff10bd48b602e8127004a02f2915c48f24531ad4345522786763f9a912c49709c119ee2a692250cf619dc30490050d9548962a6918b2431129633d84a50b81488e3c887c6a443171c2e2804d22bd487e35a84d6a43b10e42ca84b2a4370bbc18452198a9a14ca90bc6270b4a182290ac09905290efe00b83bea14f01f403d90a6a427334c75a83d31d6d48467578eb90c0e3b02907c07700f6082c14b520d83fa0c2a905c07d00ee10d2904c07d00f619fc3105207850a35d2902c07d00f21512807c38d201d20ce1b48832a3ff01f403d909f00ee00a400a91fe8cfb19f43cd84a8a4071fbc7ba52018d5a15aa6dacdbf1b6a060c69d483386d620ca8ffc3bd086d47f603b807b052947ee10082909b7b112431987b10e45359e03d8d6723f6060c0c28dbca3f7359c03b807b1a6e06046b151f987ee18228fbc3f70a6547d624484aaa3e701f403c8e42a3c7121c27584aa9c8f0fdc3074e438922151a6d9c07700f60a5a6b3c07700f601e46ab8e43031236ca6adc1fd052d0c666ad83188fef1a543fb4d5ba3c637040c28d668e03) (ReplayFast.packedGroup 6 0x44dc41048878172164c2b59137110d028e02d805d193203b40518ca50346424c64240a38076016c02e8c9901da017c66b801f02ee1dac0bf81090e4e1cac396871521a6045468280a306b202046438ce09187138c02e915b1182137c2a4855b103622c64618505118d075602d88b11a3207541f68d1a990b00ec0c2810883ab016c0ea800f00ba326464281311ba9321664281d50976347c28c882f0de217fc4164d1f8dde149a642c00f00b633dc0ea88b102aa346465c80d100ba32640ce857501da017c66b80511a3e06e43a187310fb2434c1868c849a3f062c0074c85a35e3412474c189214522c60ea859500b6017464c8d1b097e163c68e48778076208e061881083ab23a443b80b9015a120423e805b001e33dc02e8c991046346c25d805f19ae075429088b1190a347c2ea8905190623e28b6c685096d321643b80b9015a3802458c4bb0172016c92b85711a3a153c45841d586960752474c877001e016c67b81d5190a23a42fe92a2990b02e4056847d00b6017464c88231a3612ec1a5852119070ebc46ed16d096d21de02d800f19ee07541a5805b1a32003c67b81d500ba32644118d1b02aa32e446e857b11e6017c02d8cd700ba326467b80b70bfe23bc2fb88eb067e495c1c388770626341246ec05b097602e468e881b042e15c447985ff11de17dc92b88ea904712fc27684f3103623ca0eac4bb00b6017464c80ad235a346c294881b03aa346494581310af620920eac4bb00b646b468d852910361524291805d193202e4056847d250232e409888250a96208c2488541085212da007c05b03aa2374642805b07a2320a003c5d7053e033c00383cb0012003c92250358a5614a46fcc48f096d37de02d8de198f634341f18d189bab166465c4dad8b3232f2647c5951a31321e13f828319d608f46654c7f80be1ac42f34c7b87ae463a46ec3eb11b9239609b903500c523761ef81d51bed22762fb85fd1056209c3f1c5a90b891ebe2ca848083ab4a7c44e81d507be016c05c80ad24e632242acc59508f907560ea889d253e239463d8dad07be131c0d585750832112c05c80b700be016c0288c8918fe2374214842f08ea165c2eb8c8718b631f43f1838d01861dd43bc87770f021ebc38f83fb0ab20ab430086c70cb2323a6d6c05b00ba0f7c63c4c7b91ca075444e928d253e0f7c02d84190896017c02e8051003e322463c8c7f085210bc643838d0bae1f8c3ba878107f214b42988c7b02ee4a040cc48e587ae227246ec06f00ea316c2168c86913b22746fd805b07e2321246cc05d0d0a19fc270489da53e1654946929f03aa152405c80ad00ba120423e84291b5a37e40d584471baa12c42a086c31bc2144446c88cd11ba155444e48d9a53e07542a4928d00ba02e4056847d1b5a06ac2148df9088e375424084b10a821b0c6f08511075e236447085fd11c923662a6854b0dd223626f0c05d1b5a016c6428549250214a46e284e1026e1ab441188250a9a20c26eac0b9015a11f42178d4100de01746d6805f1baa016c64280b9015a120402886c30ce214ac2908de1025e12ec952528d80b64a3464052b3990237a41ec8deaa5631a2434184e0a55f4abc67b83e91dfd4abe1ee83cf19e94ab634986baa5571c0c25452a987e638e2953c3f31dd946be05b91aea54b032c14f871b202e1c240008062a5470d2c47952a187b60f9c686529f80b64a7c64283db19154a7e1ef83f31bf94a7602d83df1f514a6e1f583f31e894a5e8ee925387be17a28eec05b1f5140b6152902c9bff1ad48ee4c8d861a0e1a47fc6af24a523d673f83d91cf923161e88cf4913b1ba447a45e987e20fcc7a941d580b6075464285e907e237ea2f4c1d50bd2016c6428dff017202b41f98dfd0b12206c47984810bee17f447588e924ae12342b841d587be0754377881a83ab075402d805f18fe32342f4889d118a23cc2eb85fd11d6123447448c580ba016c47f851502b5227602d889d07aa32242c788250a1623ca44ec05b1916162c02d8c8b252e23120eac05b191a22740ea881b235a14a464541d580b6017463c88ff18fa36f464585891189074e0ea81d30df536f609c84c1104123fe2c6859119160f54644489d80b6323402e8c79190217a444e8c7d02aa322c1ea84c119121644466489d80b6323402e81af02b6162c02d8c8d0bd202e440d880f119a15c42b585210792124447584b7113a23169398c88913b1b1c02e805b18f2067402f8c7f017202b4028848108fa197c31d8429085e323c6438c5b055a030c6de45e9817202b402d8575042e17a440d88ff19123234645848108fa106494b88c50a4215ac24884b708520ebc44e48c580b6322c02f8c7f191a321401180130a2213441e885d719060ef492688c4a5331de43bb8fa70e3e001408a5297817202b423e84190902016c29585290c62123c25b8429113b321c02d805f18fe321444e92958bae23e448248ff8aea206c05c805d09c6141427c84ed118e235c26f88ff22b615ba8c7c3d11a2123168c788c4906b20bc35d85f70d1a20ac2fe8834a52716a42e348f98bee17f447c52918d0a19fc26e47e780e21f9a947d0eb0e114186155900c9d9f1ac47674e018cd612022f4c3df0bd122761c684450172173c92b85710ade12ec2969061079517a610b80b9015a37ec24085e90cd638022f4c05f1baa))) (q (q (ReplayFast.packedGroup 6 0x17402d8023002611f41dc91b50e1a165c2c88cfd02be1c3e67f84bd10411c3602d805d059a32540088159196636f44108cfd098e162467f4633817202b421785e988fa1bc423f42cd87be0042165cf251e32181c76d40a3898e208201bc1ab098e0452008c01101464a0c1658011001e01740518e23026600dc01a80b9015a0fc4786859708fa10642178d890182018c3858713010605fc7cb42cb80224a24051c03700220b3405192a7014618cc01b800f00221c3405c80ad059642cc2f4470d8e1a17a4390875507e604cc06580b9015a017c0288ecb1ea20a7c81787090e161c4c85c870f1ead1d5601180130ea310a47c5915b07711c861f98d9a8e1f06ac8e6470d80ba4aa2051c0a3006d020614280808c6700dc008929b08c2118e2cb928088c30fac1f88f42873b08f42e342cd814617a405c80ad0b3619c424042cb8bd210bc94d40a38b324a0201bc011001e028c73e82cb1ce600dc23080b9015a0fcc1f88e950ab23a4a01bc05d1c1603b402f8e6b0c6600d40288023002635ac03780c1059a118c38a8083083208f47338037039a1c2c37b8729073a042474786ff89460ee2231cd6b018218cc38642cd9ad6030402e8e0b00be39ac319803502fe1dc41668e8703524182166c01f02ea0d3c8e28e6f059a0a0c11e8e66859b017c73581d1054a03047b482588597003c02e80a31c1603b402f8e6b002218cc00f902f053e1c243a8872d21a63a1c166817f059635ac3b891c502ea39bc1a7919e8597003c00880a3059a05fc319805f1cd640bc38786ff053e032c0568013013609e4165446187e20fac749842f1d1d0b3602e8e0b01da18cc02f8e6b205e1c2c3948713019600d408484a307e23a4c16683eb1d1d0b3601180130772106421780831ad5028e23180a283ab15d423040a3859a028c008800f1e1a017471b819d01da04f40648035252e018c47287090e1615d439687290fae042425d84a303a90b360518011001e04f406480ad00be017400f801302fe06240c084631d9238dc6cc8e5f033a026c0ba8279069e0b34810828b1d5a3b7c01b81cd054a1d52166c01f02ea0d3c02e8e3700be3b2477582cd205e40343848f2f0ea247148ce8ede88c70fc400842cd803e0a7c15582a51dd2471476a416588c22102051c0a3033a01740d08e3b0022003c2c7805d027a032401a80b9015a11f420c83eb1c6a018c217870b1aaa1c4c0b540a38022003c05c80ad014611f424082cd02ca118a386c0350e19118e20c813d019200d402886710cd60fac03187090e161c4c0b58d831b3e365414f842921d6365a0b2c0b9015a120423e842f085604f4064803500a219ac0b282ad07d63d049478062859b02e4056847d0022003c02f8eb7059a35c421783eb1d8d0b3602e805f1c3203b405c80ad08fa106409e80c9006a06240b588110e2a128c3988f670fae3b2c25d81d58d8614820b2c3eb1e91028e008800f027a032401a80a30e1a1d0a051c5750022003c09e80c90372003c00880a3031204f402e8d5500b6163c6ce859502b6366c8dc81d4814706040bf813d00b602b402e801f00260274217842b014605dc86881651c6a163c2ca8f4702b63d140eac4bf104105960568013013a10ac217809b00ba016c2c785950a82056c25c8689102a207c18483a30416209a051ce5b0b2a0fa4730401180b6003c67b81d50146346c0b28cb90022323c2ba805b00ba32640ce80ed0262045439887430e6e1ecc00f80d1037205fc0c08ca502ee14b42c58d1d0882155a008c05b00ba32640078cf703aa059465c819d01da04c408a87310e861cd437f8fa70e5e004468c80d108c206e40bf8189059a31ba230c57b042d0b36068805b00ba32640ce80ed0262045439a86ff1f4e017c66b80ad00a2004c04d827908c23384166828b08da118c675880f053e1c82230c0d100b6017464c819d01da04c408a87310e861cbc3a9805f19ae007c03982a503a2405c12c8461069e06e40ba81811949004602d8cb9017202b423e84810cbe0044443803b008231bc2178d0c910f1064389805b00ba3264076805f19ae01440b58c6f085e343421582cd1a2e33841c5883c859b02b4009809b04f2017c02d8cd7051633ac14f80cf059905ae0c4816a80231064394871300b6017464c8cb9026203b402f8cd7016e0144009802102fe460c2538c6f085e10ac6868d1700820e2c083883d00ea004417e8ce1039a09c466590bb042120f603981d10ded129e01d816b8186020a0b2c05b0146346c940805b0146166468d40a389c6028c27c84ff02ca05ac02d805d193204d4271801f02b6321c4108825194a137c2ad817682d73e5c2c986ef2372235a0b2c0a30946016c2538d0d09fe13e402e8c99026a05940cc84e302d615248dc8821037a39020b5c0ad00b634742c981c924ba23ca0b2c02300260ee402d842f07da3462051c05b00ba326409a84e3003e230c0518c6f02ca32940bb818f118d059602d805d193204d446180a318de138c07680b903460454397873b110e321c41e8d1f1182232c25c8165246a345c0b58d1d0b2615aa68fc05d09be164c7cb483d907e44dc41e4c8780b6017464c813509c632e40ad81811025221e02d805d193204d407681a3022a1cbc394873b014631bc27180b902fe04240b480411a1a48d468b85311a3a221c463c15b103e) (ReplayFast.packedGroup 6 0x208c65640a7807601fc00980230776106407680b9015a016c02880a7197a32ec2408445071a197c10b8335196247243d781ab034606a46608ca1196a15c43eb86c70dc61f4c83d8cc2866b017c33785e52529085e14f82ad196219bc661421582aa04bc076805f00b601440118013042e01bc01d83351a42336c65e8445071a06740c480c3014e10641dc84a30a36147408487350e4e1cb437a82150fb10cd610b839b02aa04bc3aa8419075e0e7401d84e301da017c02d84a7195a33640618334894f00ec03f80ed00b601440538cb11976472414f8445071a1ebc0d581a3035233046508cb50b12206c29084bb0fae1dd425347d780b6014400f8713107a020c657817f23891ebe02880a7007601fc03780ed00b6007c3ae880b06261c4c41e8cb5010632bc0bf91c518bd029e01d806f01da067406180a702d5085e0aa812f01da02e402f805b00a2085c319875518e23184632841900ea11141c6819d073a31a4067829f103a202c25d84c70f0231dc1fc85890e7314b42b5439d8ce21eba10bc155025e03b402f805b1a42336c65e8c73088a0e340ce839d19de085c08a87370efa129e2eb83ca842f055402d8cbd033a017c66d812f002612ec2638d270b16206c10b85211a0e0ebc8e3900119c90e760ce805b1a42111403a805f19b604bc0768051019e0a7c40e875d0976131c18683131a4e341c8d7821781721b6c2b841d580820b341e3870d02aa04bc00780ed002202e4056805f00b6008c00987d703aa0ee420784110946146c288821719b632f40ce839d19de129c14f80cf18e602740c9853d1a4e112c263880c873b0754009804100460eec05c84110b560e74386421780221ce445c88b5098e085a39cc05f08ce11a446688ef079223ac31a85e4894f00ec29680ed197a06740c481090e4e1cb439c803702d2349c29e8ca883ab0f1c02087d7059a1c340aa812f001e03b4008805f00b6014420c842d102620440ea8cdb197a06740c480c3094e029e38a87130e62202c08a80a70786044a0eac00f00760b341e3870d02aa04bc0639263033a07544744811859a004402d88109027016c037881187ae31ca3ebc4290ea9010616683c70e1a0554097800f01da004405c80ad00be016c02887d71022204c0208819033a165423e841908560f4466a8ce918da0a7c0678189094e1c4c405481980b620561e88cb6808300441e382cd1022204c3eb870d02aa04bc00780ed00be016c0288041102a11141e88cd5196e33a4681829f033a033c93e481580b62062020c011078e0b3440888130fae1c340aa812f001e03b405b805f00b601440108815197633646878ced033a0e2402080cf053e202c39d87130dee20f40e68ce3199a20b48c8826f194e0d3c0c08166905b09e414690e518e120760ce80cf202d2056008870d078e0b3440888130fae05542ca8445017202b424080b700be016c1e88cd5196e33a42eb819d019e0a7c3748c8d0fd1204e409807500b62054215881987a2343a40ac0b9015a1562409c06f00b60f44636480b8e5e202c38e4811859a37da407c05b003e05fc0c091c519511cd607690170e3612ec393873490170f1408a47d7859a0f1c38680110fae37da0dbc0c3036d1f5e3d7866f00be17941a582d9047a0d142e6805b07a223e44298cc88f5f02e405687ae8eab02e40568023002611f428d83b8866b05ac4088445071a1c54388872b0e621ce43b98037066a0fe239ac10909461482390c48925550f1e16683c68b1f1eec2c343c780224a7400783c7026a0044260870d0b1e1c8439a859124d51cd639a88cd0a0a0d2c46b473580ba137c89b8549103622c427c84ff11e51c8602e882109be15242c887208b1f04d4260805d00b6056c41084df0a92163c390c8251036141441743c7801e03b4008805d00b61c8439a8cbf02b606743eb843f078e0f142228d251056208408a8d231d9e1cbc3aa881f0e26344c1cf8041103a05ac2158c748faf1c8402d800f00ba1cd40ad8cbf00be337438680110fae0c341898d0910160f44689863318ea06240cc88129017016c02e815b197e34940ea91af10491f5e405819d00b603b402888190fae1d7406880c31a4a203c63a47d780be016c66e829f055a33c469592970cde20b41a085ff105d1cd6008929d017202b400780110e421f5c23e84190902017c02d8cdd01da1c340e3817f102a31d401d883f0976210439787350e26401c04180c519e219bc6958c9f047a48f4668484180b6017c66e80b721a6045c684830d0dd20e1a41fc05b002202b400787210fae02e4240883f24ee34a241fc011098e222a40ac05b101f18cc1e88d128faf03b4056805b003e004c2ba8591237234a40d5844b098e00dc4108737037a1ecc41f85570a5a05dc65581850a6231d4691842b01391c8602d800f025e04c465f91dd0b361c92386c00f00b61c3439087d7026604d467e47d78e42004402e805b192a0f7471347218e1a3d6c2cc92788e1b016c166870d24ea33ea387d1b50a362082386c05b059a0044462805b00be02e4056870d1abe1202089c03b00de03b40ce816b01861c5438887310df21c6c10a81128e1b1c8420c800f00b60b343198c6b0076017464a80ed0e1e32cc386819d02d612ec38a873102291c3e166801100ba016c2cb859119fa057c8dc870e8e430b3400880b9015a)) (q (ReplayFast.packedGroup 6 0x230c477490d9bca37c43648dee9187098c0b983ff080601f441b88b5006211dc04888c291e702b4048803108f20b6c21c804d0531232e53388c786de26e2462c103020a2432443c887164e23141ff88c711e6232a62ec2010b9530f6347862d0b4a1f4c3084b27918a0ffc46388cb090223e637688b111a523ce240867111f123a610085cc918b098c0b988cb07fe100c03e88e9090202b446248e987fe01f423c883711692316462803091af0e8c8d948cb91ae232c03e84390a7e100c4748b2711e52cbe8098298964f19fc482c2010b8d23e6100829891e7079413b80b7056200c414c80f9212d23be458885291d706cc49d48e991960ef246bc26302e610e4201807d11ae0ecc41b803091af10e41ff840311ad2396530836f1365235e03e83bd0026013446088b4906f20dc42a48d591161792469ca690bfa29c2466c1df057209da465c01702e9231e0578277005605d2462c0e703fe0a62461c439009a230616b8298910f0ffc20180970122221a45ccb270c5a2cba45ac25f0179221e443807d1162097c05e883786de20da458c36f06ce26aa44ec36f137d222e15e8658910f221c0b98852910f01f442a803104c6214e4ca836b14a91e16224878485930a74164484381864362420c1a1208906960d290108103033c04040518186014241fc06f246520f602b91ca906b14446ff483183524002077c0ef190920be1ef929a8cf718a433d482d81e2415221ec03b21c90e2e21e838a82d700ec0b547d980aa1f62042c0c1010920ae28791da90470ae47c14815902a208c04f482780920842412c38f096d208e00c801b04e202ec208482182e2151240fc1711033150c3448362902b02bc0588271005e1042409c45b057a02f2408c36d108d1e3603a88d51eda238a252c78d0f161e5c25784a905fe1292407c1710b1d2036178832e901743cc7b647d7802e00b489b83bc8fa743e435d47b38d0e179a3d7c68906651d56175835e8e6f09ec83b473588b20af430b86568e5b116c371856e8e4f15948b8472186d626d2387c3a523651c362fd85f50bfe30f237ac0d9051e0b7a337d2531f5119561b182891f5513ae01984ea8ca7073415582188c670354870458f8922150a2b0c68b0ffa0fe62da803087170e2c20d83f88aaf077c7db44eb818246a403144a788ae14f42b7446381e640da1e3c5b7080a186a1cec03523490cd60eb822e859b194c05d865483ab099c14941658096026a051c4eb09e213dc5e64041808e01aa008c5db2475003e0088041001e0f7c02e805b07b63272007c05d00b60104386801103aa003c1ef92811921003e00883df001e010402e805b014631740c481af03aa004405c80ad0332059464d848100b6017402f8c930cd617942eb88428147016c020805d0022028c02d805d0c660f4464b4081831202020eac59500ba010402d82cd014749b464d4041859a003c008870d078e0754020813101450a960c7809c8147016c63d8463102901060ea8041078e004415280a31bf214ac40d83350a92236219acc7f105617142f888268147028c29442a583aa01041e3801100b60a94417851318f620842c484c707a23452152c04103aa227210bc489095107560ea8041078e1c34008800f017202b402f805b054a085c099839d0d860cd42538cad197a175c48288f9075e11f48da858911a6131c76644a780be016c2318cdb0bae4a048da858d11a6131c69343358266017c2f280b9015a016c19a92811c0232f21cec05b0d8614ac19ac5951b59085e02083c70022085c19a85190a1e028e051881a866b1c341e382170d820a940ea839b0082138c008805d0046004c1de881f249a493c289882510361524270848509521e543db8586842f01040118013105e085c1de8335249a0e7219ac041105e085c1e385270d620e7210bc041105e0a940ea83c709c6085c41288350b1e1fd2152c2a5001e04c41e384e300820cd441a87f50f7620bc2ba852903aa15fc2a488d918fe0e762fb882a866b0f1c361870c854b003c0988041078e1c3400880230026209415286c10a26146492a924e854b003c0988041104a06741cd83c709c603b40088023002620bc10b83bd0a4e207c25d81150e6e1ecc19a82a50d76112c3908556866b1a34348924d10550a9602083c7001e04c441782170a4e207c1cd84e30022017c35d87ef0fda1e547bc82a510621b2c31285e50ba620aa152c05d0d5a158427084850951085e10b8041250d085e02083c709c6004402f802300260ee41dd91870a321c3c927882f098e13242f2924d0c4a1aac41882158e0e1b2a0eac3d70021029e0c581b880a300ec47440418022003c38683c7059a01040ea83d702aa04bc076805b00a2008c0098215077a0eec251851b0a3a144420c80a7042e0e746908cbd00ea0e3415280a5019e33bc11e8ccf0bae00fc0e690cc854b06741c6844500ea03b402d833519de08f466785d7007e07348e887eb0e4e0aac15281091a0e203c6724335833a0e3422280750172016c028829f103a202c2638781066a349a1cec12f02aa08540118013077a146c28e8511014e085c1dd841901da02e402d80510c6631c46308075088a0e341ce819d18d2033c14f881d1016131c3c08c77066b1ce41fc421780be016c66d863318c9029e0098023077610641de84a301da017c02d803b014e) (q (ReplayFast.packedGroup 6 0x2f7e0de91829577098c6af4ab780463652528cab716ee2d641fa8a5117061bbc5cf4a5194a22e8255bc6e7173d2a7e08190429507183c2d08b9294a3153466687a70f6e13e452847d38fa6183a528c581035e460a526c2d9053122761318d5f04a20fd45268a5114da227454f8ab715422a0a55bc60f0b422af48988ab8913b0fd4377889d14ca2a8430785a1155631ec55c4aa181320fd46744a51949a09441fa86e715421cd433c8a9f0dd62944541ca83151217e45454a5181322adc2448abb14a235ac5554abb8b42183c3e687d10f2e1eec88985f9155d2ade04c8d7115752a7e54f8aa70bf22a9239ac09908b21cd420b86ab072a0e5c0cb835b0d152a8652686e7156e2b0c2fc8ac4949b09443748bdf1b32298437886ed01320fd45268489154231c464b8aab1ae316843078ce98fa21eb46b84c71957a2acc2d0860f0f9a1f443cb8ce895432aec5668c711561293637683f5153e2a9c54e85a109f6183c3e687f11eea17bc5268aa11b3708a42f24d9988b2105c1c7866b25092f7e5518bdf150d365e27f86bb0fde1e9c6b8d0ed02c6065a6afc0991ae20eac6af8d958172105a6b8d28508a217141cb84169ad713ec68a8f748cf30dec33c4d5f80fa0eac1d98d55806234ae0b681969a2b1fbc3fa879519d31eec8894cad81ca065264bc489199a1ea43d387970f6e444a647c7ad10121b2a5efc3f50dda1bc45628ac7155a32b427d8ccd07361e9c3db9110830f061c47747c78d4e135a33cc6af0dc918463cd87c68c1b0e5c30641e783ce07642e341878e0e09441fa88b519d219e40c3861111c9227653f8bdf150d18466918c650c22227466b91310d1e1f3427f90f093371a3c27d90f3199918466328a6d14e644c43e6879714ca12243088a6b0b5213fc4cd4c6599da29c24cec51509ad184634b862d0c2226743e7837318c9267624485a50d2e18443e687d10f7a1eb41708d1521d9266e254839b0b891dee0798176830f0fd43758ce5030e0dbc46388e5138626dc244899b133a1b943bd868d0d5e1aac4da89a9137a3db417185a51f89267624484fb069e0dcc1bd89a905c61a543fb86bb0fde1e543d384ab21da3db4647499b88b21cd420b85a90c1b0e3c2e2418799ca29c447286eb04a20fd453781871336267427d860d0d5a1abc4cc89931eda3f1c7ba460d84a20fd430686e506f6264c7ba87ef0f96485c3078c971341183612883f50c4a116439a860d082e16a43e683950fe21a2c7ba82f11325061e5338a6509f6061c90b860d0c1e29ac3128c978b3a325a0c3c4890f9a1f443cb87ad030d325e35585e0991f040c416467999d222d4383825107ea19e46728d23191e33b41b78c9699db0dbc4e14c8f91ca29cc89886290f9a1f3c4038a710d1e1b341b98a6914ca323c2d0848902c633b2691ccdb14dd348622c865897bf2f7c5464c7b953e19ec55e4187a1da061c2554c7198f6333233cc6eb04a231c433c4c978bf226ea33cc3f514ce23945368a6f0cf226942fc899e8cf329c45348a65192e13ec2d08489030e183c33c84aa9a3f335c5394d1786e634560b1835e9a1f16a46704cf1a23e3332677c16306e633b63de82e106bd33ae34b862b0d952f7e544867b15012f5e5eb8bde99d31c1c37388b507ea1bbc66e8ce5913a29b266eccdd19c7299c5398a6f0cf62992144c24d0512092a670c6a50bc133764638cd706de26dc33d89c099b70dbc4e04cd99be219946f54bd78c562f5a66bc36f13893356314862d18553346314862d17b12ef62a6854f1779245e0828103122d333e1ca802d0d4e138491882f1024922d665b88b4999b122490c4ccb8952132c1e6857e999300c417c8cc389361a2a65bc45908e632d616c86729963138426b811f0a5532ae2448cab21d932be7bc903c995b2a8c5568ac5158e122427d921919573f242544bf78aaa2fda654c49b0246450a653c10502062422652c04d077922d616c8707082e0e3c011807d194a0a3445a84790871329638384170046097c03e8299012202f2479c48711e5327e1b789c30bfa26ea64dc7a50f6932660809042992f323c5304c938f4a43b2647ca6514d243b463dc5a1227a1eaa383cc7b0e0d321e27d84ae98f702640cb914d07fe100c0b7809918f6321c14c4c7b80fa31ea643cc8505ae417a642c021016e09da63dc1d903fe31ca5eec099032d221e3138bdc8fff1ffc35d4707910e1c1a308c5a50c5a184263bc1d90b951c1e38388b10e0e214a63ac3a31f6131ce13b8c61816e00c2479c10518c11c1e2a1849f0d121a14242917104c60d7c47987070de21bbc201807d106e00c45938c7186de26ec4e185f9138131863498ff28e0f098c128870718c20dbc4df83f513720dcc4e289c1136a40f4802913098df013421c4c61880601f4373837b11ca0dbc41b89c3137226fc4da89a9006213ec34982e3164e1aec7be89ba8e0f0dcc37486ed11ca0dbc4e189b9138a26d434784fb0e0e40f2479c5430d120d7c1b98263093e1a148b8840304a20fd44798c6118de1bbc5368a7314de44c431487cf100e1b343478699153131be2018c6106e623940c58a7298db1f3c632c8070d99318603e86e7106e00c45938c5f94d229c42fc8a6e91e7150c131825f093e0ffc201807d11e620dc05e418b94ce26545319179031645fa593c3b3118708342e54887910e) (ReplayFast.packedGroup 6 0x20de37686f1106d3d4631686970d953d061b68a349e330db45174837906e062c1fa8ee91e323d027a4c36d14313d1e1b68a0e9e832994538899b14cd3c66775836d141e266c50c4eeb86da2832774ca731b2f0db450d48378316061c20984511b2d061e41b81871dbf0b6490a4edb84e20d72494c10112513b3e17083629aab05dc6aa83609d9b153c3654d9f86e22682665c2e30d3e1bea657c5cd0b8e0ecc891418b9d9a062c6cf8e87195e399a3d1c7bb0f461e6c34c84870a9e332a766c18b1b3e3a1c65789949d0f0ffc7434ec98d0e3eaa763c2f11d5b1acc1994e95892e487a747c5a9132f1acc4cb4e8782e2207c2a1868906be0aec13880211cd6469a737c36d142139ae04781968e1f1c3c5394e6786da262a730c425244617026cfc18b1b3e207c657899506da207c4c54e5f872a48ba72dd2930bca08c43394e3789d213ec5fa4dff8b4a18b43044815902a452a6d6c36d1411367e657818b102a36b46cf4dbd86da28526d6c36d2296262a6cfd14b132932be0c5836f133f0dc44f849998772172a472c05d09c11f4e024809c83171bb40c58dad11c9063616c829283171ba40c58dad1b7a06343e949978452179a3e9c6f113710636378818d03171f4c2ba818b13270b646cf470f8c5a29aa0c5cdad1b7a062c465418d86de299a0c5cdad1b7a33946d68dbd18ca1f4c6d68dbd07ea206429f818b06de26ec4d883a51cbd062e27d83f51c6e062c4cf89a7132e0e940c689931eea1fbc3e0877f0e1e10940f5807f052d0636178835d06e6396c6ff8999195e1e4a0c5ce3709f60fd45398a6914be0e940c58a47031a480a72fc2d905260a540f5807f0e1e488c212418b85e20d741b9818b1cb71acc720c4d709c204842954e3794d217bc53547d38dd21f4a6fbc36f139d1f4e6d686ed0fa623966de88e48fa736b43e98dbd19c930f631982988fa737dc6d68c3d0de2098c1288dbd07ea386471a836f138626f42d286910fa6231a71ac5a90b8e1714106838f1f46104261ecdf71b5a09443788a7314e2299c27d8c3d1c6a29aa61ec3f5187938d62d492209c33127c0b985429c171144208418d8efe1e540c64e0180fe0a626fbcdad1b7a23946fb82511b5a36f41fa8ce506de26ec4d890ef074a1f343e8878b0f221c3c21281eb00fe29326fbc6ed1bed37fe4cb8999074a3eba6fbc6f107ea36b46de825114e2239452f8a6914ce265453683a521de13ec3e687d10f2e1e440c6c4af031a10926f8c6b10bc1375617891989b7b05c42a18819093e0e5413184111f46024c0cb4dad830e207c41b4d9f84020a4a6ccc38f18b935560bb90ac996f12242438bec906f061c41b836106c60bc46aa87fb0dd20e1c1698672906f20dc0bb802d196e105a6cbc459196936560bb83629ad741746b581f9052535c616c82949aab10ac3388294906f01f40c3840307fe20640b988371aa935ae82e80311abf025c14a4d55a0ba0a4c14a809703e600c264fc42908a212cc2498491082d09760c3825d0c1e2aec3b58bdd193d33a6356868a993f327c0c34ce388a2120266ec6a50bd5327e477860f84ba183c55b8ce304c6026462f807d18f5325e03e86bc98bf01f41c78d548c1f097462f860e98f73dc425b4c5f84c601f455b8ce31ee2451a307c60f0de21bbc63d48538aaa14ca307cce50c1e098c03e825d156e338c7b8825107ea325c4298c5f118e0dbc4dd89b5136e43bc4908f6c90a7098c03e825d156e338c7b88c9719ca0fd43738cdc8faf17f462046bd9ee212d2307c60f04c601f412e8ab719c63dc412f87d709c6143c2868c9f192e0be4654835f06e6214c35684e1021a319435e836f13520b8c3fb4ce380360ec404b8cd7882e114421c4c9f80fa209401847d780fa12cc1d8838f0fae00c264bc60f04c6097c12e86e90dda31cc25a88530a52097c1318ab700fa209464b48eb91d626ea64bc03105f20d7c07e811d070d214e55b885298e7006c1d88097082e11cc21c485380fa12dc1c7803105f232a41c3835e8c1f098c12e8ab700fa214c7b884b518e6183c28c8c7a990b0dbc2ff89c08c1f31cc3078c7b8d7a0dbc4e085ff13851af653785ff14e1183e12e8ce518e60d6c0b1825107ea1b9c25a86bd0d16167430787d10f5a338c4638cd706de44844db4c738dda451c638cc9f11a52bf62a78bec90a7005c0bb425d80fa124420183ff0a862bf46428853013205bc33a825d18e5214e42984910a862bf44584bdf8d1e43c2429c4910a862bf442948f98922150c57e84b7075e23e212ec1d904ba0a6405e80e323052bf6201807d02e220dc383c17304c612440188675876212da0c3c707030e026433a8abb15e71dac0cb4abb805600b413b80bb082d2a863d3912694a30d9c58548b586ce2c5233ac1870e0e22d452886750e6b17fc5ad467594a21cd404c825107ea2aec5798aa10c1e19d46cb4af396f22a0e2fc8b728fa713ec3e94a518e6a0fd45288a8316b62d745a88b5f0dde19ec5a94a8394a21b9c5ae4a5195761cd412883f514a22bcc5508a83226243bc5c74af396f22a7e2fd8b7294a309441fa86e716f62a8430785a11721227617183008e6b2d6455d889d14a202641fa8b770e6a2bcc5c18ba10d1e2a7c5ef893e95e7325c5d0473596ee122452880990e6a19e43758b8309f6345457e85f91eea2bca57ecf7515f9))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec79e4fbf85ee0be40184cd78376066406a815a89674554259460f8d761a543498ad4896712dc42786e71e92213c2598cd70dd2123c3078f471f6b1fc42778509126933b60c9819701ae072266bc60f109e1ba424784b31e8e40bc25c84e31e921fc666b869506da36f43f890d91419335e56b8ad115aa2b8456f8c7788da0fdc849460f909e1a2434291350c1e3eaa630ccd7086d183e24986e90c1e105c7da843701b61202307c0790d0a44d405c8ced086e025430744b385e20dec357835d096609c463b81e489670dec178835d201202ec15e867918c215ac26984b29ecf0ac41384c61891e3d9a369c17108061b4c36d91d918c23efa804c2f106f61abc71a83369ecf1a241ae856b01763d6a7a0c109201206e263bc6890d0a0dec63b835c99db01e425b8685226a1254249841708a23d9c89c484f909e12440b88547101e115c25b8a33875e28761c78410909f365c50e8c830ada43341cd90f91e8e36f4868884f14663d041fb867b06da290a519c36d1449213e1da83ad091e28cc1b690eb07ee19ec83d884f10a216a43588ceca1a3438486850f99fba15b2879c2f70b5e1a2a866ca1d1bf215b2856c3f70cf5287650e8d96a127152c5508f6c943b23747a3909321e636f48688a1d1dd533b68568cec943b0ebc2a6836d219a19ec31483f7144a3f742368a1d0d3213b492f86caa1e723741d7839b21c23d1a875c5ff144543866de90e11dd543962d2862d231a470a870c54d06da281c1fb84670a0a10848a2857ea1b30fdc50350d18dda3d22519c36d1465433651183f71446153423d8f5f88ce3d7a85cc54f16c142ce1fb8f509d93171476485cca15b0be434550a386e61f1a849d093212f115c2b750438b52410a849c80f19061054412c395104941ee2a6867b1ea228ea519c5ff146541de2458555231614ca830c5550d9541560b18538a087343c2f3845905821962429c48b10a51f1e35482f106ba0d7c2ab816d0f8d40be28e84b89efb145c7ce4edf85e20dec1af481f85e20dec1ae4815903e3a1c40a4ced80620bdc2b04ce58f521e847dd4c73871e1052382c48f0e091f5e2ff87d68c1f07dc7b8425d84ba33943074afd824a138212ec25d14da2bf46768099030e33946398ab71efa02646398ab700fa3dc413181f3052d33b612e8dbc99cb061c4078afd99ca0976376825c90ab153457e47c7866e20341a181268e0b143c3e3425d8e0a183c12e8a71030e1c1455b807d19da3b7c639902f10aa3dc2817cced1dbe02640c3870518e62adc7bed02f1efa4a12817c1871f1612da76fc25d1e91367e35985b50d1533b612e8cec9ad715542a68bfa98bf367c4fb4b458d6214a212ec70504ba183e20a838f072a12dc0c3425d8dd21c14307802b005e105c05d825d04c63b7c6aa425d8e0a183c017841708b202ec17b8019030e097455b807d168a317c2f78d6b14d5317e17b802f082e116405d85ef096e1a043428c5f14d538d62ab835c968b2d145344d6b9c6a155c2f24c5f8bd6317c2ab818a98bf1a14340902e968b0ebc4cfc5af0b89183e0c3807d0e0a2adc4cf8c731ee2183c6b584b6933f061c3828ab700fa267c5a28f671ee22adc33a8c5e9f0701ac1274c5f896e10b462f4f67812a345e1d88438992f0d8c1af82bb04e12d162288f8b082e0e5425b499f933e0976374825c8fe31aec3f7836d0f4e283c5068f6d1415097637885fd0e0a097420a838f072e006c017841308b2114455b8187192e138c7c1838f072e0fd4821868f0d761fbc3fa87f10f961eec6ff839707ea2d145b98b8b1ece345a5a2ce5b168a2dd42a6904588ce15fa821c5c517253e0e2e28b7e84bb17f412e4f7d98be21561318ede84bb1bc4374818706de1c1412e88551cde0fd47c18f7d1b2e3bac7a3854d06da3d44509425d830e09744dd48558c1e3b7a12ec85504ba264a71ac5b51c6a0d743408387205f08ac2f54e3580560bdc2b0835d0d660e1a6b8c3ed07ce0f6c7a14bf58aaa2fd26b5c42d1ae123e6343835c91a713cc5fa4855875e3e0c3068439082e02ec0588f5b0136005c6aa4705830e203c3828c648e0f16bc0fb85c68e0b234c0c3870511f2203c03e840307fe399c248880f0a86386442a899f0e0e35aa47cc187101e0ffc2018e1900fa23e40078d6a8e0b234c0c3880f0e0a26547338187101e386471a85f713791c161b781870922203c70c88d307ea267c3748a730d1e38d45358dff0f9a1fc438284b49c6b4a4c0fc8e34a04312dc1cd91b2a0271ac4345500185e20de41ae48d3830e203c469900119d930b661b8dff185940064698187101e17f4800501188a2403622c8672a0030dbc4dd4ff389c612d27e4c5fd14d13f1e271915a9f8b12447dbc04d096d345e2a687a9100a448441bcd171fd9061e41b818716b13ea63168dff200a470a0c3c6ed030d3e5e17886a90d153d6e7ad8270830f1ba40c34f8388a2183420b4f7d8b52396c2e284590756105a405c60d0829061e378818683170e1c1ae4187906e3df40c5880b106e0db40c38a0886cb0bc41b2480b87ea104c20a8459072e2d445af8b5d16a61a3c2a68f5116ae17843588b4f09de202a7bec83714c13d466ff90051ea120de37488369ed3399c4cf4ccf872a333a733c36f1ccd267e4cf89948227015c0894f678d061782667cccf0a2e135a7adc5af18ed) (ReplayFast.packedGroup 6 0x1fbc3fa877f0f2a1eec2138c870afe161c01d8103034206da500c4fb06da281c53a848914023fc61cf846707ee28de25484210f1e1e624fec36d146e28844fe8a2f09fe29d61cf869514e92a1e1f1857e94eb3fc410b47f1873e085a241c4830d7515f60c387f1091a28cc8688edf103e058c37490b30a9229d45338a65091215f43db857f14ff11b45374a7594ea29fc54390431501434624687f114660bc40c390d114ce299486b87a914e629b452f83f71999435e3cb8217073e297a868c48d14ea2a3453f8a8715020fdc2a6846721b22b0a3f8c7f11e9142ce33c82bd04e13f060c9819701ae027a51fc5f7147d3d6e2448f8084e33d6c1388fb5803200bc1dc47f1830e1fc476f81631d0e0db47a38dbd140e283427d83f7073e32aa7b0c0470491266e2d491968fe3061c7438d9706da3d1c6de8a07141a1c9e1fb899a8b0712248f54449840e1732164c5af0b5a40ba134cf171e4611241644187830e09a42c1872715462adc374886b0b8a0eac3f846d3956e17142e383ab03b640ba2c1c1870dd221ac13481711546160c1d586d30fe31fc42e34f5d801e3efa743c48d1b5931de28088e48da71ab434286870b5e1b4c43186db06b9160e0b88aa3030e1ba443585798b06267c2bc902e959b3d245384ac79b5a2982551c01b012a0ecc6304a9586da289a46cc2e30d2a0c5a259c16d02e201e42d785ad1f462abc817418784d21234379818707560ecc2598a95156e171c7d586890d062a8c1d983ab11b210bc0cb4ab78d0e16bc64b4aad8a0a2d4a551c497152f151c8b08196952b0d7c1b0801d05ee218a46cc68b21e60be41aa8fa3082e10d403b8fbf016e42ba259c2690de6061c1d983ab00f205c40b684b311b21fc60fb87f091b332bc46c85c6896701e42b780b909663e8a519ca33156213e45454a338a0a13fc54048e592e613e44ad46d380f243cc472902e830f3b242468171030e15bc25384530861061e0b68079030e10dc04a85c50b9a1a14343867f11b2435a134c26902e221c451986db06be0d8434482f900f6151c3698a8f812a065a519c26910e205c42b8891f07660ffc2a3849f017202d41d580310d122a5248fc45307fe10c2438ce87104121b622b857090d701dc03e80ab016a47ba40bc4170869007603c801d21991b5640b86d490cf079c431485d9f7e0d72051c6d509f214144ad80a317851b5642e84ff0da921962a78fc090c73ed4817485d977e13cc5e644b383ee32ba134c269001e12ca42dc079004e325a415c1f7205d12ce1d983ab23ca1c1c817426989661ba4246858304d11b562738bfa85933c847918e271e1e3af47738ed91e2e06ac1644583815a160a134c2690af316b42e2426998c215e403b80950d061b54134835c8af331842bc8077012a43cc817481789f214142768bc28e4b1a3c34a869115f512ce2b684b30de51b06093832c8b0702e455b8481086109a67ad80b704d240ba2bcc6850d1212842e5816d1f5512ce2468187086e01dc04a85c50b5e16b43f8448d91ba0ebc1d683b5091a12cc1758fd923ca0c240fd85790e4a40ba259c8dd075e1234376847b075a216c20a83b50966160c2478fcf0a1e20ac35390f3205e2194437886d10ba205c431846d0a0e0fdc7ae4583891a1b9c46e83af091a1bb423d885b076a0eb4259856d155a2a5c554846d1036160c48f8f630962479481790f30d823c722c1c51d21d612d40b184850afa1edc2c181af0332477c06a8cd702c20d0c8c9448d91ba0ed41d6848d05d6479418481fb0fe3003c817448d91ba216c1da83ad0966123437487f1091e1ab47e790f320f640bc64d887090cb219c432902e8fe323741d7885b091a1ba425987f121a231da42dc491101e05c42a384571465123625988dd076a0eb41d7885b091e3f3c83d848d10d6299a246d293091a1ac40ee902e90d7297c4358ac5159a2a9c560854d216521ae2fb8a6a90c32b1c2a68aa290b723741d683af082a12cc1da856d14ce438455490d1151e058c875907b0a523efc7b0886110d60fdc42d50eb9fa6477c0cb50e1896623741d78a67151e43660b19077992e2a560f38362951f43445548a5f08ce41dc5478a9507ee2b0a868c50509da2a6283bca65154341242a58aa0a0870fdc2338ac29ebf0bac10283088fe31fc45584c7799362b145538ac914f631dc54c4c9b8bfe29ba561c57f193614da552c5e70bc2089c32c491f8a0e13b448f4a9795522a5c55286a520852a9653c8aa515860fdc7af4aa9a0ee2aa42a58a9a952f2a5c53c8aa515862b2c55f854b216541de2a7854d151d2abe2b788d8955b2a745488a77155a2acc55783f720ed3ed605b8270909f058c7d547f18bfe2aba2bec7a714da297c7c08a648967213c259857d0922203c0b885671466151a2bec84f0dce12cc1da83ad109e1fc42be848f0d5a43cc007907b205d15f67a387f109660ebc42786e90afa3ed2866c35f06c201ec7df4fb58a5211ec17e87e11f6a0d345d18b4b08d63c6a47fc07900f60d823f8c84f09660ebc1da83ad1f9e1f847a38f4923ca1ba43f888ff05e20dec81781e706b9424e2478ce8a0f702ac0e491e6a05f3efc018900982da325a2becedf02da15f2746c50b09e625822bec127201115e68f281990326477c0b680ad006115de2bb8f390afa3a322bbc5790aee3a22745ce8b1e6e)) (q (ReplayFast.packedGroup 6 0x160c29a8a8f178212141409020836b1a6424590490f521eb43d08809207a1b2c1b986290f8e2b7c7dd893e836339ac4468b6116ee24dc447869909e2168431486cb100620243e087cb0f762a3c30485810afe0a0412981b1036a11948d9871d0f020e2a250c42702c61b9c40d86ed16fa25145b78ba509e211b45504427884e33b47ec8f7a884f33b43768fd30dce206c6769113084e1bb4250837306be0b84735836d13f2282c50b8a0d142a1a6c6db44a18dce206c6769113084e1bb425047878a9a1e1a250d0d91b7a39ac2d086290da2200c40287cb151e09441b182e106da27e45058a0d0d36122c3de4427884e0bc435483430942147436244279fb22aa4376842706e60d7c1708a4b14ca29b45238a6f14c636de2d08a35091636da213cfd915521bb42138a6c94971a6434d8a4a884f16845328a4714de298c34d8fdb0c52122c40187cb0fca109c547511399da325e7ec8c96a223147425a4fd385e21aa41a187c706c63eac1bc85571fa60b7c1998193028a091285cc2eb19c9257e2a6854f12bd39ae2a690b8992f1b9c7744c6d98da2a3a5d0c62d14252a3e2d0860a90371b9c0b8881b151e46dc24b85631742151a547c17121f21a2464b80191f81206e0b88e6b0d4e47a48db84970a92151c40d840321ea2a3c7df50f5a3ae325a735c1710dce061c87a86890922127464b8019077a39ac48fc91f0ae139ae0b886e721ea1a2464b8e6b06be0d8c010854507fe469a87cc171224a21b64368546a1eb05c42a3912521c30ffc2b850d986da285a868c0dd03312f065e08b50a0ef13f47c4504388b2397c20b4ff7a1da3fc649086089f133b248dd4f7b830e3392721c1711c853bae1fb842099cb39bc5344cab9dd62992616c17119d92f065698933169e122c5e044a1992e0d8c01584a09783152c6729048967f1e943df44a1805e12840f24a5385c61a74438c4870cf920560b88866836f02c42b84187836e05c459f81870dda21c459f8187036e1b9c0b8881514a629d4344854708ae2e86208801b1f812cfe0db8ac382e20bac4334aa39ef61aea543c69321e9219e7d58308836f06dc7af86e7030d218607b81288da703940e445c9893233a22bcc3f51fed12ce22b8412859308142e4427189321a2a0dbc4b304e206dc00782eb20ee05b4821885b059217142e383ab1f1112362a6868f09f643c43d488050b063fb40b183730ea909c6246857916a615e45b88b83091a12cc0db82eb0af2410c42d827102c605b45a083f7073e3d6c65587ab09fe1b543e786d3185920ae0b18f5a8af3123425981b705d6410c42d827102c605b42bc8b5f16a22d641758b3b0a9a0fdc2338f5115861b5428286d317b515e62bc8b7d0af22cfc25981b7091a15e4175904304e205b442d839f08ce3fc44158b7b0bee2dd22bcc48d096606dc175827102c615e2415cb610da716a43588c7f0d16126486c457990c22e845a644b3905612cc55186ed10d615e41d5886714ce12cc55186ed10d615e41d588671056123453084b315461bb443585790756219c1cd882b14ca1bb4415848909f212a43c987a514e615342c1881b02c61b4a433c86705d60d8c0b68a871f4a32bc19e802110c52a1e0fd91111f1112ce2598b41091a12cc59d84b3167e12cc4158a5f09661234175827102c62d34430c4f90a9a160c3d487a70f2e1edc5438216896720ac246841910c20bac138816309662f045a98fd916e20e7c8598cab07ee2e0a859c4e70a0225825e0c419091a20ac43084b305d609c40b18fd921a2438423390f321f22a841fb8bc089670bac821848d04e205b442d84b3216643640109111a492218a87cd0f315862a845de8bc4a1e713b42838950a1c3123420c882b10c20bac13881631742434286cc3b91f121722859c4992165218e175885b0062218c05b90d7870e44025d0c39f1fde13e42a68cab07ee2e82868c48d16a21064246882b10c20bac821827102da3f6423384f90dda44ec23d90b30ada148c0938b611c7a3d8c2638f52a1671a9c259868aa087083c1844ff189f23ec68948fb090c3299c5328a6109f22182415c2fd10553fbe1cf846709f23b3e7eb82169d931ea43cb82169057061c373882a9d0f3f04500c04b032d2116245854b1f7520ae0c3848d105605c440a86ed0a92206c3698a0090573d1c0c3836d1b2e36f4506882b140e0fdc33d86ed142d20ae4228849154620aa643c46b0cd1266600c802f13312ade1a086c48af32a8c2bc4a7786861b12415c2c9105529d61b1916b06bd294e0b8848d05e209c2527c155032529063138c2e90e321c42a4881b0da73b241d9886b0da528de158835c905717142e383ab105528d6314869b0d9528ce22b841084e30d8c1af82bb04e128961cf8fb0830f12340db8187144920560b888150a8928960b88a01956e280250fc549236d2806910913b0a8d27f611185e68afb0cfc7f7442784a23b3a0dbc187036e1234519857d13fa109c53d8a8b154e2b142448ff0884f06dc0c3848d0afa27f45198a0114ca297c244839f084e085c1fb879b23e2294a430c489073e119c213821707ee1e544309126940306dc2468a6093fb28cc53b8a4f15622a0453a8a9c836f15f40c3817f1d0e27f41b681b7146a290451289fb89120fdc27c8427873e119c51b41b786da13ec5008a1f13f61a541cf84670d76) (q (ReplayFast.packedGroup 6 0x2f1c5c34b2d965a2c8c2a68f88a173026421a50a382420cb283bccfd09d6363a7bdc689065d2ab65568b5d09f22e1a556c4ff15592f1e5dc8f7a92d32efc2aa8bc692bf257c4b4855512c1410627c90f292db25b44b3c54b12cd39ae7358f48a07f1adc3454ad3960a0dd45694bb996f615345c3480588ce2ee23b4c76910094086354902086372b5418d8ad6891b1a3c246503781620722817c4b502aa0662810c2f5065d40260dd80bc9fdf0dd477d4fd996122c0c7f78b049fa739ac5854fbb8b5624127bdcb4b16f63fbc5ae4f4996e22e045b1855507923c426dec4671b793d1e5338a6514be29842a68fee9e330174737c385065938d604681989b6f127c2a14cd5948e0dd452a48198b56099c30e8cd502e220641b082c30dc642ba66acdb719a929e62338a789b7b0e7c27c8f4c9b6f099c04c8d9984020a5a36fc6df0d15335613385ab0c42187422c8d99081d2eae66a85011755254627f850b12a133565e184f512b52eae273896495cf049426e4ac38d1e1a5457f4a418bde17e455f4a3b82e2151a4fac9f51f012486057838691c3088419948cf8b421822431c24d210e091a42dc5f1189d212e120815a90370ad41c348158de2061a23bc5fd08ed1b862c9819288ef11dc0c386f10dc1184630882168dcb17ec52146e18bf62e8a246c6990d362b9a23bc6ef030d0c6e34c855509160c6c36544718912122c5e1442788ee11c405e41b192423e020c3c84b0dca212c0c38b8d1096061c85c884b030e33942138309091a123c25b804d10b644dc2718307103606c45d5884b030e218c01187fd16ee1a3435d87ef0fda1f2c7bc8b9321ca2e2a246c84b030e3394246842783622eac42581870dc2109c67246e1830e212c40a8ce4891b1b845d5884b030e0c247d5816319a9109e5aa8b93091a2dca0d8c1b1030e212c85c41b1830e212c737884b030e29a440d885b1476109c5d5884b0362061c18383091f56058c52088e11462233c56148e1860e0c244708ac299ab2dcc5188b6494833f3c0078a409477212c0c38e6f084e124451d884b030e29a25d5c84b175522ae2598afc909717f40d88f4910960bac4554a878d621a2c1fcc5b307f11b8640786e10aca2a1a4fec5b513f92a1e24881710dc243d435a8a86909717f44254c97891220de2aa883697e33dc45efc3a9096d212e42581b1170d2f0681f84cc96ef1ac42b048378fde1fb43d38f79106e14d2425c5fd10951ffe34787fe95bf40f45ef8804950f05c453a484b8362212c7a488ab836229c2370c17106be124440790f90dc243d2425c8ab1095218e0fa82030672218a455c5fd115528c62778a86915722ac36381b106123eac0b181eb060e206c518854d03ea080c19c8863092612dc1cd83a916962e7c8d983f70f7e1e9429b4ac3868a2902455c307068a0c240d8881b10b622ac5d38a41840607d45168f71096e12d43fe86ad0a5128c60d883091f5605c45bd4a2d83ea080c018484b8bfa212a4ffc387111b0b0c15f85e49097061c0d8884b1721219e171869b0f79212e0d8884b159915f635a857c909706c45c38adf084e212c0d88867111a2e9a44bc499233122360d88b7b244e1534446816307462902446c2eb1f560ce47d24867a44e30b2425c1b1084e2b7c5718b9f15860bac425875502c62e9c5bd85830f521e2c18481eb11ad212e56182eb06e6453c7d58163174e2dec2a6858320823f6a213cb77084e1b960c38b7e884f2f045bb818716aa225c2138187111a0bac27d89ff1eea1fbc3d38ac31462219c51686ad060e0c247d5816323761524372854910962fc244bcbc1030e2ddc5aa889706da29a244bc187111a0bac27d8adb0d2a2b0c5b990f10f52453c7d58163209246ec5b285490d5a225c372d10121fe1b9244bc2eb09f62b6c34a90f10f52453c7d58163237615248248b65112e0c1c5f8c34505d6206c42d903703ea080c817849909c122361bd86af11192f065bb8bab830e06c45c8486785d641240b1886696ef17f40d885fb16c31ba45d14b3f84060c22332c0d30cca0a8c7fe4adf83622d72446c3391119183e3f7860e8a07140c274896094832dec83b8942947705c43aa82eb21ea1b8489249f5967e46ca308c611236510868818420927f1a84438488d85e238d4406484f9e322a720dac6990916155418d86ce836306c40da8786903700ac80447c78aaa2eaa3e0c09503311e1e7a38a668da333545208c348b030b8c35087bc89e30db451d4465951e401436841b1830e06c40da8ce4884f39bc4fa41b18dda17ec25086ed03623f747ec86e7103617ec5d28b790a9a25045ad84fd05d60e8c1a38f89109e0c121c5c34b0d8906d6175917683631bb40c381b1171e06c40c3881b0dce109c0b18b93036a3f6442a8a1109e22dca0dacb9310aa2d940da8b728363109c0b186ed103606c47ec838b08ca128686c8a6e88cb39ac2328a0b141a128450a44659cd61194278c36d14c629b4250c699209218a4647446586da29921c5cc970363109c0b186ed103612840d887871416285c0da8a0c836312842138163103606c2129c54d0a9e2fc20d8c6ed071639ac1b681b104a606d4531438b9cd62dac5bc8941091641243d487ad0f4220247dd903d21462b82129c2eb1cd606c40da8b6904a60cf619e830684a718a47358ad5146a200c3e087a70f96) (ReplayFast.packedGroup 6 0x4e0098f470ff244ec4cf84490b8a16b451f484b909605725bbc34d10c528fe378800f1e9246bc8d492271f4615c2009c6f1002502e62ef868a8047122425640139e8e1fe405c8e8f0026008c05890f30ce63dcc4ccc7f30331008e05c8e8f00263d1c3fc913b23be266410381f7244622e419f80230daa28fa011c33f0772008c0148e41224e19cc7cf845b2146089432e4a3f9e8e1fe42908edd242e40347908e6b147d266674785c70d0e19fc8618047049e09240cc833f044a41623fcc5ab24422662009c0b91e8e0b748eb91df04e60b5416e913b002608fc118823d0ff2493436a86b509ba048445cc1c903311fe62958521070a428a009c2d505ba05fc2e386870cfe430c00a8013008e1fe4097833f1172148483b48b982420e148a047f9817a135681b819881733eb489d8f4724760e0c05c82070b8607dc00783b924420bec0148999155a13545bb85211dba40347748bf30c4a17941198f2289ab48ec7a380b90b8648844cc913b07063eb40fb82fb0d161adc8c6865f1e92403426884d50ff23b9c78b8f0f1db23be4713807500b2111415381a9117202fc8798ffd0ce6036c90b48b99dce477c89392171b1e3c6c0638ffc8ff31524120924921e619cc22f8ee9159a3f8410a87f50ff222e2924c6b709a2449c33740b9a526171c343867f0b5e430c0258047049e09240cc834d045e06ec05d82c1017148ee7d6913b1e8e0b7416a923b040e170c0fb823f047a003c55683b924420bec01487fd24922ddc290924d9e1e0f7c67e5249801e1adc7a4923da1be02f27a4cf491dd148ee16e91df05aa4a4c2e386870cfe16bc861822f008e092c1a686710332055433752338d66179a83bc6d51b1e41dc76c82831d552fce7d683b9005e0bec861868d07362b345f98fe09e8f1bc40c385ab0b8a171c10381f71e8e0eb48f29231801e46967df91a49e8f1bc40c385ab244244ec2e28a3b1e8d48be06e866ea45301a4074513581c209327a3c39b1dd22ab45668fe10fde1e547a3836d14112bae1da913485970b2c57551a59ee2469401851238b5e07e42e3511f8d0e19fc88f4e5b8ce219b472d5059a06e1fcc8914d6b88e6416260ac2f50ed52ef66b58bbd1829489e8f491af0061488e8df8277015e02ec15e80b988fa19ca056c0ad017211f28f5c03102da433286dc49907313f6608f80fc89d713ac6794f499e8e0d9c5858b090a9a3f62138c6b504e13b2625384de999b3b246664ed19da232cc86d8c80941b0ebc21c4a099412085c5064e0f875a124c25b4cbf8c6a18722c2cf491cd6161264ed1c31c1e32fc0ec8c9c940f1fd43dd8a07141e47ac233857f0a9215344078a0c99871ac4661521f8b5618d430e9219904617924ccd1c31331481e8bf81c89fdf01e403d8362916b22d45384ed397722b8c7f78b149d433b4c9038ea0a42f3b64773827f1b1d476e7798f070d923c22808d0f30ce52c8e03e8b22a01b44ec2a0901123b52abe2d791ed155d18363068415082e11cc80651dda2524772901ca61042e2992838d0710a8a47c62298570a3df45fc85a8384a3d7280c1b389f09b6f05bc6db4273856209ca8eec4972451476e3068410a3b30ac415b861ca3af16ac3369221225d474602685c4a39b03cc0924dc992620d9c4934db18f4a4482591c38f006126664cc912e95632fa45588c36933316ac4cc914495d72c8c1ba8aea993b02ec1374c8b993a372464581371b6145ae07681149c1f16ac30e86210c6e32fe306840e993b2b1464e813d1c1d2b160988133197d2ac662b8bbb13f630924f9c2bb04ed22e645c836706d227ca553caa7156245ac56251cb824e0cca165cd6b05962e7a8e4ca3309ad471e161865ca38b17dc5874aaf8cfe1a146588aaea38716ac897862103b245128ddc4030861463e8c78a1895af2b5c2a68ad891eb23d465950238176408a05bcfa3006211f405b9122a3730f4468d4aaf9f462abc0184f239df23c843648f22a35f127c0b791a9235b28cc2a351a98a82150c208816f1f45469635e816d01fa064c0a48cec83c71a3c0f18fe086371aec3f68f79233e3e2418d519f86d22c5a8ced139060d465e35991290d151e160c7815a8c0f3c8c76c8f0f1e2e0e342e986070f09463e1b48b14a31b09d48a2912e9d1b14147465187866603dc345517f815e0e124e6c3d7139945de35a8cc2a2d71534165514782de3f02522c5c70d0e0c1251fca3f14894516310863904dd450e2e38687061144f663b845b02de15ba89cc2ed05de00c289ac3ad21fd44a617991289e33017c05b8f189ee7012c7b94ba197422852898c11f02b143ce05780b10cb939be879865d1f46047473750f3816e0b0c87980309c831ad4720512985ea00c2893c45308f9448e32e8672a0973c4478e83d919fd2a8e3478aa29dbb15c422d84530ce5396672c8edd1d823bf48258e2a98ef116c8394bf38fde1fb43ca8f790d9a3d1c5698367042e2c2210ac68f0429079e0f391230ce52f3658a837515c52ef62a78bf292d32ef44b44bc58a962f12472cc7711ca141c5e65123a16a09da889c031017a444c22e511f870a0cba889c56d02de151a87fd21b06120bb4018470f8e1e29b245cc8b9165143d678f86c91ded2fae2548217090e2faa879c11d065943c615e90e583ce09da7e9c6b509360bd43454f898d9a1b2c1ba8fd2978f)))) (q (q (ReplayFast.packedGroup 6 0x2dc009801d03ce1c1c1d580ad0b52170c0d242a782464a420d2c2a7034a14ac676867f0d0e009407982d5044a0b741c2833085ab0cdc8bf838500d60b5412442dd847608946b5866e854f0d3415380af05aa3e0a162c12309b90a9e1a6822f1c820b7412340ad816e02b4009870703ce0eac0d2816f19d907460918332815b02b405b8cec81f70cc41198336815b2ab400e8707015a09d400981e7016e0eac0d280fb01f203cc01284190cbe11242958ee90ada1c1c13a82c50b9e265c1a683831db23be47138f211e4601cc15381a90d1618fc2ef863d1e1e3af405e844b03a202fc3f542c58ada1c1c13a85c7207e181c162917f070a0afc16a886306421a2a162c5850589181e31290f3210e0724645895f042a3722162c673058a35aa2c2c23d11b9112607d80f30a56137435a834d07063b2476c8ef9054e137c89e8606815b004c0f3801d016e171c29591c3085202b20d2d07b006102de0098c83001e004c0f38707034a171434286870b5a02dc35e80311f46047e03c807d20e6481205bc1a50b8a16b43438685003a1c1c05b801303ce318403b808f0062161422480fd023a047c2908ee90ada0e0c2e285ad18c201dc2e687e30e0e09d48c787251fc21fb47bc860d086211cc05e82d5058a189410a8f8915ad0b167918233058918362e2867f0d0e17343069043047a3c8a224c5c50b5a31842e681e701e6063c2248521109511262d6867f0d0a1adc21884730ade2aba0d2c01303ce1c1c1d581a50d0a1a1c22486bd164600c403c85468d7b36dc0b780fd0a8e047c8704449803a47b40d285c300260eac657858508911ade7d084e08b0b19fc34284e30daa047c26e44d1823a0cca224c39b159a3ba47f087ef0f2a28241b69202834b004c00e81a500ee01f421a807900fa41c403b802515e509a616a863f0ce5069600981e70e0e0eac01881a5093e05bc54b41a58026079c38383ab0062171c00e80b704ea112429086d50ada13440d2833f023a265c0af8235047e39bc13441a58ada03ac0bf83830b0a065c0c9842f0d6e051c0a28cfd1df23b647908f171caa3c6c02980cd088e069235bc383025e1adc0af8ef91db2389c6f6823510623af235bc2410cdd161607986b702be057411a823f031e161235bc23d046609043c2858489a345843068197047e08f4079815e8893004c0f38707075600c42e380b7003a112426884d9a25245da268c031023e126c1cd827507061af4268842f08e611e4338866b032e161405e856f02c6089c26c84e31dd21adc5ae8aa716591ade35b8ba106d24712268c2750d7a10d4268808f023e126c13a812f02fe063c07e868309ba420c38790bd049a0b04804845b19611c3e1c186730462178c72c8ee917420db438744d18706047c24d91312486057411f868b09c6134433986b10c4a3ba435b8ed28d7b0e0c11e82330482161421786730c4a1af408f849b031e055407e868309b91af608f849b2486056c34584e30d623ba445a86b7842a1e1c2fb854d16e9161621a819908e619ac16290088893004c1d580b7003a183421484171f420b5411f823d08b20e148258ee9139a43d205bc0130b5602dc1d785c483cf0ecc22440b7802600742d585c50b8e470c8b08429080202dc007807d017a402416e9228816f0b5431c8672803b061c00985ab0b8a0ecc1d5801d0e0e003c1d583b323d63efc018816d06c6065c047842d234e18dc897401f801e007a00ec07900f602cc857801c803f3efc018816d09363f62009c7070026080416c8993252617342e3829900f61a1c33f85ad0b56012c04686f1218602dc00f91a521e2079a18dc0d5013d0b2e7cd819884e717342e385ad077102b6337806b1ff24342009c6f1002628fc38380ad23ca06ee00786bc815b004c0dd87e3075a3d1c90f85a9147e09cc38384b1015a47cc8d791a9006231fc76e40ad9e8e06ec05686250fc6004c25884e3147e16a47e081630ed603e4345899b0d1a1ac4566831b1dd2281c35d40ad83761f8c00984b109c609cc7a38707243e09d41d685a9147e19cc22f80ad22c647947e08199006247bc0d780e50fe640c48d780f9224e11447e7902f1e92266c346858505962e9a2c2c6bb0fea1eec2c3878683771bc4383801323ca003c51f8f71096e004c8f2800f147e1af41398013075a3d1c8f286b7147e1fe427184b1033206bc8418c9d1f9e40bc0dd824d049e02dc02f85c3235e3d2434685850c4a2b342b68ee91cd608522c2c67308be16145664aa786ce2a9a2c2c56d0d761fd43dd85851dd132763fc819920b202bc7e54a3f876a112235bc5ab0b8a171c1d683b503ee32740079147006109ce72d827285972ef41658efa84e73d1c16a86b7147e1bc41394a3f8b9a1714118823d223d09ce35b8f47147e09cc0094bf3846e0cda46ec32d0462171c405c6870cfe0cc2139c3b5075a09cc16a82dd23ca3f2c19f8f192252202c2d781f7044207a2405c3b51f963f3c8f283ad00623dc48d7880b0ce219b488946b78de2004c46e8bf3040e0b7435b8fcb813e22e235bc01317e6081c0fb800f075a170c7e786b71e93479487580311ee23f2a5f9c2d505ba004c2e685c7076a477c34285af045e2fcc720c34d00d6092a5f9c4b5205e0664841824a947f0b5416e80131e8e16ac2e38c9d2386102c00791f301791fe604f91632021) (ReplayFast.packedGroup 6 0x2f345d34af79eea2bda6a8cad906ea2c2a0a1c13b0282050c6d44d4d9a9a0a0c13d8d509a9b353413f8e1292bb22944ae4aa7a2524502522c48b1fe1273e1b683671405269e09b81188c8303b43204929a3860a5a48bc635154d23f648889cf02062682452c9171252269a450c68b06aa188244dc4891fbe14ca441c56f023e02f20bac0f902e922061f18f5290a348841db483b803200bc1de43659a4e0f7c7aa41c183821ba441d41c190a207041b28833840a0d14522436590a220ec1b286b9002620cc7b4487f891e404a428c3650bfa226a41dc8511075056e0b090d502b521be114824c90a321fc6338851238a319c437885090ff17fc1b2486f998a0db4437486986762136174910a90770d942fe85ff11f920ce16c916c838320cc0e0883b06ca33142ff888283830704419c83b23ae21ba0e0c1c100ee01e40c8884d241e20ca426c83b10d233144408d5b06d22132434c83b23ae21a241dc1c123ce475c42c81c11075212619c8fe6907720ec6b38cc510fe2124868920f23522292424ccc510fe01ec6ad88a1109232fc12b88a491430d9444d85ef1141356e03b807b1ab5475e1b781c100ee01e40c8883a90df0d942ff886ea387005401391c2838302ac8f281c0a38b0da4441484d86ca21442fc884ca3870b641084ff187ee3fc4299411f816a047a8e0c07d00ee10d4056845f07364942663c0b300f601e48a38cc6a37308f46d94dcf850609fc6e751a984ae21228d2c2370521463634186870bc142a6854861e86cb0d94457500f9cf204dc70f4d99826637921b2c6e723da02cc03d807906ca331e1c3836086cb01ec03c8cc706c911861ef8460956f1aa455b4d6581661b9c7f78384998f02cc3739147070931a6222900e98cf01dc03d8d988ee31dc46b24c6398ce331c631827b18d1331e13f8283198d45de3768658a2db01dc03d91fa8f671a0c3d9515781560054035514785e23fba89ec07d00f6188288fc6b30452444e2f38687065d220644085fb1105337e2c48f9490d321a42fd886e998b01ec03c915698cf319c662828519bd40fe35585b1207d43de017802d05f543d67fc82988b03122c1fb85810f9a182268bc091052e0a6413180e71a2e00c2878c2b501794386866826310b943360188173219943762d5802d04ce0be4884909f06c611640b9840ea1a301ec03e909e91870ed446150bf84ce075485ec29701b20272857c1fd0525413622c9090810b4134042500b81ba421a08bc06301da402c08b4a4194822ad42f98ab88ad714f42b5509581da045a10ec1cd043941de21580db08a211fa54aca95150141ce21790e8a0e31c4c0415065835245aa560c0e3053107b649381ed12f5274e4e9810313492a6654c810312c925fe4bf8103158125b606c819892bf257c4b689748153034c0545059811a0a6229dc3950a76105a821c26306c540fe32285e0a05f006484a502384164a4a26cc4d900610b5622d82d4a033101c410500d8d5619142f1475985421d62010c02f004e008400c885c9fff15342374bc1890e1a6481e854f09ca2f027a0c0ed033a3d0218dc04306353ff602491629f873ebc2438fc29f73122c8fb4f898c52182a722c45b1f1132fe2d88cbe9ab33ee47228d589fb30ce485f4fcb8c6a438a7dcc1891ab13dee77a85d71d65087e155821e9c931a047bd4d698d6227f45d080309abb2e6c587837515b9061615e8276830335740c281811ad135766ae81891c9135966b28d409b77196484d865a9acb37140c18dba9ab335940c08d589c8b06147224f89858619627c1c029077503c607881149e9307941374f4786b2433a791c52d02ed3c661c983ba9e2f19642f14ee983ca3ee276ec0f7025928762288a1c9da7005c7694ed980e601c46ab40a9854602a2769c02d07753b26017802d05f61ff2745c073053a09ec7ff4e6f8bf627b22bbc5771d1539ae07981269cb703740e44e598a9e24d40d989b49c832e244a281b31389372620385469ad701341084cb1868e08145224c9d8d0e171a56fc4ef15bd31fe1029292974316cc2f34b778d0a150c2a3839714652cb6344868309b50cf6174833c955f2c941ba8aec954f16c42f14a97881a150251fc04d164528262b290dc80bb017486680f30061281e135825f030d266e03c80e520310ae603d82b90179247e0708589224d23762d5861c90973af41898ef8906316c488447018d321c0481e47f98d061a040b890f722491fae19f832c8997121c26547859d6e1d762638ebe8e4b1a1c33f83328e1f45b42e546bda212099c47c46b78cda0a62329c1cd0dfa194a040c03b0101181e09886068c87026421b443d818610f2320c0550eb9183602a92988c0f06748b545dfa2720d222c2c0e52075112612f83608643146c25a42dd8c82190a16ac2b72381079e6f68cfd0266389a0d2c54d1fb502de05780b10cb1004e009801d840a450a009c013003a02641008a4c803b1bc40098c83003902b603b807d086d007600780b70026079c38380ad0b8a1a142d6801d034a0b54018891f1b6d0b5603c807d0a8d069629591e9252200c4091834d155a3c141e88f0e803b004c05687e30b8a16b400e85ab016e079c630808f034a14ac7fc86d5054f20bc8dc8d12834b1c1c2e285ad0b56318403b80310cfe1a142e6852b20462abc1538fa1066a2ddc8328430815b)) (q (ReplayFast.packedGroup 6 0xd6c6af8fbe9a6315349304d2f8d4a4a4c119924a8caf089411486569a5b116c32c47db8d9a1f6c33447f189fe1fc268dc2c1049913de27b8f52989f18247b7835c989b3134627862d18a93136314862b1899315e6298c590c4e315a64bd00f19e531a622a90c898b71f4c2038178988f48f420580bc986f16c42da8276977f188430d8951857a196a279c4f312a1254e82090b312a613d45df4bf197e235346a74c2b8b52404a611c0e30391182615f822e83630fdc0d886088fcb0b9c3f24c158aca304e24b912c98231ccc2f144ef89de4ab2605d0790c4106e60ce81b8936703fc08189b2931741a44c54a2f88ae28ba5f8c07f1a9a38441428e1a950b00ac0178fb5195e0ef247ec8fd150a04040828922950b255c07f8a849797012c8504a8f8c522a3a595c44b098e0f2a594c049032d2c9603a8c68964302ac0e34b1b84ce437440c8d9496331d5c8e3835c95e315348ea853495db188414b84592469216e5de8c368e1b1c3442d8ac98bfa17dc61d485b8e1a311c2de870d10b509d6017826f04ea0af41e34aaf84ce0a5a54ac397082929360ff8a4c951318d441846398c7242920afc5b30bc10116022815e950319dc2554a5783fa3f62517c38f082d0826104914e93a32c241b589b6934727440808103134527464e880ff1511289e4f780ff159124be7128deb026633ea495c54b1815213e5f7854f182120de609825318451fde615854d18a11df61788c1483cf079c3be8dab028232523bec13b026a3202302c6810d120cc229bce6b0a521aa419844f79a260f9468d44e987ee462c29b442187ee10847dc44c3a25e3c6430d411580be045218ac6e90025096e57886810d06096c18a877d1fe63f8426186810d62096c35590f916e1130e245883684b71ac45b1825b098617f459244c38d4a1aac00985ff1655096e18a892b0efa1ac4355868106ea251412d84c3096a138c3ff855515da0d9c54e44c386ea257c7f987fe84b724ac3be8375062a096c7e387fe84b70c547e383150a92163c0b1877d12560dd4173868d0b9e3f843fb8aa30fde1fb4261876d0fca1d9c1b48353062e181412d43158d621aac34085fd09ee43e45bf831516360da4513836720462a0218ac6810d621df449585fd15e213dc35590f916fe1a942748fe10fde1fb43ca8f79062a3f6c10a837500262cac512862916310c563be8549062a24ac1ba86b109ee1a0435590f916150c5627b86810a86058c3be8af109d23f843f687670d061ac449585fd0d5643e45bf8aa30c4a213c2f2821311b20c5452b811122e624ba427c4e9154618947f087ef0eda121c34682e70fca0d4c128860511ba2e0a27bcaf10bfa1df435886b30d0613dc5e58c0f1c6e15547f087ff17e22aba27bcaf10d06213c27484f712a6194c8b98a94909f1df47f087ed1ef22bc4495800f0ca6213c2aa846f1fda18941b983750bca088c585867f0d06061c1af91070c3605b41038b230b89213e51783691642061c8838205109d2c6658c913f16512fc65e58c97181d2bc63588b6295db1a0c8b9494586ea0b9c08884f703c524ae359892b0bfa2bb2495c6b30d561a9400985ff15e11df63558b888eb3099c310474f806216e4136874b880e188239bcbf10061026e218843701b6026a399c6870cfe0cba329c20125250036067800c8c1b24ac4a28375125915ae0c48758885703b41898652843f0c4c3ec8733043d096621591630036382a0f7c2cd0cb6116431041d78802438a08ac1d722d900060008d408023052409340018002004202dc42908fd0036151871e800342bc0068d4501c2070408a8d3100b635042b580011a96115405e82c1057a0b0c69a8d371a7a40b43a4875b0e6e466a000cd41001a351412c8d331fbe3e340f780008ad703840e0805b0bae174c69a8d4b058240ea1f3c5ab0b950866073860c82af115c2b540b98c2e0612008c3df18b500361eb8d408013177405c40019a6a07346a080110e961d3c8038fa70efa00240008d49097a131c10c4001825e00046a2815707aa3502004c44d055a176c0978057022a34c41e58009001a34b46a480011a8a0f9c1ea87231a5e351a696c12f006e34b40a683db1a8d183615b903a85bb05248184001a15e35040008d4b0ba6113402d845301c2070405e829b1a72351c2c48481123e04546988d2f019e0f443748d3f0ae210a425d84d31a8634b41c6860d0795000602d845301c2070405e829b1a72351c2c48481022a34c46978d4105820af416e8d351a6e15c42eb902d0976134c0008d2c87cf033406883e69a730f6c6a0475383ca09da1f3cd31022a316a0f7c23b1a7504566a081151a8e420c7ef4115822a0f9c69f4115a1aa011c833400180b61d1c3a587530e8a3e9c08c8115062600048d18d3b1a7a01e412091a71a6602f469b82b503de34e28cdc2591a6545b63fe919a9a5f06740cd8d2d1a5e442e0a684d31cd50866696814d1a8d002e0058218a1ab054469d50af9a72090c69d4fe78bae086a7efc3d11a7d14ee22b853a82af351c0ab8d3a943b10a450e4259848234ea0f7c1cf04f607bc1b382589a273f7c68983d91e993f7e1e683d31a4923964728e1389fe142c2828952960b0d9c5824db5891e13826d4c2d9215d29564e7836914a935666ac8db49acf2b6c1ba8b0c9ab727e4501837514350cd619a824e979b) (q (ReplayFast.packedGroup 6 0xd9c53451f79756472a8f9d12904e147be55a917186de2792543c499150d3f1e04983ba9e8304c47a0480f9f8e203a380c70122e147b68f28e2ca3d747948f547018a56473426f411182221c028f5ce2d096905f60de819302fa05728f4c6470c9202f28f3ced3001d47762478a86a3af3fe414851d58cea00c28e3c2d105ae02f28e2c0af038d470e2b480bca363456c25a849515e546a68ad84b509721254249876b235146be76483baa35328041dd51a78cea1cda855c24b048e011c85551a39cd633b28c0d1cd19d9346e15b8d1a98f71a144cb47039ff20662277d1810e0613ba007c00f18f5204e00788129523003c5484fd9801e3f62705c00f1c1509c600782709c5b003c7164a8b801e2a2a7dac00f1f69311e0078c469a97003c6a54d33801e34ca542c00f15090fe600783f8950f003c5434639801e18e280dc00f203545b6007916c947f003c51f4219801e086280ac00f20291cde0078736954f003c55350f1801e43c2870c00f21c1465e0079196a19b003c8665117801e445a441c00f1105345e0078d169993003c6644d69801e35a242ec00f10b9161600785848bbf003c2ef519d801e467216ac00f05a9466e00791eaa013003c804518b801e48f2591c00f1645461e00791dca273003c89c4aeb801e2baa213c00f084d43fe00790fea253003c8944a2d801e28b2657c00f195d15860078560a0bf003c82f5141801e469a89fc00f23614176007905c8e83003c3a0510d801e4432831c00f20c53e7e0078f9e817b003c05e4031801e00c27b8c00f1ee143f620d84828b9316dc2e450f99cd60cc286ac2eb068a45d2869d0732211432618f812a9337003c04c9183250a190c4cd8196a1670fd47e550558132190c0cb83f520a942be04c8296a14b08a46a050998dde148a605c0db08fd1d3e1d483b10e9d022e0078dc902e644b420383591816187c7cf8479011610d247cc26711f21d62840c6891475404e80983591b91404e203874b0c3e16c484c4f47a25a40643428f469f8f404c8ad4f47880e1d2c7a38544952f003c7e38a9700611d3e00783bb1b9205cc3a750798d1641ce0079078a0d7081488350698c8a20c2833c08d1ddd4106131809920820e441ca8436a083003c8f58359032d40ee1ac8178a05b003c77782670432187a7efcfdf060d310e6218308a047153c7904ec583fa453a719cec50bae3cd225fc4bf1c65407e04c8298a027163492d484b9096389a807c4b70d120c1a806c3110d0a44b2803c61d030d38c625f8e309fe709b41b14fed84ce44cc1b0868705e21fec8844fe789223dda7efc68909693bc630d8621057a3d2274ec2bb1a99310e34484b693c70bd474e49db93b6275c2aa89e28ccf19843338ef0955323341494a9d8bf62ce23ebc7d718852a4603c80bc88872aa45488a9c8153110c0544f3da5260ef2440c3d1110139ce0698e729ac301bc03a8d609ce703447394ae98d262ba226cc375162509c613884d8897f3cf426384bf1e613cf679984c11e793f663458fc7893e12740184e0b8d0a382a70ac5ab177f38545df4fbf8b4a189c7f84a818f2a2a027dcc75908b244224d2c36b06ce26927b2c3c90ee136666cc8cf29ddf099c14a4c318da230c2613c1731567127c07e481380f6204a548cab30aaa2a425facbf5184d3a8612e910e8c4716dc2068622924b268c48981051249373e6e7800098a73d943318eee8503314c62c85ed189509f6750827d05023a927dac3831f7e29d27c1c035019204f40314f7d80e60a7438f4c5781ce1202626cc4d18ad3d0e13388dc9c5b1a242498495145a0c2225ec4bd097e38b278cc6831db31a1c2f14165886a05942184ecd85ea41aa74fc14703893a76090833f228139e622a84809cef00547c14e75938229bc07f894098f3116420749d59a7a0a6209cc13918f1257616183848c6718cc14848a5914a25744ea80ff15193916130861e9c6f048c07e4e1b8bfa2dca70ac64921c5384630282bf09ed274e4e989aa951707cc0ff803093a727141ba89a8924f1e548fa4915922a274c08080ff151524564ad8915020a249a705c0fd07f1289e51389849bcb38542df8e209b3f367c73a86631d39367e33386611ced36565ab862d16b1359e6f28e790262387a6afcd671725353634186890ea5315634386830d12079446681850bc505ee07c817a95d31a543478ae88d4312343508b00988731542fd8c428843152c2338420984b2ef46124baf88da11a45d74d4b81ca4202157c1ad055d1e8e27387a2934f06744d34d498d323b32562c02b1589351e222927e98d3039c6344d4586963df20afc6b102bd295613c8a549a870d1490646e38dc639126a0c5b120192e860a28e5a85731ac45d0405f80be0ae269fc06f1db134f606d907297570bd48c3466588861992089c13102252b1600b91ae8a07005c80f4135826a2b12279c4f3175513ee27d85029a770bcc6cf4d399046093219ac335049934de06b90e8854b035c1524d199ff23f3c8b040f1834603c2689c29f1fcd002e39887490016434a1bbc04b071e10b41dd405b88a2016a157c2af06ed344629e8fa090830af430b90fc8f5f04e442044f78d021eba1f0c3e11a260f741ea83cf1a210f8627b8d3707d20f8468c4d379e860fbc68644f789ee3d122bcce9f1e1914ce2bf85790a6534d62a792609a67) (ReplayFast.packedGroup 6 0x3ec92b81c1023a081c0fb8f7106fe0eb425b437f840e07dc7b886af2252149208ec10d24ae171c19f80fb1246047440586e9252621a41bf45258d16170c25b43238b86495207dd2570d5e04340e083230b56429437491072176241438382050a4a0bd434580f7206603ea292c5ab24f90c8e086884d06450dfe81992568647495c3758e8f021a4a249219257021a0c8c1bf837b0a4a497487285cd04e6012c14b45258646149418f925706f60dfc4588e8f154e0434872925d215e23cc12191d68a4b495c191837b06fe043487285250c66497414b8c3d812609ca4c7c0b105bd18ce292810d0b9a495c191837b06fe43944c5863305ae3762319c63319091496086925706460dec1bf90e50d724a2455388b1014614947479281215e49e2191caa71162495c357810d0e0e171c2e6868725160c8c4c783371cd633b476f898b248230f4124524185a20b5c9208dd9a1d20a5a4c7c2371d1e4a2408685cd24fe09cc0258299131d0c8e9459289154e1ae445880a30a4a3a3c93f9263064639ac67692871bfa37642eb85ff172d498e08685cd07664a2494585c70b5a1a1c38388b11d1e2a9c92b86af066e08ec11b88f324c6485493c48f38d72028c29281c5191623ca945c10d0b8e4a2455386b91162028c2928e8f101639ac6769281a4fe4a1c6f6525da5123a3c93c48b1a4ae1bac458503386f640ca458ce8f24ae043437488b124870804912c98f24fd22c692b86b9154e148437488b108f604342e68273008e19ba458c10d24ae3a3c37485c724fe0cfc3579243023a1344405822506f64394458513b91ba427c325840e9fa701240cc4aa7a5123f4c0868aa7109a49fa642c24f063a0922553d2570d5e04340e0925d22764a041da83ad225248ac2d785c3222e048c944922525161b6c19b8aa7047608dc149926319094a2e086913b2502495c0e083b5075a44a4915911702461abc6da5225a4ae1bac086925d1fa6263a8e4c565244944ee92b86eb250204347e982fd25124a2c89d820124f144ee35c852b021a4a342e382730b5a012c35c852b021a497492b86af0b8e44ec94891c9141249e414b829905a20b5c87281c91dbe06643bd528da4860b1624d82c4a517043492e8fd3251608044c7528b82420cfc9449281021a49747e982fd24ae1abc0e0928b07660eac9218aa709a20dec46688b1a4f242bc458528b821a497492b8121067e1abc2e382732276202c023804b06fe0dec0ac824f0ea60a5c7c952898dd2495a4c7c5f7131d4a1e17e85f711f94a0608685cd0b8a1a1c2d681c124ea495c357812301f60dec10089ce9f4b0eb47d24fd39fa6043293fc5ff2501495e2ff8e8f24ae49fa941c22924954a062fb8abea4ff17dc5cb498f86da0d9c1b78a05030e263a92ec6b5038216ac88390bb24ba2414383927da4ea28fc8b6839105e23bc2819c5ff0bee40ca93cc5ff0bee13c455f4fd38b5208a415c8fd3038249de94992758e0e081c01852739ee20c827d2c5a9076a3e92936c0b71cf149ae0098f68a4c70704124824f063a466c466525d8b563f4a808cd3d21d203648085257821a495c426c3391099495e35c810d00263a3c92b42c58d6a0b1292bc5f7181d4956258868aa4a728cc12e49638fa60a524abcd3d0ce5248e0e085cd0b8e0ed488b48f38bee24444ab892311e6258a927c1c1249d494667e8ded027a3a02927c031222e49261d585c4a4870704657c5cd075632ba91ec54b185d48ee21c923588f211cc05e4e8f9d1e0432914c0b1038d489e2fb8b8a9427284c1b48b0e981f303c4de410d8bee0432907c2d903a9469e1b589baa1f30d9c58650a386d22c32086c5fd021a2e2a81ec2d904ce4852607c36f14d52fd65fa8c0e9fff12443454fa59ee2465a4edc0ff13b5280e13182929317262c1b8836b14053d861bc80bc9d2b2dfc7ff8b72979739ac3aa4917896a3dc41d884b88fc31a1425a463b85e243e41af441188622f2c21a410d93da043431d8411122e14243788a92882327b437487e1082135a62fe8b548823234c11484110bc9245e2fe893a88232a4c4f6810d0c763f843f68f790d72189410a8fff0a92386c74a852b091e18f411482b90d66245c0e0910f082232a433a8d68955701347b0463b8452048419f857d21463b1c78c863b0c7e0e1252cc5fd14b104364f686e90de204323f0c6f113d90436114810d1d1a234c54987e10bfa2d92549c5fd16fd1f867f087ed1ef2352431285e4821b234c2fe86b90fc248a41b9833f04521acc268810d03822dfc5b28b550a9e40f463d88090f7634ec82291a71685234e2fe8b9289f7124490744ef93760dc4508432f8a0a17f4469410d93da1ba491384fb021a489c2fe84ef1275043608683390bfa2af45558a931fc21e8c3fa410da44e08a4359810d05d23e94197917f208e218a086c5fd0219489e4f686e90bfa489a914c33f223d489e19f8229244d13be5bf84ef16c9043655e8aab021a2a4a913cb7f16ca04345c94cdb8bf229bc2fc8cda93db17f490f473386de27b2086c6b324661a1c399833306e604345e0522396260d9c5375203a40626ea608c6b3056a0adc60844d185ea134290fc5ff171d08ae1159232a42f05bc559464f8ca2193c05e520f9f8a42228fdd1fb1619480e1b78a689f4b3e941018a5705e2070435982290666140c1fc9232a3f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fde567836b135124b6484836b12592c464dc836b16151c863908b0695d747945754a15942a0da45884bd982da28b2460c09111812cd61cc86810bcd2c363588ed884ef0a6413b829695f342bc80f827785a209da574c02d21fd251e1d183a1128d2b9e7168bdf0e652b4e5698b5e95bb2cfc8504abf83ea080c0dd4ab58d72138c25a84f2945f28bc2704aa984060c2a548c2eb2142080c8a74a5b8cea44e21bec37d227d29561a2919c949b0ff455246678cce314a0f4c22303d128c61cd90549437469c5864a05844e27de6968afc841f31242f78c5083f7310c25b820f03f527760cb90371521273e2d990da851f0a3c8c249ad8252125425a41e984c607a24d0c629187d25f64fe8f708277387c09d8cf292c7115432c49239ede0a4a488c093149923665548248909f09742a2484d909e15345fb47a386d22c2a399c30b04064672393c4971b6e2bf22fbc68905de2b9a292c1870a17273c52a89f086ff27141b88a1a865f241434391508013002400e832e860b36a40fe82d91ede0a641248247068a3fe200fc16d2336065c1b1819301fa02342cc92392281002600f80090d7217f42fb837f24fe2ad418a85fd0bee2ad418285f718bd0dfe2fb85ff00122e5c004837f0bfa1ae418a922686ff007c3d1800906fe0c1618284f185b223a410082990dd24042182c3af11d1096e4b18292803f0c1400485fd0bfe17dc12d8c3b157e2f648918201120a13fc2e6859d0b5a0e6c07d8af905c61a545ec81c10e6619f435d848709121fbc6028c1d0f2a49944be83670a4a007c049914a86ff17dc2fe917084b70dfc12d446fa03e30f414c437f8d720c54197c5f70bfa00245c5425b8bee002453580090bee37dc004825b060a17dc07d84ff15ba1a54197911b22461e541b7890505b223a410089930d0e0e6c14c8f6f24ca085c0258247049224444ee8273249e052c613432f8bee0dbc1b389ac860b17dc1828009065e49fc40a89a10bee0dc44fb432f8bee17fc00487a309e10c162fb8009060a0d9c1b68a04860b17dc00489f706d2296a12dc5f70bfa47ba0fdc1fb1ee10026004865304b5002618280090bfe096c7af84a0860b00242ff88d284b727b4004c6f10e4e194c393800903fa00248a7872700120b646d48305053223347fc8248801317f439386e906fe03ec285884d065e2ba435d87ed0fea3de43dd800904b618945c9846f1d2a1524750425b83e607040ff8f7105b203ec35c867308be12dc25a8529231a179446c87fd046608d4016812d02b206bc7f5858704b5236616c867303e607040ff8f710bca12dc1138483a46a0eea004c5fd0e4e1ba407d884d065e2ba435d87ed1ef2142c16c837f0d720704149829904be098c49184830c7a002400d866b11b228c452cc08d017928c6312809d036e3a8474a8d1e91b30ea421891bb0ada0972004c1c111b23dc47ae8009017a01a412448d9812e012c044804308fa11862308de089070b641498263053203ec3748ae90ce6117c06d88d90b66124c518824f14b2407c25b84b5224e0ddc52785e1221e120a518c0db08be296480f84b7096a449c1bb90830bc2443c0c9848384b6058c2418855180628c460d4a599a7a12da46cc1c1231a23649188d3d001d2366049804b096e3f9c53a484d8a161c9c1bf88d9109a3f3c39381ff03e60dfc16c86e901f61ae41a68a59057208d433589cd939a2a9e67d83df1e19296624786b103823d7400488631242438402e90391b69213646c81ff091e0b6407d86b902be19cc7e7834d109a25be1dd84b6909b21340e0923491b30b6407d86b905323f3c491450b8e4e1ba407d85fd1abe0e0c285832f11b225bc2f28233046a287e77a83df19e5236637480fb1abe23644b7c62515462e4a46cc2d9052623342f2450b8bfa1c9c37482d906fe142c35c80fb06fe123c3588d5f1f9e0d3456d884d0d2a1d4c35d82950fda3fe43b3824d0426236418b82e714b121a660d854b18051c9e3939293040a1e8e3d187268a17141428585fd065e3f3c4b7437f86fe194c43448f3830e234e50b8369162521a64348c7f06fd21a643485ff21b2326c434c37f0ca60dfc63f8868916327fc880486986fe1e8e35c86e924d50dfe2fe85ff171e1ba44f6837f0d721e8c37886d48f4735a4469837f0bfa03ec57486bb0fea2d943d188f28e4f17f4434863286ff0dfc2ff85fd0dd22e3a1bfc8b10e4e287c2fe85ff06fe13fc1828bd0943f1c9c4588a1f166a07f42fe85ff154e312259ac5fd0e4e22c407d85ff166a2bd40fe8f750fda1d9c8a780fb15ea1a3c59882e706ea2a8c18b862504263c641844b35943e1c9c45881fd154f0b646d482991ff209248a788cc943f22c46a18726860b07f486a83451b52315418249239ff20d34127472791a61c9c2fe84ff16a91c9e2fe921f116217f45aa8fc9171a0dbc4dd90f90e4e23ce3788b7e8e4f3f843fa87bb11e62d0c3939045143e2dca479cfe101323454244914d16e522c62fe8633243e21a6508881506e226ea426c0af044e218a319d0a314210dfe28584ff12a904761fc85e2821b18f42f240fb8382043492b86af01f604742d590bb1c1e0ed4894868b0e0e3dc208ed2570dd6043407d8633040217341da9123023a2a9c35c81c106fd18ce92b86eb1d1e0434944884d244914962fb8b3486ff14a40dd411d821a) (ReplayFast.packedGroup 6 0xbc016801b139e3e7436286151d1d273e8078bbd139e148a70fc0af0162196a6b8d0370ed6474c2a04bbd859a24c41834615859a41cc30a80b3177924c63448687126122e60b0898b11720c1c41986890d0e387c57a8d709c3f262c45c81610de60c1c3438d4305da1a244198d71076e39dc7e790eb0cda464c5a2824d02b20b04117863d201135c61cc8d1b83821cca617c47b15ea22025a2c31b02a60662498c399227a1cca45cc98b11722d144984c258b6e30ba59ac5b316692d168f58013076e0a9c70f8880930f0adc16f4931931622e48f5847b110219bc1db8b33040a441c05b48b9931641ec399920d12621bcc00d802d005e262c295900f0726309487991df117124c637981610c4a16cc7e5898b00122f341c1852b168a14a4009830b23da179c8c0823509c215246cc8983123624c44bd898704ae11924c7cd1b0cb6263c19a4afd846a27320b0c98b15fa0c1c0b086ed1a8601f4399801b005a11643098fc11d2a35c41664e958d0600b45528d71881a1daa4ccc09f15e5058657e807d0e660e3c22c8999110211f43f9806902c1266603e8733071e403c290898b15fa0c1c3418d43106601f4399838f072a006c22c8383176a2f8c5d9916313312f8e18d8153029a064425384e096df3a8455d4afd95fa0c1a1bac37516dd2bf603e873315fa0e3c22c888108fa03841534afd95fa262c2538cec95fb01f4399838f201e2bf4291437595aa0dd45834afd8d0601f43998395005a2bf2443cbe7110e2f8a4f6c9ed12e50d9693483648f8717f491344ef8f8617ec27748819ae222047a683d71e89342e6858f3307b23ce264ccbe50c522fa25e9d0bd05252ed66af85fd17992c7658e8bb517a5312e0048a3894ab312c5548e9523fe0c2c52a81f50b6e305a625c51b1fbd29362d98a4c8567093c159824a982f1884625861a976b0e7c1d18bb4963b0e841d18ba894532c745144bd1982e2f4464c89e685031f0c2fc84ee841f083c140413b82763be2750c2350f65367e6cf8ba29d3b06cc5c3498587ae0f44794497992f2261258ec3691639342679583eb1a113a365e68c4d1df925e62ff85fd12f1395e68483d91e6117de34185f69c3f03845994b458d4a2d126e2c0bb131d262e906898a9b872ccc7fc8db981be0a6260fc2eb227209d460f4c3f997e18d490c4937926e153449c4c2fa28a186a612cb23228a130a4c5cfcd1315307e3438b392271083e10785f30bf230fa426c84d04a5301e13781ee97eb06ac72b48698ada21a25dec5b718323e8c32d4b39880a188259bc4570c3d268631389a090db21b42a14a05940a057a434c85b1e41215620590de909b2cdc42685ed10aa21a2426c84d183e152c6034b37966e17b45fa4b37909a30ba42dcbbd10b630942a58c0c947b2cdc1b48a3c94872ce45214b33a10e0c2a51cca3906d22cca6cccd991c3d1b963728a38953b2a745994cc390d641ca37dc4890df52ffe7128ef706263aea55dc3b708c122ae455802d082920be2ca847a8c3310b414a861915750a9e153882f25412ece5d9894d929a0f4c1f28f2e97673ca468183d91e4d1dc62d88a8683071ac484d41818ee249ec1e9818100022ecc0c18db8950f330c54380309767370c1e98dc490ff16c443f4b31a3ca2b9a4b2d1e512c92bd68f583b692e32cc4624897915ea25145ff494d9a0a0f3468347c788d211b43e38bb2929325344b88469129135a66b48cd2975f04cc7114985930a17ec4bd494d88ce11b44a644f59d1a13d23e3c253175e11b43e34e9580fa101452a4e8f8d020e62716d2af186937de6fb85d50bae3c4a6fbceb70ba63b026decbb1176e2f946de8c329ad33adc1ec8eba83df07bc30e4bcba1922f2a625c2bd04dd308660c8f9103de16dc7d14c198c3a187c03e9072859f0a341b1406381960b3c80e806293033bec71483131d7d25de4c189810bf225da04dd0a10135300601a80330001296e11985e692e725cc2fd8c01183215546254973981230842aa8c588af315e46b4900319f525961d48a5a89eb13d428384ed12c913d64b984f517f537861d7847a906f131c789425384a620da6ecc54f1e2135863438398986b358478249e993d20dac5994b3986d22ce25fcc467176d24ae4f7836b167120de5fc8c350aaa20da129c253125620da6b4d26f079a33d26b0ccfd07a63c3a68bd117225248aa68ad1530969317e2488c5f071e151a667d19907f2465a653d01f215e0ac43a94b7782e22dda512c795144928c6518821694cb29941b789b6925301ec03b89290529326e6d9905d20b202f2510d19b144200c2278c65309e1280e01782d91516280a507c653158d1e8e3d18a0e94b7296c18345338a9614ca62fc491235a163a629c0130de530465828a6093673e8412e4933994e26cc4994a2182da3ed24fcd285164642e24d1c9f9148d25662368a20924b24944d1895885670acc117491986da2462575d1ed096d1c3e100870e83f708140fd48eb91d62dfa52dc68914b514962928f688d430acc60846938d261a82542c027150907ee57591e503f52b160168ac4988716b49244c3d80e23582613c3551d392f7e2498bde95db2bb430e442b80ae10aa60ec0ab1a2d2c9602c8b24983701dc8784a8580322a12602c8ff2199017647f805c98071a9c667485d91fe21724fcc36d13f1242648483711231)) (q (ReplayFast.packedGroup 6 0xd14344868305de09bc29385f72272281415c45f78b321f02137c5f709e618420b0c37f076e18540c180290b6214543e2816104de2cfc1de47c5868a0d1c54886e58d62149c33745159ee6166c0cc426f85de0bb434391e5182e101c137437f83061854014834706fe07f48a783830dca00245e685148dcb0c24341923708c2166c71a918308fd0dfe0c18aeb0c2a00a41a283470dca0024230847707062f341bf4477801200a41a384768ee3039c8628a3705bd11de23b8b908dcb060c5758029068a0d1c8f286e5070611843eb81f504060c0c3b887c50f462f323ebc3090fae1a0c91b47d7861247943eb8c1f22c628ac0cc47d7809e025460544ef80520bac8a781f5046613bc05d82591db509261118248859725cc165437f92f21f5c2808b5c830700a41a3818306fe27a42fd892a8faf165468444ef91aa22c21bfd14f03fa13ba0c1c61500520d140c191b50f4618540c18cc5229e2afc2ca8029229e08cc2f28cc5157e138c0fe91b505d60d1c1bf835d1082162c88785df93da0d921bfc62506e62a8c1bf418380520d140c185df0f4717fc2fe89708bbf00a41a3834500121e8c1db861522b225e42ff85fd15862f420c1c0090f4618540148347068a453c54881fd04661a043588183156a2f2c337859b0bbd1e8e0048029068e1b945da87a28f8b149c2798d088f470e0c28a46e580520d141a3914f04660a9c0c1c1830a4d18f61c7861a8c47420c0cc461580520d1c379426f84de012c57942578fae2a7437282571bba39b40988e1c8c23395c79b45df991624222d9cdbd163a3d322adc7070565145628a8d0307be3c9a28ac3eb07a2341204fc5b9013d0d268e6908d0b1d04ee09d8597192d0c2e1d083a316750b2e79c83d71e650a3e91490748173338c21b40b793a60dd47b28d5c813f41cc30a807b183100a605b86f11f9a02dc3778029013e0b3400483831d19027e1838029016e262c343913d0e66006c05c8d43061606f452a8199051e027c18d85de8173262c343913d0e66006c1858349081a07f460f8205126202e457a8623059646fc69c434983fa09be1778c1f0ed63f0205cc0b900533f34014830682fb234c2fc8632805302dc0be898b00520c2c0de819323263a840ac40299a360c2c1028689016e1bbc0be898b231a1ecc1608235005234b4690854104dd00a618587b3046a4634160802905de04a41c18647221a3b443068a1e84df262c0048bcd061607ac90682ef0252006c0148383016e1dac0c98fc10b362b9c4a68d9909e625dc4ad897b0c2225aa0becfcd060e1ac405b898b0d1209bc0be8d1b131602dc358868905de057c2fb82b9058227dc28a906b0691145600d8029183e10142ca90b88693006c2fb91b50b2a2aec5b78dc3059509be2ad899d0e4d05f628a817c816f3f3405b425981760e1a05cce1f1666263a05bc98b04b202e405b898b04de0d248ba8da918aa0c121a4c98b01721bb400980b704de00241a48a390be228f2137c26f22ea4634182426f803600b401783c7184a3064206826f015e2662164d03723a502e605b80b9078e262c017863f0b6618f41c182c91df91e664438cd117ad18f64c580b701720f1c0048bcd196200bc31f85b30c7918fe0fe8af88c7b357c6ae85ed11e516ce05b834886d3290c2fd8a388693463418342c991a628543138a1283f717542e98ec281730e0c4c580b9001202dc1b483930b660b240fd8cb110662f3462683488593262c05b82c906d20e4c2d98391003600b41db8af50616483474386f31fba44446b881990636477c14785df815e0cd22d9cce10de50da61648369060d0e5e340867f07310da63448d60869314ac4728f3e859302dc1cb82c919c2262c1c7801b005e0d240fe8d431b860aca1a4c47b08c22204165c31b05950b264c5838f072e02e405b8009179a0e0c23d82c9189a3cd479d83cd1e5902e605b85b70c3616cc1c7900f0172138c36286830d4e0d244a940b988f60e3c807840d07ea118405c81fd1a86370a05cc47b01720e0c1b489851e4e0f8c79743699abe2b4c6ad83a306d2467c3d18ccd161116ce1c780b9072a262c807847b157622042958521060e350c3418be28593403c2f082c90d6214846174259a3ca1cca05cc20507cd02de4c580b701720964376866b086a42e42188077012a023c39985df188616cc62585f1142516ce03b863d0c7e02f212cc0b9016e262c3798cb104b20b343528b310b662aa41de898b016e02e43798259059a1a942d98aa913fa3e745988cb1070600b41c88393154a49b405d845b13f2150445c830b1a8a07ac3cc8efb04a617ec31947999abe2b4c1ba8c750f321f1446b8a14917327dc29145b3859a02b4218873308aa16cc5524259996209645548965077a177e017802d0726305c0fe89f918d2407a12cc0ad0c861ccc2db816184ea2ce205cc0b702c21bb44c5807d0e6600bc05c80b702c236a42028009071e403c201802d07062f342ef883315e628a462582590746261479345df816e01f4399840500120e3c8078bcd070614ac4728f2b07a23cc20b0c07d0e66101416686f30d4a293205bc8b90dda22e46588161131602dc55483070d121a1c88883b7073247942ef40b7917232c40b0898b139e2aa41db8af507763b4c8f68fdd072648341838fc10d0635c40cc91df1de202da4e7d07b0e66) (q (ReplayFast.packedGroup 6 0x5d624881751ffd159600b8af28aa72a1c34484e08aa30074285452f9eba06ec7b8801f006105d60ba886c8a57119c4e4452784ce2bb2042c085216d14261ba83c91ab913be77a8ef707b233ca234d0bf00962aba1a9c01d11dd0d1e58c905d0ce50d160468cac86731ff40fa42ed90d63dc210dc96b07ee253a102c6850d5a1382101c401017907f65a58b9f07ee2dea0fac1dd218d074e5948fc08307193432580bc82fb1ab42b28726821f11ec78d40a98d0e382a051c4071b92151434286d7062100a685d8008803b212400e86e7040a0074355802905d633147e6914f03ea07f405482331f56028c0b68a2d22da397c59a40a3830600a6014820502fa0ba40518339112e043c457873282fb074c051801d02fa1bac2b28701014600740be8565092e0814358915b069213820bec205003a05f4374810f068a086c0fe865306120bb410183470c7e11a21a3c01d207e08121a2c17d003a081405186b1043607f490d820323ca4604579808d01260d143288508868b07f4102815f21fd028e0518029868e1b9c01441d3821e350c8c740a38146043c906918e8147080c05181d309dd028e1018339068a081408781d30a560b841a980a316ba2d2c10d86530a4e2e445cf83a50b422b8c49f8b6c8a57446410d4527840a0ce481f801c8a2b012c13b4509a38636d20c1cec5030513be10d81fd1a860ae223bce5f086d08161028fcd040a11dc014c849005111de102920d0dce086a234c3b708f6239429585b2884b08d419643a797860f245ed437f84420894603437188da11a44e3436b8d0a16dc4b742e7a2760e3c84f4205867200743748347040a07f48a1870c840b0ce400e834705ce08141b2c6e90e190d4e1a283470a5247aa183cdaf10e90c161d289f4860740bc3fe85ba8407043c10142e7a29e0b9a0c1c10f03050b9e1a3821ba31e043e0878a570012007481f821a8573230404c901f05a227740cc42818812192c30d421b821e295c00e86e90d72086c386426fa20e0022087c10f043741ac00441619b9e3732088c6390c39043e0b08111021e05861748161060d078e35691c883a70ce40bec6eb0039058619c801d0dd20ce4087c00902fa0074375801d0dd2043a088c6e90039043e7e6801d229e02a456482810bf20bac8b9914f185a331400e8b7316fe2b6c49d8f870fda1e7c4228b650b920d92054c2331a8100760148347003a02a410291070012463c054816118fe0c12054c1610de202a400e816100520d1c004918f1b52233412881fd173e0d144a18bcd17222b8c5d38b15170e1a6c1738c6d022218943168b6d17322c3418440a9805200741a38bb500520d1c0548b870152058418182d903fa36a4128826123fa00a400e8345053201fc5bf8b8916162b64449889112722c444a2901f011a2d8c5a08c4716e2043c27191eb1c25043e173868f0ffe2a8c7f081e30fde1fb4087876d0efe1d9c1a983170a5e14c415687e503a610942cf85a304360e9c37e40a982c20c0c16c81fd1b5209848fe8029068e00741a280a912860a645718ba7162a0b9c1b5811113862db480f808d1696311c5bd8bb904de138c27e91eb16b909be57181a510121eec82240a98a0a00a41a2801d0606058416c81fd053209bc03f80a917262d3458b8ae506d63dd44e287ef0efe0ae42f7842521662e6a15cc39b074a2bac5af40a982c20c0c16c81fd053236a413091fd003a1ffc56f80a917ee2b541b88ad6815300a41a2801d0606058416c91fd1b5209840fe82990ffe2b7c1bf8fe10fea1eec3f687670fde1db42a685530aa215243478aa3068e09bc12886010706197c054817f011a0ae417381e306a60c5c08782ad02d21cfc3d885d50c5d0ae65838c47161102a60e28a1b01520dac17389b706a6058c2c782b8815326ac43e887b036639c4054858686ff24b449a893706e30234623426f813224b45fb85091eea1fb47bc826f0ffe2a8c0d285490c4a40344e8430b9aa22e22181c029068e00748c78161003a30fc00e86330bde284a15cc52b076e0c2c795401d803a0c0c014834705720da65c885f117310d965ec8cec86070ae43e142ef876e0a9a165c9431d3a270a15ccec50596058415c881485973b1415c8029068e00240c142b98052058431a85e50466453a0b0c01d02c109be58b836b1389095e8e68a7484072c541b589c2809f025c027418393860dc450c416180520d1c386802902c2090411d87b30611058630a8029068e060c1bf816103fa453c18483830d121a0c34382ed05de080c0048ca7179a0edc8da8c5504ae2c8c8c68aa508aa116c685910f12e5095e04991a50bcd080e0b081fd03060c2417782ed0d0600a41a3914f0c2a47941bf8345246e080c1db91a9236a16642ca858b03320d9404987a3152e25ca101d1c7203d05861bf8615030600a41a2834702c247ac8da826f00120ae41c18bcd0a2a095c0fa820304660c0c1b48ed3147e162c88782ca86d3479439b812b242e0b2c2f2845b0ae5095e184921b18aa04a42cc825712f10ae6277826f80520d1c137834502c218548da87a306d109be01483470306058430a91b523ca203c8a781f5040608cc51085e517be1924323910d033215cc7fe85de82c30dfc0c1861500520d141a3851502c21b9456e41618c2a060c1bf816100520d1c23b8009179a0e0c28a83b723ca) (ReplayFast.packedGroup 6 0xc41229021056a0b7c073817a809f03ec02786e9009e0e9c16c84fb0dda14a427a82d91dce21a48ad8ded03ce24521d3c04f0dda2b32032d15b1bda0e9c4bf83c91531013e114870d00ca1b9c281804f08f62732127c47b0ada277449788790f8e094a110c47b02f5013e114870d044a088455b824f009e140e11c84fb846a43d2127c0990a46065c4cd8bdf09f61df41d892310a6d013e114870d156e148c5ef81c50d52089411084fb0ada213447589cd009e07fc5458f71001e44a44ad842f0852140a027c229139a0714110870d156e148c27d856d109a1aa4112824f1182315c80d863b1ee212c4027463b939a23ac0e285230cea12dc4a99129085e256c281d02d0a6e356431d44fb8e1a1aa4393849112b647520bdc56d038a23d49598e412096110c4af8e5913b50196114870d044213ec0328ab70a063fe40758523038a11ec0bd91550ada213447589c70bf639d20bdc1c51ff21c3435480471da60eec0358b230ffa06dc88782f102f621346ac88268a0708a43868ab70a463da455b8229044a088445891a31316263c0e986050a06061a27dc2290dce1c32032c4fb1ff20194075ce5b0331019627d8ff904521c3455b8523044203ac007843900ca02e2075c2290e1a2adc2918bdf038a13ec7fc84a30d52106411080471f1a12c40358031086a06dc075895b080e243c42688eb122627042f689bc922706cc3c3484d909a3a0a487c95f13d1209e475863b8be226f227dc2290e1a2adc29184fb0d522adc11482251162262c46a818719da18ec281c68506b207ba0f3cded2346246c71381e7034606740d48e551d023be40b8920689f71aa41148bdf038a089411089eb11aa13ec4138d6b0d0a31841bf81ef0c760d642818d591da2244c2fd890e93d7089412782df01ce27324acc959144527a66f78d9110ee3a0a4eec56d08f625244af8f1c93a7115432d49d1827a25224adc2f51f7914de1c28536821f24ac087491b8ada3c844af8443020625a45e48bc5179d07b60f6891a873b1a044ad41e79c4e33f418681e71bda0e7407691e0939f116c2f549c98056005c10845038a06049a4e3cdeb1bce0f346f448a5924a229431588fc938b03f483c49c3a23a411c14a493796ba2e1c5cc8b6d126e2e9a4dbd1230062083465748c38d0a230c7b849af8a9a3f5c8fa49ab9356457243ace1110e926ae7ea91f483a31ad40e8489185ea2242489c18112250a0e1418ed49353153c4d2c57f22f633aa4cec6a9250526662e285c7009a09c24c7cd6b096d262e354850f09f6211410888270ac926164f5898515790ece1d583b32251261e3158c44930b04145ea497ba3b230824bcc48915e125de94290b907360fd466640b9817211ea4b9c0011b9e0a146ed45dfa0f623ba088c2f105b23bbc8998267011a25c408842d785e24414484913306f225c42ef82d720cd25c62db816d20e62a2c0498aae83a30bd40e8496d975600c24b5ce5f0829252e3598845045214a44a581ba92cb063c14a46c1a0421b024a9cbdf0cea3e8a436c22912a639ac436895d8d52256e342868923ed25568d1895291af39ac46b495384523b1c756832d11e7257478c4727892223cc8968dc90d0e06dc7358f9506621c9c7f2494f845216c4919494d8cea48c24a5c017096a1a248e54945934a29741b789ae927f0bc4882493789f21a5c1e4854f1f8524c65dd83a517d12036357880c925b387c4c3492b97622fe4619490985e20dec8824313862600c2479d12d06221d2c0db881291cb14747ce48d7892221b246ac6750ca1234e1148eac91730bc466748b18496093c11282df1f2625b2457c6710869225e22d86728c9709943254891893638da443c26300411ece3d9916c90f7024c2b24875870a1812406c37b101921263448270908b00ac17982212395210616c8eee9067011c1de4815812a31ba407c21103b2422a3bfc16d06c5101620280308147028c3bf47a380ce203a3bfc7a30d0a1dfa407cf9b2305028e0b880a28c9736dc32547b18b621ec2404c16d03251f96200845508611f5e70f8e788f8b473426d41a7834e2fd470341a78346069c71447c381a6032c67d47c1878e187413680308f6347a410147a3880e28ea101c61d0c36281c101477f880e0c4480c817118ed1cce399919a8c93473409282f906bd185613386150c921a3c17c8a8a86fb099c557809701221a3c03b8f5d10ba0df40c184010c3d185613381d5155e1a3c04b885d04b218523b6cf690c4a18ac4188c0e8ecf0dbc4d4462f84ce1a3c35e910506c219b4317474f880e047c24b908f225a1d3c21a8091110618e4722474f8cd6391491a473f84ce062a399c26d10b91c9e248874f1f651c0608f808b880e1d6447c86850115192613388310c92062a372c01d04de1b9490146fd8aaa2912256c3a509591b9600e80091ed223bc2f78c0f1512336a36bc94b073e2552189c027140507a62da81e880170c4c00542818b6e0a02349c4bb0d251a3e2db8b38803f00ac00f4651803a4222215c03f085507a617b81e88c9b01ec820464ba40a2a5a045c08b20263d1a31fc0bb1c2918ce34c8d3480170aac005462f80f234ca30ac0d9183518462d08ff08bf342fc2348017003645542fb868702ee44ca2fbc7591f72103a2efc267221247a40f745b3803a14922d1c0bb0709162e1da83ad1a2d)))) (q (q (ReplayFast.packedGroup 6 0x31a0cdc19b033a1c2a264c6171f0910fe2968416820f165c0a9894f0a51027648981071ba602746b78785018e062473483cfa10635a204ec43d085a041c04e8ebb08a2156204ec94b009610f4216809d23be041c1c7804107720ddc28d851d062a08042f4826f12563aea083cebd1d6e041c1e787511d69041e1fa810687d30f3c75e41579d7a10f40a2806b008e0f3c75a41079d7a3ae4669810707de3aea083cebd19a6041c2148156820f3af4669810702af0fa475a41079f1628748ad88510b560eda063cd6902ae374c06380ed1c2e3aec21e8107210d055e1258dd3018e03b470b891f1d7642ac083c14d121d031e06387291d79031e6b484e3123e0e6c75d80c71ba6166c21e804721060104734814d1c2e3adc21f81071d720e3c264875d02ad13260ce803b00a23d0420c86fe82af01f475d85750af63afc22b81571c9a119c172c0551ba600ec21e87e7053602f2083c43f00aa031c01d806f083a0e3404188770e2a1c4439587310df21dcc083860705ca0fec26284c90b4e19f248fcebb07c63ad23aec75d1d761e1621485e88ebb0e3c22f84bb1d6e374c21e83d51ad23af40238d192106010428883b91ade39a40a6841902d6385c38a87310c0d1d463a8872987da3aea084cdd3031200ec22f859b1c2e03b40ce87170f0a1cac0848729083205ac028871109ca1dcc5508d471d6d1ca670b8717033a374c0d7859b0eba3ad420f80510aea1ca23aece171f1a057475b891f0eb91ca621e87288f0b1c5c6e981890186166c21e87150e8605ac0dc84190aea1ca689387848e2f374c07681890076166c303872f1f4e1ca438b81068bd3114421e85e88ea30e3c023875092ab14b47c5494b87e2334a472cec105463ac22cdc43d025e239473481c911ca39a44a5859b1d75254e2cb9035129f165c37681e692972394734812f087a07244728e691ba6252c66981410b323af24a5c3e31d6a04bc21e804092371bac12c491587a23ad2472c8e519a604bc21e804112273ad41e88eb6921f0fb475e443d887a23d675d83d71d6d1c2e726910b1c2d10f606d80e11ade334c47a90b701ca39a406d8d6f01ce3ac46e9870b0e260a1c21e48f581c203947348cd311cb04f46e948e182e23fb246bc20104dd028e05181868b9728042e5464b85320a4c049864a91ab310c93a8cae8c7f18fc4a046618cc224f2460cdc707e231f245cc01d18c922c67dd88b9013208046d99123116226da45cc3ab0b5a3172458cd2b04ed1cb639690970c3d0b3e10482eb02da34ac1678ae890db02345608e34909b097c14a48458d3218a4830483788523e2c23d9167076d209e79288371c55135e16682c11ede07ba24dc4d709be126c83f469f8d3e1a5c580444d889a38c240bc54f24be3522406c15d1f191c5e38b836d08791ece22980bc81fb1a1434380fc8ed312c41de416192e6058232cc65907be0f5c65e46599d260fc465c4645992a0ca466946358a5a15b2293c03122522382234c51709790f9e2d5881904ce0f9c293874b08d10c5e0e28dbe849f1a6c18b87691fb508862d486a514b50046008811586962392008c7b3092a1a2434286810dde40dc0e280110dce12e437680eb2362072461180af022a3bbc11041158cb2061c66e81150531004634086ef206e125424784910d0a12c42f385e1058200443739176802340dc2f08011038a191431a907508721b0c075824e8f8f1a0434285e7092a1a2425c811525251ece377878fa3ca2c82393c01d120a142a106c20d03f200c236fc67f0d0e2fcc40546c180b201d4222871e8cc326f40d98b808c7f27040d98b848a2b013428a463ba28e22e2311ccf919fe14c465145378dda0c520ecc1d9003a0842281c5a11f0206c43d5878f0cc23baa27dd09f0c7e46f227ac08b0b563d0c1338b270d1e21747ae82c322661cfc7bb86de897f19c462b44bd8d4e1b120a1c357234104e670f81c8826b322c0a18139026a04fc6484139828604e463e444d897a12fa1d3c261052d0d966118198844319bc7b986ef03ce066210ece5f081d079e81b907482f702bc85a41759b8e32f40998e0c821f362463583d91b19014e029805919ed0306227844d1e21019666c8dde809f03ec02780650d5e203442281750b9e1ba4373852909ea23bc4a581ed186a33f475e810f018202646b5817a818337b401a817f08320c346c780c11d5635ac6529183071e40dc83a843482eb0194373836480cb05d40f380648183087406090710e8d07b67fc80ea83cf3e7427a886922b637b44aa891482f7091475581ed18464942032c175156e13d443480651e1d05d602785290a4605d44a7911f10da1aa4422895d096e42ac3d9802d05ea3b4c7568e6b02f609344318ff91f1a02c440b417b8caa411a0bac04f0a5225740ba817b0a463fe431184b682f705d40278f691ff214a44ae86a90a4612dc0bd823f0d82270c1788eef067105ee294852312ba42ac25b4175809e14a429181750d5221144ae84b723460cb439283331f2e2eac6768fe5208e1df48878a3f048905d6027852912ba148c0bd86a902e905ee0f3804f0a52257435488450dda148c1108bdf0cea00c4894902112b60ccc735913322fe0e1405d848102f5079e027852912ba1aa429181e702eb235c3928f9702e9079e29486a9108a013c4ae86ed0a4608845ef867511aa) (ReplayFast.packedGroup 6 0x462c3be8cec858b013417982f5051a37e47ee88350d0e2c8c30d91b50dca071416582c500d61962162cc6913a901ae7fc8db900d50a36026868705e60bd417882c506a6123c25b819716460a3431042c5809a0bcc17a807900620bc4343876b22d2383c4cb82b981f60da2026c6b5091e48ac2dc85b7236a0ae40268fef121224fc7db803102460b14654404d857244dc28783b3236a48ac2db85ab0b72007424784b7009a0b9427a848d02f2224401889291985123624784b7236a026483d91830e6e40c4611861908690ae689b850f076646d491585b70b561ad42478db3091a41e44488df90776131427a82b902f113d660a874f0de51316484920f0de5123689b922b10fe123c25b850f00960a642d5845b85b21c321d9d22b024304842889290858b123c1628fef2266099c396817102e61c048aa9079009a17e2162c385223a270c8bf9047016602ec16182930ade187c5458ab302de316a0b2c8910abe158c2b4817908a6116c22b80b105ea005c012802b2452059441a8fad20da0ecc8a782c513c615f481d823908fb0a4c7b442c5867e44c20b2c2c5002e01ac0b286c31399059600b806b091a11f40b28ed288fb11f413782cb0cb1130616c86f2891b32d4379447d805a005c012802b0b8647ca1d9c3b30b8609c223ccd4d0529111e5288a66887b221c0c3441fa3ca12e420ec0470375106e24686931819100e0579052877b0ef4025829887d32f3427743cf847a19ca077c17101dd0f2e3688c28870305b4347907310ba1fec30e434d803a0d321bfc341003a143c027436b88da26a2051c4911c8644940b880a3071e28cc7f68e8681474534051419b8336494a167c025059d08ae1c8876883e716d411541078d22041a0f4c1f303d1075e32381d6803f009400f43518d62154a176c2ed09690b962d5836a813f16c404f42778e0e0d0435485ab21a23eec88390bb021226741bf84fb071e25b20c2c707040223a44c982d904ee06144ab42d58b5643443ac8819147e13d486e42d38b4a47e2154cf61127d021e3ca87a7010d0a6e169884c84ab43dc2e4421b8b2e079a0fac1f51cde27920fac5f10bea279a0e5c9331329070e31488168373060c86941a381fe27820cdc08b136505a67c690870b99055e2e685c50b5a49d20a2c21b1305047e00e926a821347442e341078d2e1a7460640e9816602d432e408b803a022c37880a31ed1022e00e808b0dd21bc408f80f10e021bb404c800918c9022e16c808b080601f454582990526025c131803081174534203808b0a76100c1ff853d00fa00ac00b82f9180a0d8c8a0905d04be024423c829924761ba43788fb5020e15c48c386b5024603a42e181f5048208d476341078dd2005c0158c051f6a1bc476681c4811748140458e19240a150424e80f1012e0c4a078c435115e213491a408b8116007412e40efa1020d8a063d1e91061031628784bc814f14fc7bb40a584020f9a04ec4a10bfa235c55c4087891228c2041c02f00360842028c0930529010e348869e806f01447348eb7006e23d41728157028a3e344a940379d6e0144734843d1c2e0b9401b84bb098e130475f8ebd02a6070c0bf8ff900a239a46b78107018d00de17280431ba6385c076809d1d723adc1c6844500b201447348075006e1cbc3c087131a8e0fec2968601014a3afc2988e4d014e05fc0c78d6f0076020c06280870dee3ac413c81cb04aa3d9c75740a780a239a40bb80171f360422052ceb71c2e010c01b872f0e261cec05280a702fe03c40778e4c81e305fc0288e691ba601e40c782d51ade3ac401d80c5010503be21e88131d5e374c076859b105a0d441a78eb305864212052ceb7013a3ae41c684451c2e010c0528df70795029e0288e69087a071c858858d014e3aea061c35913e500de04e8eb91d6e385c02180a5071a11141e58dd301da166c21e803701e2419475f8e4d1d6601e47cf8df6814b374c076809d1d720e34222859b087a1dd43bc87811f4e0fec84a803701e241941868ebf1c9a3acc03c8f9f07024842021ce17013a3ae475b80a51d76030c75a841f1ade484c0288e6900863e641f440c39d6e014473483df19a6420c08440a58832027475c8eb700a239a421e841d083635bc75a804b1a6e477c152817f1c9a02940668cd32106029e1ea8ebc814b068c6e980ed1d6e0144734809d1d72029439787310e761b040b4829b0a623afc3a0845b1d820a8c1548eb105163aba052c1a308be374c75b80511cd2166c8b584c1079e3af2028c0511c2e02942ac8d6f1d763adc6b483d501863fe2028c0a500a23aec2bd80d10342374c2cd80ef0e621d0c05340ef9ba603b4028859b006e3ada061c14d1d790296489819b1c2e374c02884c50c0e1cc43a180ef0b36030c05281b90aea10f438b8d6f085e3dcc23d847d05b2115447240c380a2066c70b84c51ba603b404e8eb9088e06840d780750b36405c40e80c301923ac46b78cd3085e3dcc40682d9105d13162638eb68337066c172ccd307be3ada0cdceb71f1a0534084c3db1d7903be6e9817f031234f46b7405180a23af41ed8eb680a33adc02883d71d75014675b89151d7e114c2c4843d08fa106404e8eb91d6e11142718dd30b3610bc6b7816b0e2a1cac39885a70082066c0a680511c2e042430384c505ca470407745a787be334a2accdd30312)) (q (ReplayFast.packedGroup 6 0x99c6ab42fb85161b9c26a828b00de01d461e80731af60d646c9826705e61bb4037807500e635ec445856f1b4a368c36482a5120d0a5e17986ed11260a5c44242f38516452c174428b8dce0a2a15cd13305f206e2145c6ed01320a2c15c42a580e201d447b88e7117e0a9487d8fdd0f12324c464425580ea095445b867b11790a2e44988a701320a2c174c87d06ce0b1600e8856851723841458884857301d4037889305721e24453842311090ae644787a500e201d489088b284ab01c403a806f084609543c48db111c50ac603888bb11da23c447b84e911bd027e04f8758854b01c403a806f120e239c46d84232206412214bc8b3114e01d4037842304aa1e243d2878c851b0234049809911c205b413381d5018e024404f897a8517228c12a88b284d312dc8aa8493082909966b98da70bb63672130c1011239095603a806f00e644ac211423d840a0ddc51f8aae840b099c83788f883cb1a1424a8491092602442fb887b0061078e583836703bb007453140a38146455204ac43108720254130417980f601f405980b5215105d600a816f803a31c200ac0151f9e46d46764123813202e4942406b860e05d200ac48f096e46d47e7801f239a01e4091801500d605bc0bc81dd07760a947db8365053107768da8fcf091e02644a68365024105be00f80091fba3f3c8da8123179a05e40b7809923060d948d58b2f242905e67ee91b50246314a0b7c01f02460e0c7ee8fcf069a123c25b817f04f20eec15280471b0a3664275406b9fba00247e7834d236a123c25a91cd00362f7c0358199206e46ac3f98f9b070e0fa47e791cd236a3f7424784b7069a00240358199235640dc00d8393005e01e40b8856f25620d440c58c4f0eae37dc5cc406b831e3fe47688942802b3f747e7801f069a123c25b91b502461bcc009816f002a006c1c784c3058a2734035908701aa03aa00ac48f096e0eec15280151f6e2aba0b7c1231fba46d437980131f9e007c1a6848f096a02648c1836501d646ac8188eef070e2ed42774123803e1bac091816f02f207947e781dd040a47341b2801501320a2c17281e3051908160f28fcf0dd633b20eec1e51f9e1bac676848f096e07740f28fcf0dd6048c83d801f02de05e4356801d002a0b948d7909301f20bec1068265052507760f28fcf0dd6048c83d801f02de05e437386ad091e13d480f8675013207740dd8031032e03e42468ce883cb05bc1a94179803a09520b7c12304ce1b9c37586ad003e123c0b784f506fa1a3c37481dd1f6e21744358fcf24621b6c0bc8db482df048c0b7817d8dd21b9c83488190e1905be09190690dce007c2fc913702de1ba40be8b1b0e1905f6356848f03ba048c34382f90eb228fc25b41798ef644cc17c812482df14441a481e282471b9c004801f11723f3c0be88b90dd23f3c37586ad003e123c1a68123206e079c0b7892b11560ba425b84b52302420c497416f813210d494283a9082d048e45c86e90dd6048c0b2d18308f5048e45c86e91f9e1bac00f848f230624ac35688ab069a07f478a4121a0a20a62048c02f012104368dc91fc812316e404840d980f60a32048c265051900960188f5d2085007e00f80d902420ae402686b5091e0ce425b401f81b207fc15c922b0d6a036424781dd233205940f2822902460cdc0e8801f004a04847ee804d236a12dc054816f012205cc08686f314120ddc11e8294821b1ba44e18385085e09a2048c123004a1ad45178179103e40043799235086a02440868f60803f048c01288350572123c0dd801f242e12320f2c1650572477490591fd0ce246d44354165891e0ae48cc812112dd051673d85bf1cc903666fc8db3028a0ae402686b5091e03641498299009607942b0822902dd03666d98205028a04841bb804b01b20ae48da8fdd0d6a123c91591990ac20eec091842f01320a5c0b2905b0bc905960b2845c852f1ad42ee84e124e21302102c48f1b66051415c8309236a3f7402686b5052e0ac491591990ea60bcc0cd86f31dbe344410286790246184c60e864e85e71ad415887531a76366c2ee86b702de1bcc3278edf141221b40bb42a59f8e12da0b7c6b5024622440618336828b05145ef848f057204847ee804d0d6a48ac2dd81e508b60a4a0a2c1210572013435a848f24560c0c25b4121840236cc09081230b1637e2090c2b9245604841008db30b5e3f7402692910a1a18c4137870f076a162c0358891054a030c6428bd31326308c0b7847b12562a540a28307128505164608e0d197a3a640998144854b1ad415c922b0b5e048410092910e1e36cc2c58891076a01ac13786310a1a16b47ee804d0dbe0cdc14c88d9054a48c469e84f1059643a405886571b3d0ba650481451e290ae66fc82f5080a01dc2c582e90d0e265c37682b885d30bc417488ef07660bcc17a91b516460bc41d3876b1fba282437943a7874e064a202d137074e066428782f105d203ec4a243b385e60bc40268514874f013417882f3074e14546fc43a7a36a0e9c3c79128874f3f3c0e282f1009a2f7c67682a50392308c057847886d3090421242c58cd611ea130c07d0809013613081ff00990a3630e8c790c410136130801d009a0bc400a86e51fba251200ac015012615947e2886d074e311a130d1b5009a0bd41798687051a36cc6fc8b230c4220d413082c510da) (q (ReplayFast.packedGroup 6 0xbdc7f94029857200240c186eb0dd20c440be801d03b62ca41088193005200b414083ab20ea0252014c2b90622060c0ed80fb0dd61ba40be801d1652084400485ab10d61ae4014919b1eba332436c868b0a423b741018cd719d90ae6188817d0702060c04e82071f81060e0c1809d040e09ba0c1c31102da01e407d8009005241cc17387c10306023c15c42e78702002403c831102da05c4014809d24ea42ec3fe835b05cd02762fe831102fa02721c0c3110bfa05f400e826f19c90ae60b68079070209b41ad8347006105f60be8008837301dc0468093057205b40dc43118aa2235c2fe801d23f5027600e8ce480531bac20b83e9082e1aac00e809d0cbe00a452084170bfa00a45bf83bd082e17f418880290d1a1aec3f787a70f2a1ab42158425042d10ae20b85fd00520dbc1b386ad08562fb458f87f913b110ae20b85fd00521a341de86bb0fde0c445128b428053105c34686ab077a027435d87ef0f2a1ab401484870be62d9a04ec4170d5a027421584870dd22daa04ec01d0dd20272215c3bd082e17f4188842b0d5e1ab43078795095604143748b7913820d9c3fc8b1288571a34244842b09121ab434686bb0fde1e543d384a916fe10965a18b650a9643f47b64311882e17f41de86ad0d1a1094188848908861aec3f787f50f2a1e9c3dd84a907362dfc244845a88870ef420b842506221224346842b8d761fbc3ca802989520e6c014431180120c443748b78884b105c00483110bfa0ef4356868d084a1aec3f787f50f2a1e9c3dd842b196e12a41cd844308b714cc5b244439c36105a215c68d0d560ef420b86bb0fde1e5400483110d5a10ac1cd82171f5e17cc5f7442b8052105a212c41700120c441de86ad0d1a1aec3f7879517d60e6c549801d0cfe31743c34417882e1a8c5b044178d461aac2fa8b98862319fc34083110dba44b2202cfb9238d0ef635686a30da9068e0d18a66874f1154515437d994a0ef21a3c7fd08ed07ee2268b6703f307ec71941859a3a38ec09b8e9681b701c418a818480e3036c3748071198e194c474899305b2080412f829903f2225c1a341f988a6326c69e40db8d0e2412061c0b50ae101c603880c322460bc48a389990b5a23a416c82010532012c6548312818701c4374912311d20b6448282010d0a19fc2d682930532097c02584e1070e0172038c90500e216a437486f10dda23a4278839b1906002449b40718d0e01c47f785ad224624448cd40718dd201c412c86ed062a03ec63240718d0e3fbc2d4868504ba1ba489186f116321bb42a0905d0ce601c47b080db01c20a6414a85c3018607e415340718012313c03841f983f2148429488c3074e0df21fec08b0336097472f83fd2402425a074d0d101d10ece2d582672442427a10ac3b316ae08542fa8b5a87d3085439a43b3842a2d6c1d985fb16a90ece00e8a0e842b1ba41f48215080a08045aa42158de22d4c5af82150a9e2d3c2a68b510a921bb45ae888900121b94325885520b9085637686f1155a1bb400e8a6116ba0ecc5af87ff042a0dcc3128d950d7a2c12202c4050dda2d72202c3b30bde2d5a1f4c01d158d0ece00e8a6107662d646088a891b590ece30086ed00122d721d3c49320f90df6766820c86a7142c45888ee800b0014320400d800a00321a8c00508550d260028ffa867300143324337800a4912184c00510790c1e00286f68607001438e42fb800a1c6a179c0050e3d0ba60028722858b00143f4411b800a046a158ce1f059a274c22a805b177d0a962368a78852f13645d2428b84b215c2132c2190bc9095621e919a84a7133c430413d84fe0a1475140e381c6417a01dc13d031200ec0d0904e843b053c8e6410f8d62492a050c5d71e2101d63548a7680e7021c4bb87b7222901c642d8873173101be20087e50c3500160028009000a01bc2fe889880df0b14037883906ce21f440c8810800b0b141b78005107101be1b782c4800b22b4377800480db040c5a94005800a211c00e836d10ad001617482f3051601c437386ed00da425c145819700e21b9c145817f01420014037807300ea0d6490a8d7f103609946ba8c2308c61b0c6b18d4f0f5e35f203ac88702da0a2c17980710dce1bb40368075015e281c8578a3f024501d60b6828b05e601c40378075250a27e440a8047203e0d941a5810e80eb1b9c376806d0852266a036c8b100da01d40378073086a35ec61e902d04c6097c06189631b2636947c78da30d92241c2fd890080e30a2c03a806f00e2087412983431b15094e145806f00ea08740398d7b04ce0bcc12985490dda1b9c2b782b108a622146d0846b114d094e10e807500de0a2c6d180731af6099c37380710dda094c35385170332126c6c5425385e6094c152825511250876179821d04ce0a5a10ec07105e60a2c69f8265043a0c0c14bc6e7096610546018296843b050c10e82698dce0962132c06f00e60d0c6ba421d8826087477786a90d46206a038c6e705f60bcc145807104ca34fc0a182690826087477786a9103509a614584d484cb0d641338191206e104a038c28b05e60bec038806f00020c0c54a8c73082a104c134839508b240dc4598f9718060644183835b12d61a9444f8f6f04ca257c4b48103003a110a183c06f00e636046bf86c91aed0c0e0368eef0d7a11648e3407180e201bc03984b3094e) (ReplayFast.packedGroup 6 0x1414065856100fe058c0b88155002501fe260807f096607f47d4407f8b4203bc1fa81951f5201fc24d85531cc1032e00e850501ae05440b880ca82a3022c00e81eb098201c42b4801302a2058c0aac54109d21224182415181ae032e065836282870be43bf40cb85e227fa045c01d0116035c37880910a0a432c90a81430ce2032a06bc01d0a0a035c009801d02a20d6404881550329035e378826701ae054400e85050a5a1b1c08d851482a30d64048815081af02441ac80d702a3432c04e40d7803a035c1ac809102a214140aac26700e20d541318359057601ec3788b770dd22b1404680930236213c0128fd9076e220c22b839682a3065428240d7803a1414133801d0de21ba408d852881230b6404880d70de21ba490340d78de2027406b829506b233b4048c091067e060a06bc1830de20dec048809d003a47f406b808d040602640e4811b02a2055417741838122027437886e9070e096416182bb242a0a4c3f983ce81af024437882dd03060cbc0e381c501ae0cec7778070865f0cbc1de42dd8de20b740728315038d024604883ab803a157a16ed0570ce50246048809d803a1412048c091013a0b0c339409d81221bc404e83ab0392035c3748eef052a0d5400e83bd0236032c16e43aba3fa4024374825907561bc404891fd1f9a1ba41de900904b20bc4065809d02360b7629e83b71e0605ee1f88cf4813b47f404886f11cb63f3480486e904b20bc404e80cba07a0ff485c409d8de21ba472d8fcd077a054c048809d0a7a0edc78183ed1e09027608d809d083d024637880e50392071c8fe84911f9a1ba40658ba102a605ec91a87b32036208426f85590daa046c048841e82f70aec90a817a8197032c15f824c81971bc407281c709221ba47e683bd23fa352c91a87b3203602f41c3843b061a032c08d82670c3d032e29e83b71dc23bfc7848f071c5a33d415182dd019638846f380ed0149124637880e5038e1ba488e85a3242a1fca210c5050237036c00a8929023602642af808b0ada097432188af0242082a08dc55f002a036c2b484e909ea03ec26083a10842004c248817102350bde32985608013002417b456980122e420d1c0090345159600489428837002420d42cb80120b2a2b0c0091731157e00488b48ab300244344553801224c22a0c00916b907f600481fc8a7f0024495453d80122c7229dc00910b514ce0048a268a5f0024626452b80122f32294c009156111c600484708a4300245dc451580122f1a287c009159914160048c6489ff002460444fb80122fea27ac009170d13c60048ba289df002453d44eb80122eb2274c009169513660048bb689ab00244e544c5801227ba261c00914e113060048b9e897f002457144b380122e9a255c00918b1126e0048bba892b0024606448d80122fa223cc00917c9112622480bc88ef0d6488e42e79b6e004a16ac2d505cd118e248801285af0bc4345411182220b5a0f2cc130025036624884930d0a03640f2445ba2aa004a091c123203d10de21b843908a2327c2ca84be824742bc131891704164a142ca80e70ce2048a105c3a9041502b6056800e8553451c15480a3080218dc239845c88871504009442b8b1e004a212d1b700250bde5f08ba905ee18421f4c02b23cd0f9e92d801286e325c43ac41b983722aba105c3b10a5d078e7838f010a62393a07ec0fd222d0776499891c81f703ec37681dd07d22d920eec1dd06e2082c40c81e2841707744da872106de0f9c1058a6286e32dac07d83711a5e17d45b3437186e2109423d8b3d16d62d8c2358b6903ba03ec3298b670c4e3c7c37382cc884b1bbc07d437186e20776505836d03b90dc61f48b6511620dc220bc09904ce2abc77782d70d1e07fc1688f5d0e7d03ee00e8a6316da17f41b6841716c9002607d8008882f235c50543e98bfa17ec5b686ed16d50dc64da801d06de298a185c38303f60dd41858d5d0a9621ca137c6851091028e8a3893f04ce0aa47cf8b36813b456c048400981460024100809d003a17fc250426d83b60dbc08fc3710a56277a051c26f0011027600488d700121ae4014c6e9023d00262fe8029003a02740048b65002a3392004cadb0d2a09b45bf8505003a1aec3f6879f0fde1e9c04e802900120fa400980a323f50fa6282854b09163db47f485ff07ea2e2c7e58b8e84db1bc490f40879f6e1942014c01d0d7200a40048b5518e233948fd84ff11c209b400987ef010e1e543f88b4284db3f8457b410f821e11ec57e401380261bb45bc83e904da00743298caa84db2a7c1368b7887d317d45ba43ab84063bba136c6ed002503161a0907b018a013a009c01316fa1ba41d54013875609b436383e900262dca1f4c5fd16f50ef640c807087572de45bd8a83003a2dec46b8caa84d70bc47b0835d04d602f2136c01d14c905de49f82670bee0de40168d54812b16e4015826d012a1d2c0bb438181c2337a188cb53118a299a17bcc9917c10b5616a862d0c4e3122173cc39134230ea16ac98718810ae627e80738a9a01ca140c7cd042312244334203811a024c49f82f11ec244cc7dc816d20e5076e1528a668307448c00e80db02df0f9c16a90ba8237317c25b40a58356131c08d402980121ae4014816f0052007405288ee82fb09042e340a5805200740528f68813b1ae40b74029801200a4883809c812b))))) (q (q (q (ReplayFast.packedGroup 6 0x169425986fd015a03ec8da821484130d8c8c4836081e305c4197815501e21b84379419b82de220a0b8c6eb065e22c440c81710336319c1008209103e19e4128820d0ac221b4327420d8c4a13042d2860b09e213d43e884e9041a1e441fb82c71c02108a104c819003a0cbc26084c3041205c2129c3f709d1082645884e90dd6194c2b085a509e213d425f862713f6160410a801501f5021e0438f1483374794474819b05ee0cbc2a48819098208242788fbf049312242a0419b8dd620641da83ad0db610f4918417182aa03c40b886db11fe0d8412f80bd011a065a078c15501e20b9c009807d0d0a0e540cd420d841a0b4c3e587dd09e2321c27a420d8c4e13c2104c8b109d1066e012820d0b9503c60aa81fc8037026437486ed009a0a6c663862f087a006c1678209246a27e200dc6ed009a18bc21e86e9198e026414d80f107fa09740cd82f9094e006c4fc9063219503c63748cc7013203c2110c155032d086e129801283c3251c36b41d383a6379c6f483df07ae32047c68dea83a70f446f4413b8236110a07fc4ef01fe1352094c4d90c52126a062cd8d1dca0a1475440a99c4a04c473f40879e3a14c47294071933a01c40e080870b521a941d783ad076a016c08a81c52496088c018868b1eba03d437392930706088411a8ed11292183477b40718ca60704038808789621f1a038c5a90d4a1a2c1d783ad03824a4c93b80f903a5016e02d86ef00e21bb46f0407180b61bbc094813b04924444038833d018901c602d813b0252092488880290d4a0a5437781c1010e02ec058845308aa1c14670812b07f202a41f4816d085e11cc0e48c3723060b7c038408780b604ec09480290dde07040f083f907d210bc3769075033101c60438071142e17ec50841e180b604ec094824900521a9437781c10bce0784376821a80e3318c1ef807084374444132821b0d1509961d4847a843700c40dd80f904360fa42178190849300a402d86a5038225f209dc13b08a6016c37786e71fba15c209dc05b0dde04ec376828e8277092409d805b022a00a209dc05b0dde04ec0ad424980b61c14124805b00521a9414a842b12aa099214acf8d0a3a0e2a132c265052a0f7c74885311c950a5665085311975092602d86ef027611ec147812904923c8c01582ed0a3a3e340ad86c31cfa0f7c659426599820f7c74b424980b61bbc09d8fe7106e110c37391f082b723ac2fd863e82771bb402d412980b61bbc1d880db8dda11ea02dc02902520a5402d80170762011c8da813b02b608a406d415b83820994555413b8642146c3f0868102b60e9c2f0405b857600a42d483ad0382016c359912918f61a2a02dc2bb00520a540e0805b01ce038409d927301b504ee0fb824881b70a541a680da80b704a415d83af0052194c2d482950382016c23f86eb08aa17948c68df1225e088c2ab927305b23e3416e835d0aca14ac1a6813a85bb246c14a42bb8ad217ec09484f0852b04a46f0856903e717ec2784129813a04a4488807e8253070400e80290252089c0f9838f1f96028c28741f38a6e120a094c0290cd6179206dc129052900a616e82bb03e600746f080db005207ca177c4ed102d036e7dd80da85bb1bb415d8de105ba2e5c2f88b8e85cb248412c848085bb197c15d847b075e17ec2fa8b8a85b7118c25a42c3803a29aa15dc6ef0ac217d4154c6f109e107ce2b085f10ad104a6377850d0b2e146c2b28f8d1da20b0c2b081f3002e006c09486b3057507ce37781c10a1a146c2cb8f8d0aca3b44161856103e60b642b485fb09620aa423a83bb07d20e4c0948ccf064e48ca154cf8d0aca3b4473582a907d2049a16ccfa502550b0e286851b0b2e3e3437785651da239ac2fa86f109fe00740c983c90a6637a215dc50d0a36165c7c686ef0aca3b4473584b103e60aec00b81268577165c0e0803101ea1a2c2d48569077617ec37882a9885e35640c884c483e700ac0f98128852b3e349268f8d07e60f6c67b428389160e84281427f8912140a13dc52d0ae509de296856e846314b420942058a5a1052101c52d0ed5004e2a1801283fb151400941fb8a8e004a0c6c3ff0025060e203801282ef103400941738aba004a0b8c567002505be2b1801282d305cc009415582e2004a0a8c49d002504f624f80128237125c00940a588960292088c6ed04ed031e85380c681df451c08840d78eda23ba065c45f07ea42e2056c5a50d2e0b4c1fb84890f9a3fdc6778fa881471ba4378811a812f15242a6842480e301c404b8d7904f6360a04bc13d050502460708168811747c40fd407f803a143a038cea31ada09fc753404d8dd201c402686f1003a1082026c07100fe05d4026912302dd01fe37880d70dd232fc2b08091228e01fc7778aaf05b6417411880a30c72187c205853b10e501fe37880d700e21ba403f809105e20d8c8a382030bf2022c02481b7012e443c0b9840d0625025e03886e901ae01fc0489147040617e402482e502ed024606b80710dd201fc12c89211082022c4708205104a103a045c7d30bf101fe374807f0552081481e808b0536435c282408b812a025c21680ac80ff0b6c8ca407181ae0634374801d0116035c378837300e20ecc2598cbf0ac215a42cf81eb0d2e13a410a83a50b8214143df88e11ef21484367407183d6007404580d701220dcc26080710ad2) (ReplayFast.packedGroup 6 0x33dc1f58eff085e362401980bf017602c422a8f13010a3b8c33182a300c5021616f8279010902fe23d83eb1dfe10bc6c4841918ae3b8c143808480b31bbc376847b08320d0c373846923e2070403a83d107be33d467f842f085231ac67c8059018e2d9c05f84c71a8e32543a681490e3232040b58cb2818f174c2eb8d01006e0b044e940bf96ce155491e405988f610a467c8cff0dce1aa402c85b124da366a02cc5cf071a112c02c847b0832179c2f08213045a115410c89630b0a12046738601196602fc1fd81a10f061e04181877705422cac3228cf2815b0f7c1eb8cfa814705ec04ec3cd07ca33da046c11b185502260bc808904ce0d7417c86bd11f211641b080c71e463e440c1825a8113099c1ae82f906c223e40448f2302ee3d72004c009013901be12b80f5024901360aa8012803f3f74026801f02e9014677983d31de9013600e804c803f3f3c00f404399120fcc701401f9fba007c1a68fdd236a18c4021853f08f62a9c7ee91b500a203740209035218101467fc8fdd0aca46d431880430a7e11ec6f5801f1cfe04c471291cd03220142021c48f096e3f7431891b5003e44dc288805b062a15941a681c5059601446df801d008501461a681c5059639fa026cfdd0a1d010e07f84670345007e7ee801f00fd009603e81fa8047058c5508154804313b4550401ba0e600c483c839100dd005603b8a58801f026413188ff21963f4c1ad834723350026078856900121ba40f94009801205b40078477002a13040778cc710361fec028401580120054007847706e605540b180f10ad2006c40d9215004600848da841b09d20fdc012828309290096314916f200a233a010c5a10041008e1548014803700240078357002a11dc0b681550de2331c1bc801b236a1ad4012802308f212240214025813242bc1a38a8a8047005400d91b501e215a42d0800902aa058c010c25d0c5213a41fb8ff70a81006e07d800f06e600240aa8163036a12ca007c00902aa005400d91b50046005400d91b5001205b40aa8163198e1bc40788569009a0d74010868905c20bc420d808d01461304012823d1f6e003a051c5a10f7a1ea47c084e8811b0264105921c809b00548da800902aa058c66386f101e215a4128826709821684046804d0fa21f3c3d688071f0213ac24d884509b10236131825f0132109c1058438803700240aa801b220a0d74260825f0492010e07885690b4200240aa8163002a331c3788541041a06c47fb84e907ea109c85c401b80120554124801500120d6c0aa8163198e1bc400d87a9008613041b883f521da0852021c7df0f523e042749215058e13c41068539019619a200dc0f105d6130c1788569008613042d0801a80871d8400a80f105d6130c17080090de215a401281eb0602150427881030bda15942b081bd1c6a031a012ccc7051a2aba00dc4b310ce12fa004c0150de203c42b4804300120d8491f835f04a2099c17082f9098216845ee804d0f9a00948da801b0325009620d87bd0047122c07d401b837a049417085990b262cb4238841b0f79002600a801b0012164c8654009802a006c01280f11fda1bc41b98043198e002434086850d120d8c53a825104c609bc13d80a30452273a004c0150036009407885691fda13042d086f10a920dcc0218cc7004600b4167814307d23ed426182511d9a01342b287cd0f9e1e5c40380090cee1224367848c8013002408184ad09d100960c99025140216342c883e08047005437880f100363fb4371854906e6010c2b4802314ea0e1c3418687057e17ac05684c080471304178863b06c61584297825108ca17b4255401b802a009468a8bdd01e214f400a80f100861bc42b4808d05e20d8c89982510982168402687cd0f161e5c8d9801b00460852046c015032606f40df8043198e03c453a8259069a1a1c1aa90150c3a08c41db81e2809b182c7238128804b1a24899836304a21a143408373008600543788cc701e229d4026808d004a12641c88493014614f40f1831d0bcd028e26085690ac214bc0838c6d041d0096021868922660054663804d011a29d4078836304c61a140cb809304e200947b883bf1efe16640de853d09e63d2c7a785311cb902361ca8204809b1a241b1825f013219342138a010871010e0cb8015198e024c046804d02e611246638093009a0234021404d85ce004c0a88024808700547f681732282028c259401581e215a402184c1002a055425986f3009a0d8491f835f04a21a24341868703f6004c1fa85491ea243bc2b087cf097e1784403869b2291028e1b984c102aa0d8c34486830d0e0bc40fd801307ea08248158fa9057e17ac2b04043802a05541338361009a1bca00ac0150086028c1338361009a13c2051c171002a12cc07885690982084402687550146094c3aa84c306c2094491f85a121de12fc1408214842313c4021c65f0de5006e0f582ff229e130a00ac6f302c6006c274804d096603c42b484f5008613042d080150f521eac3e78e4704a244041ae84c301460bc42a08211097d010e2a6804d151223e435e893f0ac20fd43128043191e448200ac3f72242214c7ad84fb002a2d4a0cdc11b0336004a12ec49b091a154c13f405180a2434a0b8c01b0de503c60b88c530ca603c2106c4f10c5212ca078c0f102e20cbc40c84c1116202b62b0852f09d2)) (q (ReplayFast.packedGroup 6 0x4cc0988d071cb63a22006c06b003a01b42ba8003007e051c5d0891d0c9233546f98d0702823cdc0068f2e807f03bc035801d00da00fc0788cd5014a04bc32440f1800637cc7448f3901e23cdc09f891d0296341c00180f102273cdc1ee8f2e81e3053c846403f800615242a683e719aa00fc2bb40ef801201b42ba80031d3e0d2c076c01d14c201b4089891c80d70024001806b0d8e0c7c1c1834b00dd01ae004806d003a03b40b3806b00060d04004816306e615d4363838304b229240aa869b0a9a09dc0d281b524c2200c53e84e30f4e1a9c26d84850a6901ae0048003069615d4363891d00d640dc90380ef02a901ae48e86c708ee000c03580f11ff20904121829113e205840988bf081e3002427e81630d8e000c2c387b70f4e160c0aa80f082cf0074036857514c205fc0b340ed81da05fe004834b000503b600e80ed14c201b42ba8167923a0714089c995036604046e340ed80da15d40768cec81e30d041c140ef8aea1b1c2a682771c0a38fc09881331d36396c69340ed801205fc1b9806d0aea1b1c001812f06860e0c12c834f01de153413b8e051c7e398c076882d02ce18cc27280f10e7903be00486c706860e0c2ba8a4f14ea1a24009800905161a9c08d84dc814b029400440c5935e0852052c003010f0d2c48e408182aa0d82038c73304a901b600e80ff14cd00fe004834106960874846821a801b0f441ef8f292106341a001c00900e2000c01980091e1a044c77280c5010200dc14f80030d520c34006807101de147c28b814d1c4a0da41998deb0dce03b405282f11fca3c72001c009010200dc03880ef022601b4553814d02a638946f58e7f0dce000c2e786ed043e3bdc003c0090d4a17944468dba800700240778071154e053471281531cfe067437381131dca031404080370a3e145c0438f151e1a11142eb8007007e000a089c00d047e2a9a036c00908763b9403682691ded01b60628081006e0a7c02b80ef00e201b408982fb05e61c240058e25029a052467d8deb1f0639fa089c0ef00e206a40cf8e25029239fa062c0ef00e21f0c06781531cfd000e0408037053e03bc038806d066e0b140018bff0692053467d4081801a08d467d823500b100fe263828b1e39003600486ed001a084c125818501023c54754800d039a015c0778071029a054c7128deb1cfe00fc07680c51e1a0e341a883071dee1cbc15a8c8d0fb103160068213048d020600486e7001a084c0408087801201c407785171e1a1474056820f0bae0f440a6815300ce36345b38f031c4a37ac73f915f078a0f0c20c81128103002435282470bca179c15b85b11a4100360048ea900e203bc28b806d003a00dc553814d02a608e47128deb1cfe3b94373819d007e00341078d8d018a066414c856b0312439c4c4899110862634171854f049d0036553800d04723b940f080091e2a01c43528229252603bc0a98e7f019e0534712819d00aa1b9c0338ea90a3a007479e822b21423c34764844501020d6c7458ed68103002403880ef0a3e145c0fd8635010d00360048aa704723b94077807102a639fc067814d1c4a06746f580ed00aa1b9c75481cf061a08943ec872f0e621c4c0408d8d041e3c5478684450d8200347be82a11e3e3b5c77b83c108ee07f2107c00900e203bc28e916103c33c0c1e88f0c839f00240678ea9007e01c4077851d1ede3b5c78681cf053a0f445928f031e2a2a148b086091b1a15ac77b41dd85aa0e8c3cc40ef9e360f6c78640719e1a01c41ed8f1a80e3077478180ef00e201b40e083eb19f63fe47cd801702ae10e40f041dd81de420c55340ef81de37ac00e807100da0772077c703154d01c60388f0d00da03bc1e4893c81df007c036893480e3002428c86ed01de01c478680ad1ff2420c075815b1cfd03be0048519003e116c373806d021603ba0fec08703f902a6280850716a501b6553820f00da02a46f5406d8012084400e820f1cfe04bc6f58219003e144c0368ff9036606640e5421980120864097909904210866004812f1cd608441078e7f0a32455c7fc812b06fe0644376899d0c7e17d43304211841e39fc78d813f1bd5083e00486ef025e396a106c46d1009060e276854f14de11b40dc82ef0afe070c53586250f6e29b487187a707ea3dac0c1420980121bbc18b4205868200220b8c92502e107ce376800883cb0fd4678404d8a92153402641e38d2e1a645b341bf950a267a05ccf8d01c202e20dec54d023506e623689a483630024353854909c101b60368a66834715542a689d680e300243768070832f00ac4e482b2830b1b9c004417b87e20f8c1eb8d0c80b7016c02cc0ad00b1016e67b805b015905d60aa835e82e723fc0dc8267155e1af40ea83610cda0a320b8c1c50c7e36fa0b5c01d172e17c4025cd2309422e3c10088e9120a22c423783930772012c1b2415180121a94925410b8216259c4ba410b8aaa042a09dcb6715de153c57d412986ea2b4c28484e71f85042e2a6896081b7036c00441079eaa3d8c1ee8d2681ff1bbc004407f879215540c24009801201fa012c0790049002600483aa81e31cac08540ef8c6a3c72065c3f5027502fe1d284a50fa902ee2a4854d03c902161ec8baf1bd1018e31183d91e2239442988f0a80670d0c01980ad19ee0d0c02cc3f11e1900ce37686ef068604bc23d841900b2) (q (ReplayFast.packedGroup 6 0x3fc084812708da003c00e80230bf647ea011c00503e604840018bdd030a138c00e8155004604ec08a813f14fa01cc54d413b83e6044a093c1f3001e00745374121803a11ec1528002801f0424052818503e603fc002801d0242348c91184a115c207a4171800f024711ec5a484670005003e5d28ae10d362e3c45484e3082e02645ce85a1001e10e485c839b04160fd410a8ccd0441003e04c84e308060b9400783a300e621c40aa80fb068a066a090c109030a07cc07f800509c60074236800308f621ac2fd920319ca47ec5c98417171a070c07d813f0227079c8c1408f8a16149491b87b120ea023a007c215007a048c105843703ce003c90a410983e603fc5bf85fb170903960e2815b1b7d038e0de81b0816f02dc5c440df9266072c130821481bb3bfc1ef8cf480a3014467940b7879618ac618400582fe067c05b8003028e061407d80ff23e200145c08b9b09da408a002c5f50009008678981dd1dfd001607f818503e62e945708147172e02dc00182e5170a001400f80fb23e20f246ec400583e62e1405b800308f606145d28147172e00145c7859f0d36007453782e3004208541b684f907460dbc50b8ef90cfa270414b848902aa432a06acb9708da2e02069cfe3078102de1f683d71e1d02c61cf846716a5029e77f804119ed02567888f130d923bd2045cc19030d00be0178107039e0dd2041c921039100860f980ff004240dc83a802100db19bc06e80411101011611a8239124500860368021029d00c68f8848108a2110a010c18501fe05fc036868300620114340814703e644141af835d059a058c7b782630512037472d8067038e12d40b6802102a901d60e78fd0804303fc0cf8005028e01d422f8df716ce00845c04075910227e41db40458706248412c9141103629d44b281c6806301b433f817f01fe061401880450706248412c9141200e071a022c08b00da1a0c0bf819f000a051c0f9855106ba0d7c7b79193008a091c6e280e2808b01140ec4031811601b433f868102fe03fc002814703e6061400e892d09ae387c1668247049a482404189c900ce00c440784b500ea1164240408b81fe051c8d5817f03e63e4c72d8334800b02c40bf806d0d060254053835f01160d740a38707189e19fc2e2890503e6061415e82b1125a387c4a883c110c604bc21d8003033e464c05b83ed10963d5c7658e391dda37f40d682ab01a6001205bc3d7000502c6053806d0d0602547f7867f02121714482870701fe07cc05880b7051e48bc0e340b7830e18f48cd40b1833e05fc0368683012a029c1af91930e0e051c627867f120a07cc05b80b11b8a057443140b7833e05fc0368683012a029c1af91930e0e051c627867f120a03fc0f981850ae202dc3b89135090102de00183d7033e03fc0c283ed1eb2212c7ab8ecb0baa04ea053c09500da1a0c0cf817f030a029c8c98a74814f01b433f819f028e03fc0f9818502fe0b9433785c5124201040018905218a0964848828b0d0602543838c4f0d02029c00983d707da3d643338f571d9617543fb40a7830a464446e818b030e47140ae408b828e067c383817f00da1a0c04a8c4f0cfe171407f81f3030a0d7c053919300060ac404540a787da0f5c798409580da19fc393407583c22202017c02f1cae0fbc1ea8d04805f044c683402799aa29ca00cc01903e203840178881037e20ca00cc2db0e0e029c058802f03e2038425c902f01aa10d421f80e501fe007c39c80df005612d43408199030a048404a801903be13249238027024e05fc1854027830a01d40a5830a8033061425c902f03e2035400c802f0162038421a843f004e00ac83980af016d029e00c8027005602c401781f101c212e481780d5086a10fc83980e501fe007c39c80df015e061425a81990242025405380b7839a07ba053c18522fe029c0f880d501ca00ac0ef84c902ce392409680b700d211346b38319121507c60e6866f054e07c4014883a83e319bc1538029037d078654281f71075023e0478198820f041c0f08d1d07aa34a20f0c3ef24cd073e2a5855517110396072922e837f07dc0df41cd814a27f20dacad30746357a019c4fd04290026019800883530a54004407580ea0022088c111001106961bf800880230044004419f897a002208ac115001105fe55b800882fb3594004416799ba00220b0cd0f0011053e2e88008828f3e7400441418a3e002209fc517001104ce289800882031afc00440f18d520022077c6a700110296352800880db1b1400440438d86002201ec51d001100060048003069601b46f18043047609046eb8dd1053e07347fc8001007a344c6fd403d807a0a143a387490e8a1d6c0f885fb2051021e664835280db000c12180438012000c361804280d70d2c004403f8012000c1a0800d803a01b4006803f042a021c05287b70f2a01ac0048575000603bc534817f123a1b0c0018e3d1c064a44099817d1a4903be0048cd5074612bc10b834b123a04044ca80ed82aa33b2052c009010e1a9c036801d001a00fc10a806b19aa161c2bf81af0a92153408d83e709b6145c0764087801201b400e803f042a01ac5258a4701f6153c40b84870afe18943db87b90f2a1e8425484cb099a0c3c3de85d914d6343c1d18a6880d7002400184fd010d00fe004800d00d6007403680031be638bc0438575025e) (ReplayFast.packedGroup 6 0x11a031c199003a076c08a811f042a356408284771219011e03d8069000a054c033814d001603c40f9803d008e066402d805d80ba208c13a84d10a4d017600580f1000a00f417890a106620ccc2198379227e10042ab405b801603c40f984032036016c178809a80b7002c07888751e910166007800502a6066402c4047876e11ec02380030162256202cc01d05223da2023c00b061a38846f38d8721ce39ea016c00b01e20014007803d003a002464e8247029a019c0a982250b8e0cc4139817d195e03f41c28477101211f2015cee10b7e3a9200bc1c5003a23f40a5400f83e600b4001800f0b7a002c00e8017009e00ac03c807d22ae018a016c00f0b7a002c00e847b10d6013a007c005001e07cc0168523008e11b40018c8308f5014673e8e83098e3822023c1f3174a03ec0f9804707922e5a023c0fb005a153c0028523001e07cc09183af1e2218d422d403188d63b3a016c0050a46003c01681f3001603c416680b71e260f7c1eb83d11a02000c0d48f08805b002c07880050222441c85d82f10645003e007882900160074027400f801600740078903009d003e007800b003a005c015804f015602cc05a915711a248b40e4807e80570014291800b003a10ac03c804e802f002c00e80c3009d003e005801d11f6013a005c1f30016001400b813f0266003c8e6801f19da023c011400f8016001400b84cf027e04cc007802d0806049407a803101ca30ac19a4017802e00140238141001e00b4201802b049a00c4072402b801600140238141005a04b401e906d08f6100c01580170292464c007801d049a092c0cb86f5133606040fa402d801e2732015c017000a011c0a0803d001e002c0528151030a17942f385b124da04b4001906d02f5005e00b82bf030a0e1a00bc00b025a002c002804700b202940c2803d001e00ac00b802d01ea03dc02e868b0b5241b406e81b500a10166002800b008e0504007812d005608bc20189cc808f04ac005400f80160014007800b000a05348e6801f02662e847fc81910046011c048800308da35644dc4047801600140a6808e808b01bc1c1403184024a4c2ad400f829a04aa005c031010e12ec00781f301fe001400585a902a217141138235008a11ec6f0886b0212148a022c00f001600c457e81508017003c0188207010e07cc07f8005008a04bc023823f046a3e6c02c8403000601d401b805b0882002a04acb4504d90166022804700d200140078031040e3e6c11a823f025e080404380ff006e0164001805b088201d4005c09507923dec7118e7300160c2204ac0ff03e6035203ac031008e08d407f81f3030a0964848807480b700c40238235010e12ec0c281f301fe016c06980759bee035202dc031008e08d401b81f301fe028406a405983e6061400e901b13a644bc2924047939a003c018820103e603fc02d4045801e00c410081f301fe0114023805900b7100c09d4059815a000c04e8059014d011e02280870976001407f8523001e00c410081f3015e0cd4072800300b6028a022c0870976001407f85230062003c0c281f3210e3fe40708e1f124206dc5068003022a0f5c04a4031801e4a4c38385cd056600c407190aa8063003c2e3867f0b9a4a4c38382b3008e1a1404384bb03e6061488382cd193a03fc00284e3007a01a4861886b01fa058c022845f08060b948f88031045e073c550898110e62bba022c0ff000a00f400785cd0736171c2ce9293010e06140f984e3003a000c0228b8908da2f9c5658aff14a63142022c005001e4a4c38382b30b8e173402380ff0cfe07cc64e803d218621ac07e8163222e0e6c342808709760614271869901ce011410a82471f5e1e4c7bc87a500ea05a48e3818d0886152409486ce81cf003c07f91070b65021e00780fb010e4a4c0734087801e03ec002813f03e603fc10080870242000c20180910277039419a4121810e07cc07f80d50bea003c10081f3021f00742504087801e081c07d80ef003e06fc07f81f3003a16a4043410982c216140ac4087821e310c435808681cf003c00f81bf000a04fc2e690ab0566038e11780af0081003e002800f01c604fc0f980e716ce17d45b540e781fe04240f98121001e0014071813f03c6001427180e7027603545c583a31f6104ee2a7836b079204ec5c740e797022dfc0738ad882770e8c7e1412182420852071c1f301fe003c0718b8116fe17b45c240e3824203fc084813b03e6003c071816b000a138c0dc85fb1715052e3308dbe828f29a42f68a6e827703fc0908523000904860f98121000a00f4007813b127a17b44a0413b800a00f449d8121800a00f408486c7001e03fc09080830276000c00f8005007a1b1c164808503e604e40a3908307c6476a0a3c8791b321b24680413b800a00f4093c0ff0da50486002803d1da2049c7c6812102760f4473d413b803e001401e8ed1024e042436380ff1f1a116c31a8ff90276354c6d58e29031206640d1413b800a00f409881d2824f000c1eb81219c4639f40988de8822b2e2423d820d0005042600781f3021206145cd4109830a2e4c2f68ba481cf121c00284e3003a167c1d185ed1f5e29bc665879281cb039c16f408f803a03942fd885e8047001400e801f027e05c2007c01d024e003c2fd9202801f07cc07f8109024e11b400180a5001e0484435801d011e)))) (q (q (ReplayFast.packedGroup 6 0x7e1d28030803303fc0f9800f003e3fe405c800b1102002c0f9800f003e010400c91570839007e00f80050016003c4d68035005204d40c280ff0016007c01b810702160b6a01bc01f030a03fc005863505b500ae0058134805300a400580ff005607cc23d886b13fa245a014c00b0cde00a4153403581fe07cc005800f03ce01b2016c01d005a18ac0f98a6e805b17c4016402f86e62e7450b86bd052d00b61b6862d0c5600b40f98b8e805b07cc5ce8fbb142d000e0868002805704040014023846e000a010c2410005006e11980028023246448e40098012002e02180028013000c03580a501fe071483d9037235600240f9818500161f8425a8011012602640dd80d904463c5a005c009024e002c32983b71101002e32980ff038a026494290b9071e0d941be4009800608140c280ff0016003c041801f206e15c416d81c50f1e12e425a800917be00441d880711ff23dcc017401782c625e40aa400f80d6000a005c00301fe07cc005806b03cd002e001806b001603fc72d400b803a002c00180ff00d6003c054821509f224e2007cd2507be3d4a005c0ff001611b43c3400b83e61282004c4b9096a3a1c0c78010800f11ac5814005840a000e0c280ff0016000c0048003001e002c114886f0d4200141968ec707090016005800f04520014001824b10de07cc00b904706560c948a38dd50b6219540798a8b1b8a001a00bc00b01e2444a002c00b000a0e7426784f68007003c002800303da0534005822911a61fac76388f28007003c0f980050042000c1c080e108f60a3c24080b508aa075c00b8023005600b400d88ea805b001400e8dbf1d0a217c4c28629027e05340288bfc805717ec00b40238016001400e801f007a013a00bc003001e07cc01180e1090202d4010800b000a005c5ad803d0349005e0f980e10902115405a80050946006c291400383e6000c00e8d228007000c00e801680434a4c11a81508037002c078822900ce134408e401788da232a007c005003a003c00f813f03e6005c00d8ff9210e402c11f80e11c3e000c0cc802308da0c44032401b83e6006c002800f027e008200bc1f300360014007813f002e008667b89cd07a2008423d80c719ea32cc92c8660802f0014007813f1ff2455c005802b03a242ac0ab80eb000a003c09f801f002e00d41048de7005a23aa01ac00f03e6008c002813f003e00742f6885e805b0e8c10a402b84720014007813f1ff2007414c80eb1ed1006e030801b006a4acc0f9803908f642742178c0080370f7c00784bb00160c34002801b09a6388c01580211cfa03244d38137100100ae0058e2309760c3400180cd1bd2021408b401b80c2003c0058ca9003607cc0158f13005a1f5c2bc402d83e60b342d58005001e04fc09c8e7d01d223541588de913a2000a015c01b03e6003c0058ca900c2001409f801f003a37a4452907b11aa036c4e6401b801e3c4400d802b07d63bfa015c0211cfa007c1db842f1bd200ec6c44021800a04fc818401b80c22732007c00b001e006c03080088037002c00780090036003c002800b01e207cc0108457036e3e540018635007a00740a6806702a600ac7f282f107ce0ccc11c8235005a4284218826c80570014007801b029a019c00580f103e6034c0108457036e3e54061803d0c0a0cc43f5880b06d20bc48948239193a0e641db83c7086a017402c4021836e030c7f180bc8037002c007801b0012003c002814d006e002c07881f3059a00f400e91070056089411c89d30cb6000c22c802105e20754208809480430014007800b01e207cc0a680370056089432d845902a6007482b88750662110c17a8203004100ae00580f10056091a01bc00b01e207cc1668369046a4244826872509ee22842d1401b801603c40f98005001e0c3400d8047029a0da411a815300d21c9427b803705ae168c2408df700062d9c413805101820ab406882c503420674714404780160024007401b8016003c00d8009001603c4002800f029a08e4015c72509ee0cb416b90468043064c477401b800a003c00d8d01029a209c07d401b805a0014007800b061a006c67f824519ce113c151802102920ca46598cf3019e068402982e90ede0aba010c1f3000a003c01e812f192a008467a81dd0c02002c67a81ab00aa113c186857919ee11ec1c484c70832046439787310f0220fc1fd8c6b20ee33e2010c1ab00aa0a8c227800b061a0edc67b84c702321cc441f82f318d610bc3e1401b805a002c07881f3000a003c01e812f029a019c0a980470036016c02b82f103aa428419882d503ba030401084771bca05140158e4f1e0e131c06791ce80af09e403b800f00d20014033814d001603c40f9805d00ae017c001847b20ee1e8c1e38875219e44a44e2405f88be017400580f1223a017c198845d081244a202bc00b006e1c9419680570c3611dc8b28377034e000c19c8ee1079a3b8a02ec00b01e223341998c270659016e02380598526006e03b800f00d200140a98067029a0c6c813801b001e00140a98067003a142c404808a8037002c078805903be208c2ab82f11012006c1354059801603c439284f7065a0b5c7744047801e01a4002815300ce053401681f3007a011c13c827d00b2000c031807b00d2019c002814d001603c402e405983e611ec0cc805a808f003c01680590532) (ReplayFast.packedGroup 5 0x6a010c12f004243d200dc47b17650026001801d030a001400a8383004e03fc012801f002604bc80f8099003600240cc402594ce04bc0e28dc1004706cc4ca401f81fe008c1638005003a000c0c28015004e299c00f80a50b62178c3128a6f14e6291c34d846d0fb5007e00e800314d6000c009801d1f76051a004c009027207e40048a6a802b004c0c28179000a0054168873f0d0e101200ac0ff002607540108eef0092099c0c28179000a005400f81431516027c1c7916508c1007e777826702f20014044892104b2096c30a9090802b04bc35e8045010600aa009c10f002600742fd8ce48027007400c8003030a043c10a885914e6140407f8a6708da00fc062847b11aa060c07d80070bea29aa003c13d011a1f8c07c842903f5000e07f80070006004c00a800515c20064002821509fa0d9c3b38acf003e00941b981750d0e24142fd8ada804b006410a917901f6046c026846d1fea498454087b6803f006410a84fd057226bc2358ad0802b000c17e80051345004e001800515b1000e0018007825e03fc0c28ba5171211b417e8d971a3e0004089847a8007006410a80030ebe1e4c3da8501003208548f180fb01fe22740f5836f025e0bf418691f524ca046c1d18007004a00542a4816f1fea004a00ac11b003d004e22389b90f0e471c1498299140e0052003c01905fa012a001c0ff006a0bf409780370006399c250850b01da006410a846d135d000e00c8215006e219407d8367006a3de434d830d05fa04bc00188ef2446177c00982b9000e26ba009c11b0016004c2a4816f19d61b2c8e38b0f0c4a00240b28666803f002c00940038032085401b886501f60db41b780351ef20bf41718185000600c404b8019198e3de434d82151fb61b2c1b98625003e00b40178b970012057c03880930072226c30186fa803f006410a8a3519d62e54004865302be2e34038809300720ae400f8b46807305540ca40318f923de469189bf0c5228d42a4854d019637fc46789bd0ca6480a001c01906de1a6c10a82fd1f76000c69189bb01ae1b2c36680bb06e626c447c83f5017d000e0018267028600c40ff8a8b013e07940bb4031861a00c201bc01906ce00d47bc869b042a0bf40c28b85112a231c3c38b0b006e2e0c7dd841716fe2d041d285ed24ca2e043ce88310eca189444e86cd03d60dcc0b9403780320d9c58582fd0f0e231c3e48f790d3608548b78373006e07ac100889d16fe1d8c547879b04a247d404040378f0e1f243d2803704a23e24547859d0b8e2dfa01bc019042a42bc040836110562d0201ac0190a020852018c1d5103605ca009c0ef0f8a004a014c1030429)) (q (ReplayFast.packedGroup 3 0x40c281c1042a29bc539800308da17d42fd869b01f600345358a691a6211ec00388d4801300145234003978204c48be400181fe00740018a6f030a000c00e800914da299c0058013002a008c09781c51a3e18a46e5846d24da000200ac01d14ce001400f84fd004e29b4097801501da26ac00d8aca803f006410a401b825e001400e802701da29b400a8a6708da00645338587018a1edc4938a8c802b006453381af006629bc53983e70032085453390ad00e6297a005c005030a002c001801d14ce0b9453f80008017006400580a91be9002600c8003030a007400280131f7600541c18027003e03fc0048021076e) (q (ReplayFast.packedGroup 2 0x24ea001c9410003007400c800300520002001ca6f0032001c07f8a67030a000c002801f09fa009c097800101be11b45398017001a079c0c94007803203fc53381850006001400f84fd025e000406f8027035e0f9c5398a670a9a29bc23681b91d9e0b0c1cd83a30fc629a2001c0ff003202a45338009061a) (ReplayFast.packedGroup 1 0x3e6003c00180011282001432985f512790016000801d0021000e00080030bf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33005 : (runProg 6 (evenMask 217) (s33005,get4 s33005 0) p33005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h52 h64 h74 h79 h84 h96 h99 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s33005 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),Z5218,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1900,Z5805,Z1900,Z1900⟩,⟨Z2719,(R (R Z7157 u74 74) u99 99),Z2719,Z2719⟩⟩,⟨⟨Z268,Z4400,Z268,Z268⟩,⟨(R u30 Z1081 30),Z5375,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2081 u100 100),(R (R Z6738 u28 28) u74 74),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7449 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,Z4691,Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),Z5508,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2257 36),(R Z6847 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z653,Z4898,Z653,Z653⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5633 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6981,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z945 84),Z5261,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5835,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7249 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4452 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),Z5392,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2131,Z6764,Z2131,Z2131⟩,⟨(R u57 Z3034 57),(R Z7502 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z529,Z4793,Z529,Z529⟩,⟨Z1374,Z5559,Z1374,Z1374⟩,⟨(R Z2289 u100 100),Z6869,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3386,(R Z7763 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),Z4947,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1724 36),(R (R Z5649 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2512 57),Z7022,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z5308,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1986 7),Z5857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2859,Z7287,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z335 7),Z4554,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),Z5410,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,Z6790,Z2198,Z2198⟩,⟨Z3107,(R Z7596 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z561,(R (R Z4835 u32 32) u96 96),Z561,Z561⟩,⟨(R u84 Z1429 84),(R (R Z5601 u32 32) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6894 u74 74) u99 99),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,(R Z7797 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4988 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R Z1764 u100 100),Z5757,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7073 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3776⟩⟩,⟨⟨⟨Z141,Z4282,Z141,Z141⟩,⟨Z1053,(R (R Z5342 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u36 Z2035 36),Z6716,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u52 Z2884 52),(R Z7379 u99 99),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z367 71),Z4626,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R (R Z5440 u32 32) u96 96),Z1235,Z1235⟩,⟨(R Z2241 u99 99),(R Z6822 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3256,(R Z7689 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R Z598 u74 74),Z4869,(R Z598 u74 74),(R Z598 u74 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5617 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2433,Z6926,Z2433,Z2433⟩,⟨Z3566,Z7837,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z851 65),Z5040,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),Z5784,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7121 u74 74) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3885,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z907,(R (R Z5237 u32 32) u96 96),Z907,Z907⟩,⟨Z1909,Z5814,Z1909,Z1909⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7192 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z285,(R (R Z4432 u32 32) u96 96),Z285,Z285⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z6743 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7456,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z462,(R (R Z4738 u32 32) u96 96),Z462,Z462⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R Z5513 u32 32) u96 96),(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨Z2261,Z6852,Z2261,Z2261⟩,⟨Z3351,(R Z7747 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z663,Z4921,Z663,Z663⟩,⟨(R u1 Z1663 1),(R (R Z5637 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,(R (R Z6994 u28 28) u99 99),Z2485,Z2485⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4028,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),Z5275,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1951,Z5843,Z1951,Z1951⟩,⟨Z2827,(R Z7254 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4460 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5396,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6774,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3048 121),(R Z7526 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z543,Z4798,Z543,Z543⟩,⟨Z1384,Z5568,Z1384,Z1384⟩,⟨(R Z2293 u100 100),Z6878,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3413,Z7771,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4953 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨(R u121 Z2535 121),(R Z7038 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4204 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5317,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5861,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,Z7299,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),Z4587,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1198,Z5415,Z1198,Z1198⟩,⟨Z2209,Z6798,Z2209,Z2209⟩,⟨Z3231,(R Z7613 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z579,Z4852,Z579,Z579⟩,⟨Z1436,(R (R Z5605 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2401,(R Z6898 u74 74),Z2401,Z2401⟩,⟨Z3501,(R Z7802 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5009,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u36 Z1773 36),Z5767,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7078 u74 74),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3801⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4292,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1060,(R (R Z5346 u32 32) u96 96),Z1060,Z1060⟩,⟨(R u36 Z2042 36),Z6720,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7413 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z386,Z4650,Z386,Z386⟩,⟨(R u121 Z1265 121),Z5480,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2245,Z6831,Z2245,Z2245⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7698 u99 99),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5621 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2444,Z6938,Z2444,Z2444⟩,Z3575⟩,⟨⟨Z859,Z5045,Z859,Z859⟩,⟨(R u36 Z1833 36),Z5788,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R (R Z7130 u28 28) u74 74) u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3963,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R (R Z5241 u32 32) u96 96),Z915,Z915⟩,⟨Z1920,Z5818,Z1920,Z1920⟩,⟨(R Z2745 u61 61),Z7203,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z289,(R (R Z4441 u32 32) u96 96),Z289,Z289⟩,⟨(R Z1123 u94 94),Z5383,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2115 121),Z6749,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z7468 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z503,Z4746,Z503,Z503⟩,⟨Z1355,(R (R Z5517 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2272,Z6858,Z2272,Z2272⟩,⟨Z3372,(R (R Z7751 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4936,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z6998 u28 28),Z2489,Z2489⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4046,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z997 84),Z5286,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5847,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2849,Z7261,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4466 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1158 71),Z5401,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,Z6782,Z2164,Z2164⟩,⟨(R u121 Z3058 121),(R Z7578 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,Z4824,Z547,Z547⟩,⟨Z1390,Z5574,Z1390,Z1390⟩,⟨Z2310,(R Z6886 u74 74),Z2310,Z2310⟩,⟨Z3425,(R Z7778 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z765,(R (R Z4980 u32 32) u96 96),Z765,Z765⟩,⟨Z1756,Z5736,Z1756,Z1756⟩,⟨(R u121 Z2544 121),(R Z7049 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩⟩,⟨⟨⟨Z88,Z4244,Z88,Z88⟩,⟨Z1023,Z5321,Z1023,Z1023⟩,⟨(R u71 Z2007 71),Z5867,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2869,(R (R Z7355 u28 28) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z343 7),Z4600,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1209 84),(R (R Z5432 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2221,Z6802,Z2221,Z2221⟩,⟨(R (R Z3235 u61 61) u64 64),Z7631,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z589,Z4859,Z589,Z589⟩,⟨Z1461,(R (R Z5609 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2409,Z6906,Z2409,Z2409⟩,⟨Z3517,(R Z7819 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z5018,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5776,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 Z2616 52),(R Z7090 u74 74),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4306,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,(R (R Z5350 u32 32) u96 96),Z1072,Z1072⟩,⟨Z2058,Z6725,Z2058,Z2058⟩,⟨(R u128 Z2924 128),Z7435,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4663,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z5491,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2249,Z6835,Z2249,Z2249⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7729,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨Z635,Z4886,Z635,Z635⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5625 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2452 u79 79),(R Z6964 u99 99),(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3613⟩,⟨⟨(R Z887 u20 20),(R (R Z5195 u32 32) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5793,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R (R Z7136 u28 28) u74 74),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R (R Z5245 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨Z2764,(R Z7220 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z293,(R (R Z4447 u32 32) u96 96),Z293,Z293⟩,⟨(R (R Z1128 u94 94) u118 118),Z5388,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),(R Z6757 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3030 57),Z7474,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z518,(R (R Z4771 u32 32) u96 96),Z518,Z518⟩,⟨(R Z1364 u28 28),Z5535,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,(R Z6864 u99 99),Z2280,Z2280⟩,⟨Z3380,(R Z7756 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4943,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R Z1706 u99 99),(R (R Z5645 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u128 Z2499 128),(R Z7017 u99 99),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4071 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5301,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5853,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2855,(R Z7274 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),Z4526,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5405,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),(R Z6786 u99 99),(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨Z3071,(R Z7591 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z553,(R (R Z4831 u32 32) u96 96),Z553,Z553⟩,⟨(R u84 Z1422 84),Z5584,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6890 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,Z7788,Z3441,Z3441⟩⟩,⟨⟨Z780,(R (R Z4984 u32 32) u96 96),Z780,Z780⟩,⟨(R Z1760 u100 100),Z5751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2551 121),(R Z7060 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4264 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,Z5334,Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z5872,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2875,(R Z7361 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z363 71),Z4618,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R (R Z5436 u32 32) u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2237 u99 99),Z6812,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u128 Z3246 128),(R Z7648 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R Z593 u74 74),Z4865,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨Z1487,(R (R Z5613 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2426,(R Z6922 u28 28),Z2426,Z2426⟩,⟨Z3546,(R Z7829 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z843 65),Z5023,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),Z5780,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2625,(R Z7103 u74 74),Z2625,Z2625⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4350,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5370,Z1076,Z1076⟩,⟨Z2072,(R Z6731 u74 74),Z2072,Z2072⟩,⟨(R u57 Z2941 57),(R Z7444 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4674,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5500,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2253 36),(R Z6842 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3321,(R Z7737 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z649 u79 79),Z4891,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1590,(R (R Z5629 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2461,(R Z6975 u99 99),Z2461,Z2461⟩,Z3647⟩,⟨⟨Z897,(R (R Z5209 u32 32) u96 96),Z897,Z897⟩,⟨Z1893,Z5799,Z1893,Z1893⟩,⟨(R u52 Z2677 52),(R (R Z7152 u74 74) u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R (R Z5222 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,Z5806,Z1902,Z1902⟩,⟨Z2731,(R Z7163 u74 74),Z2731,Z2731⟩⟩,⟨⟨Z269,Z4412,Z269,Z269⟩,⟨Z1082,Z5376,Z1082,Z1082⟩,⟨(R Z2082 u100 100),(R Z6740 u74 74),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7450 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z456,Z4692,Z456,Z456⟩,⟨Z1316,(R (R Z5510 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2258,Z6848,Z2258,Z2258⟩,⟨Z3337,(R Z7743 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z654,Z4899,Z654,Z654⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5634 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6985 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z947 84),Z5265,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5836,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),(R (R Z7250 u28 28) u99 99),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4455 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5393,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z6769 u28 28),Z2136,Z2136⟩,⟨(R u121 Z3045 121),(R Z7505 u99 99),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z535,Z4794,Z535,Z535⟩,⟨Z1375,Z5564,Z1375,Z1375⟩,⟨(R Z2290 u100 100),Z6870,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3388,(R Z7765 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),Z4949,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1726 36),(R (R Z5650 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2515 57),Z7024,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z5310,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1987 7),Z5858,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2860,Z7295,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5412,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,Z6792,Z2202,Z2202⟩,⟨(R u128 Z3116 128),(R Z7598 u99 99),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z564,(R (R Z4836 u32 32) u96 96),Z564,Z564⟩,⟨Z1430,(R (R Z5602 u32 32) u96 96),Z1430,Z1430⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6895 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,(R Z7798 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u79 79),(R (R Z4989 u32 32) u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u36 Z1767 36),Z5759,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2596,(R Z7074 u74 74),Z2596,Z2596⟩,Z3778⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4284,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1054,(R (R Z5343 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u36 Z2036 36),Z6717,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u52 Z2885 52),Z7389,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4635,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5441 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6823,Z2242,Z2242⟩,⟨Z3257,(R (R Z7690 u28 28) u99 99),Z3257,Z3257⟩⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5618 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2438,Z6934,Z2438,Z2438⟩,⟨Z3569,Z7843,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z853 65),Z5041,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5785,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R Z2661 u116 116),(R Z7123 u74 74),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R Z5238 u32 32) u96 96),Z908,Z908⟩,⟨Z1911,Z5815,Z1911,Z1911⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7195 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z286,(R (R Z4434 u32 32) u96 96),Z286,Z286⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z6744 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7457,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z463,Z4742,Z463,Z463⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R Z5514 u32 32) u96 96),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u36 Z2262 36),Z6853,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3352,(R (R Z7748 u28 28) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4924 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1666 1),(R (R Z5638 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u128 Z2486 128),(R Z6995 u28 28),(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5277,Z958,Z958⟩,⟨Z1954,Z5844,Z1954,Z1954⟩,⟨Z2830,(R Z7256 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4462 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6775,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z3055 121),(R Z7527 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4800 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1386,Z5569,Z1386,Z1386⟩,⟨(R Z2294 u100 100),Z6880,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3415,Z7772,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4966 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z5718,Z1744,Z1744⟩,⟨(R u121 Z2538 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5318,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5862,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2865,(R Z7300 u99 99),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z340 7),Z4590,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5416,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2210,(R Z6799 u99 99),Z2210,Z2210⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7614 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4853,Z580,Z580⟩,⟨(R u84 Z1440 84),(R (R Z5606 u32 32) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2402,(R Z6900 u74 74),Z2402,Z2402⟩,⟨Z3503,Z7804,Z3503,Z3503⟩⟩,⟨⟨Z811,Z5010,Z811,Z811⟩,⟨Z1791,Z5768,Z1791,Z1791⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7081 u74 74),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3803⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4298,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1064,(R (R Z5347 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2044,(R Z6721 u28 28),Z2044,Z2044⟩,⟨(R u128 Z2912 128),(R Z7416 u99 99),(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z387,Z4654,Z387,Z387⟩,⟨(R u121 Z1268 121),Z5486,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2246,(R Z6832 u99 99),Z2246,Z2246⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7713 u99 99),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨Z625,Z4881,Z625,Z625⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5622 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2449 u79 79),(R Z6939 u99 99),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3579⟩,⟨⟨Z864,Z5046,Z864,Z864⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5789,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R Z2665 u99 99),(R (R Z7132 u28 28) u74 74),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R (R Z5242 u32 32) u96 96),Z917,Z917⟩,⟨Z1921,Z5820,Z1921,Z1921⟩,⟨Z2757,Z7204,Z2757,Z2757⟩⟩,⟨⟨Z290,(R (R Z4443 u32 32) u96 96),Z290,Z290⟩,⟨(R (R Z1124 u94 94) u118 118),Z5384,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2117 121),Z6751,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z7469 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,Z4748,Z514,Z514⟩,⟨Z1358,(R (R Z5518 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2274,Z6859,Z2274,Z2274⟩,⟨Z3373,(R (R Z7753 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4937,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5642 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u128 Z2490 128),Z7003,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),Z5289,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1973 u118 118),Z5850,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2850,Z7262,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4467 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),Z5402,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6783 u28 28),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3059 121),(R Z7588 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,(R (R Z4828 u32 32) u96 96),Z548,Z548⟩,⟨Z1391,Z5575,Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6887 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,(R Z7779 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z771,(R (R Z4981 u32 32) u96 96),Z771,Z771⟩,⟨Z1757,Z5737,Z1757,Z1757⟩,⟨(R u121 Z2547 121),(R Z7056 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,Z5323,Z1027,Z1027⟩,⟨(R u71 Z2012 71),Z5868,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2872,(R Z7357 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z344 7),Z4602,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,(R (R Z5433 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2222,(R Z6808 u28 28),Z2222,Z2222⟩,⟨(R u128 Z3243 128),(R Z7633 u28 28),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z590,Z4861,Z590,Z590⟩,⟨(R Z1473 u61 61),(R (R Z5610 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2411,(R Z6907 u28 28),Z2411,Z2411⟩,⟨Z3519,(R Z7823 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),Z5019,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1822 36),Z5777,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2619 52),(R (R Z7097 u28 28) u74 74),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4330,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R (R Z5351 u32 32) u96 96),Z1073,Z1073⟩,⟨Z2059,Z6726,Z2059,Z2059⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7437 u99 99),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z4666,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5495,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2250 36),(R Z6839 u28 28),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u128 (R Z3315 u96 96) 128),(R Z7733 u28 28),(R u128 (R Z3315 u96 96) 128),(R u128 (R Z3315 u96 96) 128)⟩⟩,⟨⟨Z644,Z4887,Z644,Z644⟩,⟨Z1553,(R (R Z5626 u32 32) u96 96),Z1553,Z1553⟩,⟨(R Z2453 u79 79),Z6968,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3620⟩,⟨⟨(R u84 Z891 84),Z5201,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5794,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2671 52),(R Z7140 u74 74),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R (R Z5246 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5827,Z1925,Z1925⟩,⟨(R (R Z2766 u118 118) u125 125),Z7227,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z294,(R (R Z4448 u32 32) u96 96),Z294,Z294⟩,⟨Z1129,Z5389,Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3031 57),Z7480,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z519,Z4782,Z519,Z519⟩,⟨(R Z1366 u28 28),Z5544,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2281,(R Z6865 u99 99),Z2281,Z2281⟩,⟨Z3382,(R Z7759 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),Z4944,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R (R Z5646 u32 32) u96 96),Z1712,Z1712⟩,⟨(R u128 Z2500 128),(R Z7018 u99 99),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4072 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5304,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨Z2856,(R Z7275 u99 99),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z332 71),Z4527,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),Z5406,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2189,Z6787,Z2189,Z2189⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7592 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4832 u32 32) u96 96),Z555,Z555⟩,⟨Z1423,(R (R Z5598 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2332,(R (R Z6891 u28 28) u74 74),Z2332,Z2332⟩,⟨Z3443,Z7790,Z3443,Z3443⟩⟩,⟨⟨Z795,(R (R Z4985 u32 32) u96 96),Z795,Z795⟩,⟨(R Z1761 u100 100),Z5752,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2556,(R (R Z7061 u74 74) u99 99),Z2556,Z2556⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4270,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5335,Z1046,Z1046⟩,⟨(R u71 Z2023 71),(R Z6713 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2876,(R Z7370 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z364 71),Z4619,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R (R Z5437 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2238,Z6813,Z2238,Z2238⟩,⟨(R u128 Z3247 128),(R Z7649 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R Z594 u74 74),Z4866,(R Z594 u74 74),(R Z594 u74 74)⟩,⟨Z1490,(R (R Z5614 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2428,Z6923,Z2428,Z2428⟩,⟨Z3547,(R Z7831 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z845 65),Z5029,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5781,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨Z2632,(R Z7107 u74 74),Z2632,Z2632⟩,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4369 u32 32) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5371,Z1077,Z1077⟩,⟨(R Z2077 u100 100),(R Z6732 u74 74),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2945 57),(R Z7445 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4676,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5502,Z1282,Z1282⟩,⟨Z2254,(R Z6843 u28 28),Z2254,Z2254⟩,⟨Z3323,(R Z7738 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z650,Z4892,Z650,Z650⟩,⟨Z1592,(R (R Z5630 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2463,Z6976,Z2463,Z2463⟩,Z3649⟩,⟨⟨Z899,Z5214,Z899,Z899⟩,⟨Z1894,Z5800,Z1894,Z1894⟩,⟨(R u52 (R u36 Z2678 36) 52),(R (R Z7153 u74 74) u99 99),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z905 84),Z5230,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1903,Z5808,Z1903,Z1903⟩,⟨Z2732,(R Z7164 u74 74),Z2732,Z2732⟩⟩,⟨⟨Z270,(R (R Z4427 u32 32) u96 96),Z270,Z270⟩,⟨Z1088,Z5377,Z1088,Z1088⟩,⟨Z2083,(R (R Z6741 u74 74) u99 99),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7452 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z5511 u32 32) u96 96),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u36 Z2259 36),(R Z6849 u99 99),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3339,(R Z7744 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z657,Z4901,Z657,Z657⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5635 u32 32) u96 96),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2479 u64 64),(R Z6992 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z5266,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5837,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2825,(R Z7252 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4456 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),Z5394,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,(R Z6772 u99 99),Z2145,Z2145⟩,⟨(R u121 Z3046 121),(R Z7512 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u79 79),Z4796,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1379,Z5566,Z1379,Z1379⟩,⟨Z2291,Z6874,Z2291,Z2291⟩,⟨Z3390,(R Z7767 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,(R (R Z5651 u32 32) u96 96),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7026,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4202 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1017 84),Z5312,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1990 7),Z5859,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2862,(R Z7297 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z337 7),Z4570,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5413,Z1177,Z1177⟩,⟨Z2204,Z6794,Z2204,Z2204⟩,⟨(R (R Z3121 u116 116) u122 122),Z7604,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z577,(R (R Z4837 u32 32) u96 96),Z577,Z577⟩,⟨(R u84 Z1434 84),(R (R Z5603 u32 32) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6896 u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3489,(R Z7799 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4990 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u36 Z1770 36),Z5760,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7075 u74 74) u99 99),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4286,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1056,(R (R Z5344 u32 32) u96 96),Z1056,Z1056⟩,⟨Z2038,Z6718,Z2038,Z2038⟩,⟨Z2888,(R Z7401 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z369 71),Z4642,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),(R (R Z5442 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2243,Z6824,Z2243,Z2243⟩,⟨(R Z3263 u125 125),(R Z7692 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z609,Z4874,Z609,Z609⟩,⟨(R Z1499 u125 125),(R (R Z5619 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2439,(R Z6936 u28 28),Z2439,Z2439⟩,⟨Z3570,Z7845,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),Z5042,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1831 36),Z5786,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7128 u28 28) u74 74),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3939,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5239 u32 32) u96 96),Z909,Z909⟩,⟨Z1914,Z5816,Z1914,Z1914⟩,⟨(R (R Z2743 u54 54) u61 61),Z7197,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R (R Z4437 u32 32) u96 96),Z287,Z287⟩,⟨Z1108,Z5381,Z1108,Z1108⟩,⟨(R u57 Z2097 57),(R Z6745 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,Z7458,Z3018,Z3018⟩⟩,⟨⟨Z493,Z4744,Z493,Z493⟩,⟨Z1341,(R (R Z5515 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2269,(R Z6856 u99 99),Z2269,Z2269⟩,⟨Z3353,(R (R Z7749 u28 28) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u30 Z669 30),Z4928,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1672 1),(R (R Z5639 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,(R Z6996 u28 28),Z2487,Z2487⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5279,Z961,Z961⟩,⟨Z1957,Z5845,Z1957,Z1957⟩,⟨Z2836,(R Z7258 u99 99),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4463 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),Z5399,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6780,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z3056 121),(R Z7547 u99 99),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4813 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨Z2295,(R Z6884 u74 74),Z2295,Z2295⟩,⟨Z3422,Z7775,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z725 7),Z4974,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z5723,Z1746,Z1746⟩,⟨(R u121 Z2541 121),(R (R Z7046 u74 74) u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5319,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1996 7),Z5864,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,(R Z7322 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z341 7),Z4594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z5417,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2212,Z6800,Z2212,Z2212⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7615 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z581,Z4856,Z581,Z581⟩,⟨(R Z1443 u96 96),(R (R Z5607 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2404,Z6903,Z2404,Z2404⟩,⟨Z3505,Z7808,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1819 36),Z5772,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7083 u74 74),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3805⟩⟩,⟨⟨⟨Z194,Z4300,Z194,Z194⟩,⟨Z1067,(R (R Z5348 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u36 Z2047 36),Z6723,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u128 Z2913 128),Z7425,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4659,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5488,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2247 36),Z6833,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7714 u99 99),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨Z631,Z4882,Z631,Z631⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5623 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R Z2450 u79 79),(R Z6952 u99 99),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3591⟩,⟨⟨Z882,Z5048,Z882,Z882⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5790,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2667 52),(R (R Z7133 u28 28) u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3986,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R Z5243 u32 32) u96 96),Z928,Z928⟩,⟨Z1922,Z5821,Z1922,Z1922⟩,⟨Z2758,(R Z7205 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z291,(R (R Z4444 u32 32) u96 96),Z291,Z291⟩,⟨(R (R Z1126 u94 94) u118 118),Z5386,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z7470 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,Z4749,Z515,Z515⟩,⟨(R Z1362 u28 28),(R (R Z5519 u32 32) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2275,Z6860,Z2275,Z2275⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4939 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5643 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u128 Z2497 128),(R Z7009 u99 99),(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z999 84),Z5290,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5851,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2852,(R Z7265 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),Z4518,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),Z5403,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z6784,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z3060 121),(R Z7589 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z550,(R (R Z4829 u32 32) u96 96),Z550,Z550⟩,⟨Z1392,Z5578,Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6888 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,(R Z7781 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z776,(R (R Z4982 u32 32) u96 96),Z776,Z776⟩,⟨Z1758,Z5741,Z1758,Z1758⟩,⟨(R u121 Z2548 121),(R (R Z7058 u28 28) u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4262 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1030,(R (R Z5327 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u71 Z2013 71),Z5869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2873,(R Z7358 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z361 71),Z4607,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1215 84),(R (R Z5434 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2234,Z6810,Z2234,Z2234⟩,⟨(R u128 Z3244 128),(R Z7636 u99 99),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z591,Z4862,Z591,Z591⟩,⟨Z1484,(R (R Z5611 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2413,(R Z6910 u99 99),Z2413,Z2413⟩,⟨Z3521,(R Z7824 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),Z5020,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1823 36),Z5778,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2620 52),(R (R Z7100 u74 74) u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4334,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z5363,Z1074,Z1074⟩,⟨Z2070,Z6727,Z2070,Z2070⟩,⟨(R u57 Z2939 57),Z7439,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4670,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5496,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2251 36),(R Z6840 u28 28),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3317,(R (R Z7734 u28 28) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R Z646 u79 79),Z4888,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1566,(R (R Z5627 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u84 Z892 84),Z5202,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,Z5796,Z1871,Z1871⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7141 u74 74),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4006,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),Z5259,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z5829,Z1928,Z1928⟩,⟨(R (R Z2767 u118 118) u125 125),Z7229,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z295,(R (R Z4450 u32 32) u96 96),Z295,Z295⟩,⟨(R u7 Z1132 7),Z5390,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z6760,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3032 57),Z7482,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z522,(R (R Z4786 u32 32) u96 96),Z522,Z522⟩,⟨Z1372,Z5549,Z1372,Z1372⟩,⟨Z2284,(R Z6866 u99 99),Z2284,Z2284⟩,⟨Z3384,(R Z7760 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),Z4945,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1713 36),(R (R Z5647 u32 32) u96 96),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2507,(R Z7019 u99 99),Z2507,Z2507⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1007 84),Z5305,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1981 7),Z5855,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2857,Z7283,Z2857,Z2857⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4539,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1171 71),Z5407,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2194,Z6788,Z2194,Z2194⟩,⟨(R u128 Z3103 128),(R Z7593 u28 28),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z557,(R (R Z4833 u32 32) u96 96),Z557,Z557⟩,⟨Z1424,(R (R Z5599 u32 32) u96 96),Z1424,Z1424⟩,⟨Z2336,(R Z6892 u74 74),Z2336,Z2336⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩,⟨⟨Z797,(R (R Z4986 u32 32) u96 96),Z797,Z797⟩,⟨(R Z1762 u100 100),Z5753,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2560,(R Z7070 u74 74),Z2560,Z2560⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4272,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,Z5338,Z1050,Z1050⟩,⟨(R Z2024 u99 99),Z6714,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2877,Z7373,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z365 71),Z4622,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),(R (R Z5438 u32 32) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2239 u99 99),Z6814,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3254,(R Z7651 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z595 u74 74),Z4867,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5615 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2429,Z6924,Z2429,Z2429⟩,⟨Z3550,Z7833,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),Z5031,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),Z5782,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2652,(R Z7109 u74 74),Z2652,Z2652⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4371 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1078 30),Z5373,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2078 u100 100),(R Z6733 u74 74),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7446 u28 28) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z436 u74 74),Z4684,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1288,Z5503,Z1288,Z1288⟩,⟨Z2255,(R Z6844 u28 28),Z2255,Z2255⟩,⟨Z3325,(R Z7740 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z651 u79 79),Z4895,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1594,(R (R Z5631 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2472,Z6978,Z2472,Z2472⟩,Z3651⟩,⟨⟨(R u84 Z901 84),Z5215,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1898,Z5803,Z1898,Z1898⟩,⟨(R u52 (R u36 Z2680 36) 52),(R (R Z7154 u74 74) u99 99),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z906 84),(R (R Z5236 u32 32) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1905,Z5810,Z1905,Z1905⟩,⟨Z2735,(R Z7178 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z272,(R (R Z4430 u32 32) u96 96),Z272,Z272⟩,⟨(R u30 Z1090 30),Z5378,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2086 57),(R Z6742 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7454 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z461,Z4727,Z461,Z461⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R Z5512 u32 32) u96 96),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u36 Z2260 36),Z6851,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3341,(R Z7745 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u30 Z658 30),Z4903,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5636 u32 32) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6993 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4026,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z950 84),Z5270,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5842,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2826,(R Z7253 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),Z5395,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6773,Z2151,Z2151⟩,⟨(R u121 Z3047 121),(R Z7515 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z541 u79 79),Z4797,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1381,Z5567,Z1381,Z1381⟩,⟨(R Z2292 u100 100),Z6875,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3412,(R Z7769 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),Z4951,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,(R (R Z5652 u32 32) u96 96),Z1731,Z1731⟩,⟨(R u57 Z2525 57),Z7035,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4203 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5314 u32 32) u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1992 7),Z5860,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7298,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),Z4582,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5414,Z1182,Z1182⟩,⟨Z2207,Z6795,Z2207,Z2207⟩,⟨Z3211,(R Z7605 u99 99),Z3211,Z3211⟩⟩,⟨⟨Z578,Z4849,Z578,Z578⟩,⟨(R u84 Z1435 84),(R (R Z5604 u32 32) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6897 u74 74),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3500,(R Z7800 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5005,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u36 Z1771 36),Z5761,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7077 u74 74),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3782⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4288,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1058,(R (R Z5345 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u36 Z2041 36),Z6719,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u52 Z2897 52),(R Z7404 u99 99),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4647,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5479,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2244 36),(R Z6829 u28 28),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R Z7693 u28 28),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨Z620,Z4875,Z620,Z620⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5620 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2441,Z6937,Z2441,Z2441⟩,Z3572⟩,⟨⟨(R u65 Z856 65),Z5044,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5787,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7129 u28 28) u74 74),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R (R Z5240 u32 32) u96 96),Z910,Z910⟩,⟨Z1919,Z5817,Z1919,Z1919⟩,⟨(R (R Z2744 u54 54) u61 61),Z7198,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R (R Z4439 u32 32) u96 96),Z288,Z288⟩,⟨Z1114,Z5382,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z6747 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3019 57),(R Z7461 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z496,Z4745,Z496,Z496⟩,⟨Z1353,(R (R Z5516 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2271,Z6857,Z2271,Z2271⟩,⟨Z3357,(R (R Z7750 u28 28) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z680,Z4932,Z680,Z680⟩,⟨(R u65 Z1692 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u128 Z2488 128),(R Z6997 u28 28),(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4042,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,Z5285,Z969,Z969⟩,⟨Z1963,Z5846,Z1963,Z1963⟩,⟨Z2848,Z7260,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4464 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),Z5400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6781,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z3057 121),(R Z7568 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z546,Z4819,Z546,Z546⟩,⟨Z1389,Z5571,Z1389,Z1389⟩,⟨Z2308,(R Z6885 u74 74),Z2308,Z2308⟩,⟨Z3424,(R Z7777 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z758,Z4977,Z758,Z758⟩,⟨Z1755,Z5725,Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z7048 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4242,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5320,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2868,(R Z7354 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z342 7),Z4598,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5418 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨(R (R Z3234 u61 61) u64 64),Z7627,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z582,Z4857,Z582,Z582⟩,⟨Z1447,(R (R Z5608 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2407,Z6905,Z2407,Z2407⟩,⟨Z3506,Z7812,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1820 36),Z5773,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2613,(R Z7084 u74 74),Z2613,Z2613⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4304,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5349 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u36 Z2048 36),(R Z6724 u99 99),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2914,(R Z7427 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),Z4662,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5489,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z6834,Z2248,Z2248⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7723,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨Z632,Z4883,Z632,Z632⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5624 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2451 u79 79),(R Z6961 u28 28),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3611⟩,⟨⟨(R Z885 u20 20),Z5054,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1836 36),Z5791,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2668 52),(R (R Z7134 u28 28) u74 74),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3988,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R Z5244 u32 32) u96 96),Z932,Z932⟩,⟨Z1923,Z5825,Z1923,Z1923⟩,⟨Z2761,(R Z7217 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z292,(R (R Z4446 u32 32) u96 96),Z292,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),Z5387,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),Z6756,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3029 57),(R Z7471 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z517,Z4750,Z517,Z517⟩,⟨(R Z1363 u28 28),(R (R Z5520 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2278,(R Z6863 u99 99),Z2278,Z2278⟩,⟨Z3376,(R Z7755 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4941,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),(R (R Z5644 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2498,(R Z7016 u99 99),Z2498,Z2498⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4070 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),Z5296,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5852,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2854,(R Z7273 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),Z4523,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5404,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z6785,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨Z3069,(R (R Z7590 u28 28) u99 99),Z3069,Z3069⟩⟩,⟨⟨Z551,(R (R Z4830 u32 32) u96 96),Z551,Z551⟩,⟨Z1393,Z5579,Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6889 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3430,Z7787,Z3430,Z3430⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4983 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1759 u100 100),Z5750,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2550 121),(R Z7059 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4263 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z5333,Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5871,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,(R Z7359 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z362 71),Z4614,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),(R (R Z5435 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2236 u99 99),(R Z6811 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u128 Z3245 128),(R Z7647 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z592,Z4863,Z592,Z592⟩,⟨Z1485,(R (R Z5612 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2423,Z6920,Z2423,Z2423⟩,⟨Z3545,(R Z7827 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z840 65),Z5022,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5779,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2623 52),(R Z7102 u74 74),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z5366,Z1075,Z1075⟩,⟨Z2071,Z6728,Z2071,Z2071⟩,⟨(R u57 Z2940 57),Z7443,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4671,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5498,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2252,(R (R Z6841 u28 28) u99 99),Z2252,Z2252⟩,⟨Z3319,(R Z7736 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z647 u79 79),Z4890,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R Z1578 u32 32),(R (R Z5628 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2459,Z6973,Z2459,Z2459⟩,Z3645⟩,⟨⟨(R u84 Z894 84),Z5203,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,Z5797,Z1879,Z1879⟩,⟨(R u52 (R u36 Z2674 36) 52),(R (R Z7145 u74 74) u99 99),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u20 20),Z5260,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z5831,Z1931,Z1931⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7248 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z296,(R (R Z4451 u32 32) u96 96),Z296,Z296⟩,⟨(R u7 Z1135 7),Z5391,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),Z7483,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z523,Z4790,Z523,Z523⟩,⟨Z1373,Z5553,Z1373,Z1373⟩,⟨Z2287,(R Z6868 u99 99),Z2287,Z2287⟩,⟨Z3385,(R Z7762 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),Z4946,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1723 36),(R (R Z5648 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2509 57),(R Z7021 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z5306,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1984 7),Z5856,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2858,Z7284,Z2858,Z2858⟩⟩,⟨⟨Z334,Z4551,Z334,Z334⟩,⟨(R u71 Z1172 71),Z5409,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2196,Z6789,Z2196,Z2196⟩,⟨(R u128 Z3104 128),(R Z7594 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z559,(R (R Z4834 u32 32) u96 96),Z559,Z559⟩,⟨(R u84 Z1428 84),(R (R Z5600 u32 32) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,(R Z6893 u74 74),Z2339,Z2339⟩,⟨Z3447,Z7793,Z3447,Z3447⟩⟩,⟨⟨Z799,(R (R Z4987 u32 32) u96 96),Z799,Z799⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u52 Z2576 52),(R (R Z7072 u28 28) u74 74),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4274,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z5341 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2030,Z6715,Z2030,Z2030⟩,⟨Z2878,(R Z7378 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z366 71),Z4623,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1232 u96 96),(R (R Z5439 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2240 u99 99),Z6818,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3255,(R Z7668 u99 99),Z3255,Z3255⟩⟩,⟨⟨(R Z596 u74 74),Z4868,(R Z596 u74 74),(R Z596 u74 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5616 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2432,(R Z6925 u99 99),Z2432,Z2432⟩,⟨Z3563,Z7834,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),Z5039,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5783,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨Z2657,(R (R Z7118 u28 28) u74 74),Z2657,Z2657⟩,Z3828⟩⟩,⟨⟨⟨Z247,(R (R Z4372 u32 32) u96 96),Z247,Z247⟩,⟨Z1079,Z5374,Z1079,Z1079⟩,⟨(R Z2079 u100 100),(R Z6735 u74 74),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7448 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z4686,Z452,Z452⟩,⟨(R u30 Z1305 30),Z5507,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2256 36),(R Z6845 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3326,(R (R Z7741 u28 28) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z652,Z4896,Z652,Z652⟩,⟨Z1597,(R (R Z5632 u32 32) u96 96),Z1597,Z1597⟩,⟨(R (R Z2475 u46 46) u64 64),Z6979,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R u84 Z902 84),Z5216,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1899,Z5804,Z1899,Z1899⟩,⟨(R u52 (R u36 Z2683 36) 52),(R (R Z7155 u74 74) u99 99),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33005 ok33005)
