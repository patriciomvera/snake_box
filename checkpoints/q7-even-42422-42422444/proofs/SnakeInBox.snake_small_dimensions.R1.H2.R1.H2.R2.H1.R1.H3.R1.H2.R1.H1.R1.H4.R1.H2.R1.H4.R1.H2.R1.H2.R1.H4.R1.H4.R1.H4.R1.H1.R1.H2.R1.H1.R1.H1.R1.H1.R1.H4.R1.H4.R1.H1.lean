import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s39444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211535) (lf 90117) (lf 90117)) (node (lf 10625612834976808796176) (lf 112155286896647) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4094124085) (lf 1117004870659440704) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 7453250294686092181516) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 756683911430455428) (lf 3506491) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288670247) (lf 136354878021734) (lf 3288670247) (lf 3288670247)) (node (lf 55531042021381) (lf 1117012568717344854) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321431) (lf 7231889378995314442276) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435957257) (lf 3228009) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8265096200508301541416) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8634004080183119200394) (lf 855765300913094676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 6778593321)) (node (node (lf 10134659209) (lf 981879282806915083) (lf 10134659209) (lf 10134659209)) (node (lf 6863008549520194945170) (lf 136351522029620) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322190992) (lf 1103500669249847366) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2007251))) (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 16644137032) (lf 12013854883) (lf 12013854883)) (node (lf 106115691405487) (lf 1117015865775882304) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101272277) (lf 999880487445200916) (lf 15101272277) (lf 15101272277))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 7084360458003596869660) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 1117019166458298464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401457315920) (lf 7453367404769078444074) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 8486313016404165951532) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323595) (lf 1103478676064174106) (lf 130306155323595) (lf 130306155323595)) (lf 16175177963)) (node (node (lf 102815008792731) (lf 954862086109429812) (lf 102815008792731) (lf 102815008792731)) (node (lf 7986470967) (lf 136351522258996) (lf 7986470967) (lf 7986470967)) (node (lf 14295916691) (lf 7453223270889304653832) (lf 14295916691) (lf 14295916691)) (lf 2023543))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 136353670062164) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592305) (lf 136353803845704) (lf 4362592305) (lf 4362592305)) (node (lf 122610245066955) (lf 7674728322658879438870) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 139275) (lf 3391829) (lf 139275) (lf 139275)) (node (lf 96218878664867) (lf 8265006121918684200988) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436416071) (lf 1103475376321282056) (lf 5436416071) (lf 5436416071)) (node (lf 7181492323) (lf 7969885260326791331908) (lf 7181492323) (lf 7181492323))) (node (node (lf 10537312403) (lf 16644136967) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 1116998272247398444) (lf 106114751783081) (lf 106114751783081)) (node (lf 5436465223) (lf 1103475378200330276) (lf 5436465223) (lf 5436465223)) (lf 15772475599)) (node (node (lf 15944730714125) (lf 954863185621057590) (lf 15944730714125) (lf 15944730714125)) (node (lf 1107986125593821334) (lf 8634031089679745056822) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311307415701) (lf 5682263784414951669772) (lf 119311307415701) (lf 119311307415701)) (lf 1007723))) (node (node (node (lf 73735) (lf 3260721) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 123152013983755) (lf 100616656707747) (lf 100616656707747)) (node (lf 6644392003) (lf 136353132871756) (lf 6644392003) (lf 6644392003)) (node (lf 14832804045) (lf 7674611231267590848538) (lf 14832804045) (lf 14832804045))) (node (node (lf 1433739) (lf 3211615) (lf 1433739) (lf 1433739)) (node (lf 33538124898341) (lf 1117024659453116444) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081294923) (lf 1103472078054785036) (lf 50033081294923) (lf 50033081294923)) (lf 13208400238163494748198)) (node (node (lf 1237015) (lf 837761898996252712) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 1117024660526858284) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53331750412361) (lf 1103500667370799146) (lf 53331750412361) (lf 53331750412361)) (lf 958563)) (node (node (lf 6375612447) (lf 1035930175722176523) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 1117004870256787514) (lf 32439015923739) (lf 32439015923739)) (node (lf 103367511405016791359471638) (lf 7010456379322219577356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260675)))) (node (node (node (node (lf 155659) (lf 3326223) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 119852807815179) (lf 1335331) (lf 1335331)) (node (lf 4362575917) (lf 954868680830386240) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 7453340366678639755276) (lf 1777753) (lf 1777753))) (node (node (lf 352267) (lf 3277119) (lf 352267) (lf 352267)) (node (lf 335911) (lf 136355146457194) (lf 335911) (lf 335911)) (node (lf 116561924366530) (lf 1117019165787209814) (lf 116561924366530) (lf 116561924366530)) (node (lf 122610245099727) (lf 7453277329477995986980) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9731940489) (lf 3457387) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 1117012565630337064) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1103500665894404116) (lf 1679437) (lf 1679437)) (lf 1630370142498865226)) (node (node (lf 10067542152) (lf 1053936877918584843) (lf 10067542152) (lf 10067542152)) (node (lf 3557072917) (lf 8265096207105371308084) (lf 3557072917) (lf 3557072917)) (node (lf 1080987069898653840) (lf 1103503968992739416) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 2023603))) (node (node (node (lf 1335435) (lf 3391773) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1080976068271767563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691372703) (lf 1117021363334103104) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 7674584206371291693076) (lf 1794139) (lf 1794139))) (node (node (lf 95118293082253) (lf 3195211) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768366002340) (lf 8486313007608072929308) (lf 96768366002340) (lf 96768366002340)) (node (lf 127008023044291) (lf 136355146186852) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401054597152) (lf 8191264189316566958122) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 1564847) (lf 7822239236948668891180) (lf 1564847) (lf 1564847)) (node (lf 130306155323589) (lf 909811795379175450) (lf 130306155323589) (lf 130306155323589)) (lf 16175177901)) (node (node (lf 120409073885339) (lf 98962757812235) (lf 120409073885339) (lf 120409073885339)) (node (lf 65425170161703) (lf 1117024661063729204) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569923) (lf 7453250292487068925960) (lf 14698569923) (lf 14698569923)) (lf 2040055))) (node (node (node (lf 4630814725) (lf 3309863) (lf 4630814725) (lf 4630814725)) (node (lf 810742502202319010) (lf 1035945568885194763) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4362477601) (lf 128649974808648) (lf 4362477601) (lf 4362477601)) (node (lf 999920078253867210) (lf 792718200034033690) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 385035) (lf 3539285) (lf 385035) (lf 385035)) (node (lf 129204227498147) (lf 954848888547246108) (lf 129204227498147) (lf 129204227498147)) (node (lf 4899528713) (lf 1103490769484300296) (lf 4899528713) (lf 4899528713)) (node (lf 15772442819) (lf 7969930297422576746566) (lf 15772442819) (lf 15772442819))) (node (node (lf 117110136283283) (lf 864776899422322716) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318390276241) (lf 94564711465004) (lf 97318390276241) (lf 97318390276241)) (node (lf 6375989319) (lf 1103492970386636836) (lf 6375989319) (lf 6375989319)) (lf 1892559)) (node (node (lf 10478020865789331144716) (lf 1008906381418037302) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3691421737) (lf 1117012566569861174) (lf 3691421737) (lf 3691421737)) (node (lf 9002984002601856041108) (lf 6272559594774731063308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2007277))) (node (node (node (lf 1122439) (lf 3424565) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 136354475016203) (lf 127005875314855) (lf 127005875314855)) (node (lf 15235326147) (lf 1117010369559838804) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 765702099425329184) (lf 1826911) (lf 1826911))) (node (node (lf 1695879) (lf 3375457) (lf 1695879) (lf 1695879)) (node (lf 33538124849165) (lf 7822230227550390878248) (lf 33538124849165) (lf 33538124849165)) (node (lf 99740291179273090748661770) (lf 1103489670241091596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577781959)) (node (node (lf 10256777044238822162438) (lf 136350717239336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557187619) (lf 864790089333997620) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192777) (lf 1103492971191943216) (lf 62128917192777) (lf 62128917192777)) (lf 974947)) (node (node (lf 4228112407) (lf 136351925198906) (lf 4228112407) (lf 4228112407)) (node (lf 94905178115550791936065562) (lf 1117012566838296634) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610110881943) (lf 7674539165976971395084) (lf 122610110881943) (lf 122610110881943)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 126452897726536) (lf 2886000675) (lf 2886000675)) (node (lf 4094009373) (lf 963875880085143616) (lf 4094009373) (lf 4094009373)) (node (lf 53332287332425) (lf 7010456383720266088468) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 1400971) (lf 3408193) (lf 1400971) (lf 1400971)) (node (lf 2751766537) (lf 6641584557038233780252) (lf 2751766537) (lf 2751766537)) (node (lf 954875284410613892) (lf 1117015867520712794) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038159) (lf 7305766428382346068006) (lf 14967038159) (lf 14967038159))) (node (node (lf 14026940553) (lf 3408241) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 1117021361723490344) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1103486372377247766) (lf 44535388872717) (lf 44535388872717)) (lf 15906726091)) (node (node (lf 14496743560) (lf 136350984929291) (lf 14496743560) (lf 14496743560)) (node (lf 134152566751396) (lf 1117009267900710964) (lf 134152566751396) (lf 134152566751396)) (node (lf 6107619411) (lf 7010438362724686807048) (lf 6107619411) (lf 6107619411)) (lf 1108019663920054450))) (node (node (node (lf 1597603) (lf 3522845) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 963886874261880843) (lf 55528357437477) (lf 55528357437477)) (node (lf 105015911309471) (lf 112156897542216) (lf 105015911309471) (lf 105015911309471)) (node (lf 12765696389844703002650) (lf 7674755343157132083220) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768365985928) (lf 819740900799725596) (lf 96768365985928) (lf 96768365985928)) (node (lf 1035945575395639430) (lf 1117024664687607914) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013431976714764496) (lf 7674728336952530599984) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14161240211) (lf 3441021) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446953) (lf 7084387488397454164012) (lf 62126769446953) (lf 62126769446953)) (node (lf 8707854109071898132676) (lf 134701985955872) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1974507)) (node (node (lf 6862900449933387776138) (lf 136351522545716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 100617327796375) (lf 1116998272918487094) (lf 100617327796375) (lf 100617327796375)) (node (lf 48933972369429) (lf 7674638242969750470664) (lf 48933972369429) (lf 48933972369429)) (lf 2023655))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 810742502202318980) (lf 136353804279894) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1581246) (lf 136355548889160) (lf 1581246) (lf 1581246)) (node (lf 999919527894007962) (lf 6272631660065350516762) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 647215) (lf 3490135) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 1117009266290098204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286981) (lf 1103503963624030216) (lf 5973286981) (lf 5973286981)) (lf 6778560549)) (node (node (lf 12147925125) (lf 1035913683047514123) (lf 12147925125) (lf 12147925125)) (node (lf 132503030833297) (lf 1117004869317263404) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712335) (lf 1103486373450989606) (lf 1712335) (lf 1712335)) (lf 7583965233)) (node (node (lf 120956816408724) (lf 864793387331960843) (lf 120956816408724) (lf 120956816408724)) (node (lf 171528109342772) (lf 136351656476726) (lf 171528109342772) (lf 171528109342772)) (node (lf 48934106587207) (lf 7305577262904345001996) (lf 48934106587207) (lf 48934106587207)) (lf 2023647))) (node (node (node (lf 1122313) (lf 3424567) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 131948912345099) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161633475) (lf 8486511196778003169364) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 972874282441244704) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7600842271574581133446) (lf 3490145) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672459788) (lf 1116994973444030504) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 129206509478091) (lf 1103496267310956556) (lf 129206509478091) (lf 129206509478091)) (lf 1108012517094375590)) (node (node (lf 12282159251) (lf 819749699509993516) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 8633941016587685855284) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 1103490773510832196) (lf 123709085573325) (lf 123709085573325)) (lf 1007699)) (node (node (lf 12819095707) (lf 981890277923356683) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 1117019163908161594) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631495) (lf 882782497342226444) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)))) (node (node (node (node (lf 1138821) (lf 3326231) (lf 1138821) (lf 1138821)) (node (lf 11476967587) (lf 131948912115723) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893935570974) (lf 8634058116775067467840) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 136904298930391) (lf 792714901499150356) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 42333143965709) (lf 3227973) (lf 42333143965709) (lf 42333143965709)) (node (lf 401449) (lf 7084324429206577840156) (lf 401449) (lf 401449)) (node (lf 56630151028807) (lf 1117021365078933594) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332690018385) (lf 7969876236634862157862) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1543675923) (lf 3359091) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 1495237412451287052) (lf 134700509429786) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 15772442795)) (node (node (lf 50031738740763) (lf 864790093561856052) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 1117012566435643444) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 882780298318970888) (lf 6107586579) (lf 6107586579)) (lf 958517))) (node (node (node (lf 1409359877) (lf 3277089) (lf 1409359877) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 1035944469373550603) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292335) (lf 1053958868151468104) (lf 12819292335) (lf 12819292335)) (node (lf 122610379350219) (lf 7674611229068567592982) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 7526974222789667537028) (lf 3244369) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 837755297430192156) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964805) (lf 693629117257695240) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709823844560) (lf 7969903263730184568880) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645356941328) (lf 7822284272944942678060) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8707854107422429315212) (lf 134704133701664) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175128751)) (node (node (lf 8043618172539877081226) (lf 864791188308672523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135801968320663) (lf 8633995060882726027318) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308436063486623764) (lf 7674737322161552801800) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577781943))) (node (node (node (lf 11074183301) (lf 3506477) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1053962166686400523) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4765294659) (lf 1117012568046256204) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 6494019610548032061466) (lf 14832853149) (lf 14832853149))) (node (node (lf 1302673) (lf 3473755) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1053928081826021404) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 693631316280950796) (lf 48933703852041) (lf 48933703852041)) (lf 7986798663)) (node (node (lf 117108525670533) (lf 136349911932956) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607889) (lf 1117015864433705004) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972615) (lf 1103489672254357546) (lf 14966972615) (lf 14966972615)) (lf 16174948529)) (node (node (lf 1302559) (lf 981886979388424203) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 864793387868880954) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 8191020978444014092300) (lf 65427317907527) (lf 65427317907527)) (lf 16510599358))) (node (node (node (lf 9740205152082650513412) (lf 3309881) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663461) (lf 1053968763756265483) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 136353669742676) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195727) (lf 972885277557686304) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 3288473613) (lf 3457381) (lf 3288473613) (lf 3288473613)) (node (lf 130303739125901) (lf 918826688061177896) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416439491) (lf 134700106776596) (lf 120410416439491) (lf 120410416439491)) (lf 7584145481)) (node (node (lf 14429905047) (lf 94567328710700) (lf 14429905047) (lf 14429905047)) (node (lf 12282388643) (lf 963869282075738164) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556881) (lf 1103500669115629636) (lf 123709085556881) (lf 123709085556881)) (lf 679987)) (node (node (lf 14966841503) (lf 1053947873035026443) (lf 14966841503) (lf 14966841503)) (node (lf 104466155389082) (lf 105559827742784) (lf 104466155389082) (lf 104466155389082)) (node (lf 122609976533143) (lf 7453223273088327909388) (lf 122609976533143) (lf 122609976533143)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3244303) (lf 155653) (lf 155653)) (node (lf 10625756950164884652048) (lf 112155286896651) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4094124077) (lf 7896161332227578953792) (lf 4094124077) (lf 4094124077)) (node (lf 9076770979996205891734) (lf 7674611223571009454092) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 1138699) (lf 3522875) (lf 1138699) (lf 1138699)) (node (lf 26940786663433) (lf 1080992560946429963) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1117015867252277334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162911) (lf 7453250307880231714852) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 3288604689) (lf 3359083) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 8634031081983163662376) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8634058124478226456714) (lf 1103489670777962516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7583899689)) (node (node (lf 14563860629) (lf 1008900880973791243) (lf 14563860629) (lf 14563860629)) (node (lf 1482805) (lf 918833286741590068) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118928) (lf 972886379418288198) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2007219))) (node (node (node (lf 1335431) (lf 3293467) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 112156897542155) (lf 15235080355) (lf 15235080355)) (node (lf 106115691405471) (lf 1053947873035321408) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885013) (lf 7231862348601457147924) (lf 16711885013) (lf 16711885013))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 810733699665920028) (lf 97318121824393) (lf 97318121824393)) (node (lf 98531217821735768226848774) (lf 1117021365481586784) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585320401457315872) (lf 7674728333653995716650) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1433771) (lf 8855247897879028072492) (lf 1433771) (lf 1433771)) (node (lf 114912724082829) (lf 855768599447978010) (lf 114912724082829) (lf 114912724082829)) (lf 15906726093)) (node (node (lf 120407194837147) (lf 954862082686615563) (lf 120407194837147) (lf 120407194837147)) (node (lf 3691307031) (lf 8634112153373526245428) (lf 3691307031) (lf 3691307031)) (node (lf 14698602707) (lf 6494001586253917896712) (lf 14698602707) (lf 14698602707)) (lf 7986798679))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 99517413531813) (lf 981902372551442443) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592289) (lf 136354072313928) (lf 4362592289) (lf 4362592289)) (node (lf 122610245066907) (lf 7969876227838769135638) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 385041) (lf 3424597) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 864776897073512476) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 1103478674856214536) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772475619) (lf 7969930296323065118788) (lf 15772475619) (lf 15772475619))) (node (node (lf 12147925139) (lf 774704900767711243) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 918828887084433452) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376005711) (lf 1103486373316771876) (lf 6376005711) (lf 6376005711)) (lf 15772475567)) (node (node (lf 18143888187405) (lf 954863185889493046) (lf 18143888187405) (lf 18143888187405)) (node (lf 1107989974220062870) (lf 1117009268034928694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510330671253) (lf 666609712812425228) (lf 121510330671253) (lf 121510330671253)) (lf 1007707))) (node (node (node (lf 188423) (lf 3309873) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 1035951066443415563) (lf 127004935774371) (lf 127004935774371)) (node (lf 13356277955) (lf 1117019165116121164) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 7969759136447480545306) (lf 14832803997) (lf 14832803997))) (node (node (lf 1695883) (lf 3277151) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 8264916056523206393896) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829174317131) (lf 1103473177566429196) (lf 58829174317131) (lf 58829174317131)) (lf 15504007367)) (node (node (lf 47832446984211) (lf 981877083783626763) (lf 47832446984211) (lf 47832446984211)) (node (lf 1466419) (lf 1116992775226048564) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 1103486374122078256) (lf 53331750395977) (lf 53331750395977)) (lf 958547)) (node (node (lf 2080595991) (lf 1053944574500093963) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665770) (lf 1117009268303364154) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 119311441748167) (lf 7231817308207136849932) (lf 119311441748167) (lf 119311441748167)) (lf 3293443)))) (node (node (node (node (lf 286731) (lf 3490067) (lf 286731) (lf 286731)) (node (lf 2617548835) (lf 119856096297032) (lf 2617548835) (lf 2617548835)) (node (lf 4362575901) (lf 8634031095177303195712) (lf 4362575901) (lf 4362575901)) (node (lf 53332287348821) (lf 7674728317161321299980) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 614411) (lf 3309887) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 136355549077616) (lf 2751782921) (lf 2751782921)) (node (lf 954875284410613892) (lf 1117021364810498134) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967070935) (lf 7453340379872779288612) (lf 14967070935) (lf 14967070935))) (node (node (lf 11879456909) (lf 3506539) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 1117015864165269544) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 134700240994326) (lf 44535388921925) (lf 44535388921925)) (lf 1630370142498865194)) (node (node (lf 118757323341960) (lf 1080958476085461003) (lf 118757323341960) (lf 118757323341960)) (node (lf 33538661720085) (lf 954862083760619572) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (lf 1859795))) (node (node (node (lf 1597579) (lf 3440925) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 136353133158476) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 1117024661869035584) (lf 12953575607) (lf 12953575607)) (node (lf 52232909840411) (lf 8191093040436098662420) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 8633886960198017777692) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 127008023109831) (lf 136355548889188) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212113) (lf 7969930282029413957674) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 819749696892747820) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 936833393143447578) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301)) (node (node (lf 120407194820755) (lf 1035926877187244043) (lf 120407194820755) (lf 120407194820755)) (node (lf 93696104730988573316399126) (lf 1116994974383554614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14698569875) (lf 7231916385199915925512) (lf 14698569875) (lf 14698569875)) (lf 16712130791))) (node (node (node (lf 9463472261) (lf 3326247) (lf 9463472261) (lf 9463472261)) (node (lf 774711505958748292) (lf 1053959967663112203) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 11806208975238779502624) (lf 16643817544) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 999920078253867162) (lf 855768595756744730) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 647179) (lf 3359063) (lf 647179) (lf 647179)) (node (lf 129205167038635) (lf 85768618442780) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933703852101) (lf 1103492968507588616) (lf 48933703852101) (lf 48933703852101)) (lf 15772442787)) (node (node (lf 10537312389) (lf 85771235688476) (lf 10537312389) (lf 10537312389)) (node (lf 132503030833321) (lf 136350985158700) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027448523) (lf 1103496268921569316) (lf 14027448523) (lf 14027448523)) (lf 1892527)) (node (node (lf 10478020867438799912972) (lf 136351656763446) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362526761) (lf 1117015865104793654) (lf 4362526761) (lf 4362526761)) (node (lf 9003002017000365523092) (lf 6493920523659648335884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007261))) (node (node (node (lf 1237127) (lf 3473717) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 136354475368544) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624729795) (lf 8634058127770183745620) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 909817289648668704) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1433759) (lf 3408225) (lf 1433759) (lf 1433759)) (node (lf 11068316686594672508964) (lf 8633886966795087544360) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 99740291233317385788735498) (lf 1103490769752735756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577781927)) (node (node (lf 10256777044239291965446) (lf 136350716461067) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3557187603) (lf 7822284277342989189172) (lf 3557187603) (lf 3557187603)) (node (lf 101553310987325458780586000) (lf 1103500667773452336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 974931)) (node (node (lf 6375596055) (lf 136351924568075) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124557991190806554) (lf 1117015865373229114) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 765688905285763084) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 126450682888203) (lf 3422871587) (lf 3422871587)) (node (lf 1564735) (lf 8634040102376557953088) (lf 1564735) (lf 1564735)) (node (lf 123709622509781) (lf 7305604288900155785236) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1663115) (lf 3522881) (lf 1663115) (lf 1663115)) (node (lf 335909) (lf 1116985077033926684) (lf 335909) (lf 335909)) (node (lf 116561924366468) (lf 1053962166686482522) (lf 116561924366468) (lf 116561924366468)) (node (lf 14967038111) (lf 7453340380972290916390) (lf 14967038111) (lf 14967038111))) (node (node (lf 14027202705) (lf 3457393) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 1117024660258422824) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920104516) (lf 1103489670912180246) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 15906726059)) (node (node (lf 14496727176) (lf 136350985707564) (lf 14496727176) (lf 14496727176)) (node (lf 134152566751380) (lf 8043744285419708792884) (lf 134152566751380) (lf 134152566751380)) (node (lf 5839151171) (lf 693629111553441800) (lf 5839151171) (lf 5839151171)) (lf 2007157))) (node (node (node (lf 7158066364012550996100) (lf 3178785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 981901273039798283) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325111) (lf 1080976068271767624) (lf 12819325111) (lf 12819325111)) (node (lf 12765696389844702937114) (lf 8191291198819703324692) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 112711552835717) (lf 3490125) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 8633895967397272535068) (lf 1400875) (lf 1400875)) (node (lf 1035945575865442438) (lf 1103458883646619656) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 123709958095064) (lf 7969876242132420296752) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7748434236364146507923) (lf 3473789) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91880723694654925561987088) (lf 837764093523214380) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8117504253868195217548) (lf 134702925594656) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175161551)) (node (node (lf 8043492070650799079562) (lf 136351521865739) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015642742935) (lf 100062269603894) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734814781461) (lf 7305793433487435923464) (lf 46734814781461) (lf 46734814781461)) (lf 2023639))) (node (node (node (lf 10000375941) (lf 3375405) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1008926169741606923) (lf 1368103) (lf 1368103)) (node (lf 12953567408) (lf 1117009269511323724) (lf 12953567408) (lf 12953567408)) (node (lf 15101305051) (lf 7453223280784909303834) (lf 15101305051) (lf 15101305051))) (node (node (lf 81605370723245044590002182) (lf 3359067) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 1117010365801742364) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166948361) (lf 666609718516678668) (lf 48933166948361) (lf 48933166948361)) (lf 13134604253569890156580)) (node (node (lf 14295408773) (lf 1053928081825431563) (lf 14295408773) (lf 14295408773)) (node (lf 106114751733905) (lf 1117009267363840044) (lf 106114751733905) (lf 106114751733905)) (node (lf 13893198023) (lf 1103489671985922086) (lf 13893198023) (lf 13893198023)) (lf 202317723467824)) (node (node (lf 120956816408716) (lf 102259413696523) (lf 120956816408716) (lf 120956816408716)) (node (lf 171527438237736) (lf 1117019163639726134) (lf 171527438237736) (lf 171527438237736)) (node (lf 52232775721031) (lf 7453151215494289850380) (lf 52232775721031) (lf 52232775721031)) (lf 2023615))) (node (node (node (lf 9740061023700435124228) (lf 3211577) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486322024707362447494) (lf 16644104292) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15235375299) (lf 8855446078252865290324) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393488019486) (lf 972881979022753824) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 864783492264230952) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1103500665357533196) (lf 120410282221763) (lf 120410282221763)) (lf 7584145509)) (node (node (lf 14429642899) (lf 837764092583575563) (lf 14429642899) (lf 14429642899)) (node (lf 12148170915) (lf 8855301945472603127860) (lf 12148170915) (lf 12148170915)) (node (lf 132505178595533) (lf 1103492972534120516) (lf 132505178595533) (lf 132505178595533)) (lf 1007667)) (node (node (lf 14966579355) (lf 1008911876090232843) (lf 14966579355) (lf 14966579355)) (node (lf 102816351084699) (lf 1117021362931449914) (lf 102816351084699) (lf 102816351084699)) (node (lf 122609976631447) (lf 891789696731185164) (lf 122609976631447) (lf 122609976631447)) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 12013838499) (lf 16643588103) (lf 12013838499) (lf 12013838499)) (node (lf 11732417495893667069982) (lf 1117012567240949824) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101272279) (lf 855765297221861396) (lf 15101272279) (lf 15101272279))) (node (node (lf 42334217707533) (lf 3162439) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288670217) (lf 774704902646890524) (lf 3288670217) (lf 3288670217)) (node (lf 56630687899719) (lf 1117024663613866074) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018337) (lf 7969885243834116915238) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 7822230229749414133804) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920055308) (lf 1103472078994309146) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 15772246187)) (node (node (lf 85231410240267290920763402) (lf 98965106786356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309043) (lf 1117015864970575924) (lf 4228309043) (lf 4228309043)) (node (lf 14430150867) (lf 891787497707929608) (lf 14430150867) (lf 14430150867)) (lf 2040053))) (node (node (node (lf 2483101701) (lf 3293473) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1053958868151468043) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 136353669611592) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350171) (lf 7969786155846221561878) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 1116994972638724124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 1103466580228128776) (lf 4899528773) (lf 4899528773)) (node (lf 1859683) (lf 7969930285327948841008) (lf 1859683) (lf 1859683))) (node (node (lf 46732801187861) (lf 100064886702087) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 864785693166534700) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898083468) (lf 134704670638112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1974479)) (node (node (lf 1286173) (lf 100064618414134) (lf 1286173) (lf 1286173)) (node (lf 855784546461073558) (lf 1117004869988352054) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12544308434414017740820) (lf 7969885227341442498568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16577650871))) (node (node (node (lf 13221666949) (lf 3522861) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 136354072682586) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5033730115) (lf 1008918473428697164) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 7231889373497756303386) (lf 15101305045) (lf 15101305045))) (node (node (lf 1433745) (lf 3490139) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 136349911646236) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416009) (lf 1103466580496564236) (lf 5436416009) (lf 5436416009)) (lf 6912794663)) (node (node (lf 117110136348821) (lf 136349911056395) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 136350985388076) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1695943) (lf 1103490771766001706) (lf 1695943) (lf 1695943)) (lf 132507057660081)) (node (node (lf 2214846491) (lf 1008908577555300363) (lf 2214846491) (lf 2214846491)) (node (lf 33539064422427) (lf 1116998273186922554) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232641372183) (lf 5682272791614206427148) (lf 52232641372183) (lf 52232641372183)) (lf 3162371))) (node (node (node (lf 9740205152083120300038) (lf 3359035) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2751782949) (lf 1080990361923141643) (lf 2751782949) (lf 2751782949)) (node (lf 55530505183301) (lf 1117019165652992084) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 999906875724562464) (lf 15101321435) (lf 15101321435))) (node (node (lf 5435957261) (lf 3506533) (lf 5435957261) (lf 5435957261)) (node (lf 97318390243469) (lf 92365688209448) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 1103472078591655956) (lf 129207314800843) (lf 129207314800843)) (lf 6912811049)) (node (node (lf 100615985488019) (lf 918828887084204043) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388627) (lf 981883680853655604) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 972885279906660420) (lf 132505178579089) (lf 132505178579089)) (lf 111830139851395718072385586)) (node (node (lf 35736342749213) (lf 136352327852096) (lf 35736342749213) (lf 35736342749213)) (node (lf 102816283967642) (lf 136352327336000) (lf 102816283967642) (lf 102816283967642)) (node (lf 135804116066455) (lf 7453232280287582666764) (lf 135804116066455) (lf 135804116066455)) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 112159514787912) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4094124061) (lf 8043735284817523802176) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061472918) (lf 8191120057635816423436) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 106507) (lf 3162431) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 136355146424426) (lf 3288670247) (lf 3288670247)) (node (lf 117111747289283) (lf 1053959967663226966) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321423) (lf 7674611236765148987428) (lf 15101321423) (lf 15101321423))) (node (node (lf 5436088337) (lf 3391851) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 1117009267095404584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634058123378647646346) (lf 1103490770289606676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1621357445216010280)) (node (node (lf 14563860617) (lf 94564711235595) (lf 14563860617) (lf 14563860617)) (node (lf 3557187605) (lf 1117004869854134324) (lf 3557187605) (lf 3557187605)) (node (lf 8855446076609906966672) (lf 1103503967784779846) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023651))) (node (node (node (lf 1597575) (lf 3326235) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1035940071326973963) (lf 12013887651) (lf 12013887651)) (node (lf 12953575611) (lf 136352327565376) (lf 12953575611) (lf 12953575611)) (node (lf 16711950553) (lf 7305649324896429572116) (lf 16711950553) (lf 16711950553))) (node (node (lf 86321394720901) (lf 3342663) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121808009) (lf 7822230220953321111580) (lf 97318121808009) (lf 97318121808009)) (node (lf 98531217821735768159698950) (lf 1117024664016519264) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1585320401457250336) (lf 7969876238833885413418) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 1116991675177533484) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 1103489671180615706) (lf 130305886871749) (lf 130305886871749)) (lf 15906726061)) (node (node (lf 102814874558611) (lf 963869282075574283) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307680295) (lf 1117019163505508404) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430134467) (lf 7010510420318724866056) (lf 14430134467) (lf 14430134467)) (lf 7986798647))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 95119098552453) (lf 1008923970718318603) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356162593) (lf 123152013983816) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245001371) (lf 8191246163922941165590) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 647185) (lf 3473749) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 8633941003393546321948) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973286983) (lf 1103486371437723656) (lf 5973286983) (lf 5973286983)) (node (lf 15504007363) (lf 8191291225207982391364) (lf 15504007363) (lf 15504007363))) (node (node (lf 14295408787) (lf 810733703893778460) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607919) (lf 954857684640268332) (lf 132504104607919) (lf 132504104607919)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (lf 1925327)) (node (node (lf 10478020867438799962132) (lf 963870385144250422) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 9076653868811560468630) (lf 1117010367546572854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834406084) (lf 6051198665889813790732) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007675))) (node (node (node (lf 319495) (lf 3326257) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 1053965465221333003) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713411) (lf 1117021364139409484) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 7969786158045244817434) (lf 14832738461) (lf 14832738461))) (node (node (lf 1302663) (lf 3318163) (lf 1302663) (lf 1302663)) (node (lf 33538124898317) (lf 1116987276862521384) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829979623499) (lf 1103475376589717516) (lf 58829979623499) (lf 58829979623499)) (lf 15504007335)) (node (node (lf 10256632915856606773254) (lf 1008898681950502923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691421747) (lf 837768491569725492) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 1103489672657010736) (lf 62127843418185) (lf 62127843418185)) (lf 958515)) (node (node (lf 4228112411) (lf 1053944576715079738) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 1117010367815008314) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 7305604284502109274124) (lf 119311441748119) (lf 119311441748119)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3178773) (lf 548875) (lf 548875)) (node (lf 2885984291) (lf 123151745351691) (lf 2885984291) (lf 2885984291)) (node (lf 4094074925) (lf 1117009268706017344) (lf 4094074925) (lf 4094074925)) (node (lf 48934106603593) (lf 7969876222341210996748) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 1155211) (lf 3350935) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 136355548889099) (lf 26940786647049) (lf 26940786647049)) (node (lf 112163408068740) (lf 1117024663345430614) (lf 112163408068740) (lf 112163408068740)) (node (lf 14967070927) (lf 7674728330355460833316) (lf 14967070927) (lf 14967070927))) (node (node (lf 14026940557) (lf 3539307) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 136350716952616) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921869) (lf 1103472078725873686) (lf 44535388921869) (lf 44535388921869)) (lf 1630370142498668586)) (node (node (lf 14496743572) (lf 136350984929287) (lf 14496743572) (lf 14496743572)) (node (lf 93091568025196665124454420) (lf 8486457135990288580660) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839167571) (lf 6272523563778688778248) (lf 5839167571) (lf 5839167571)) (lf 1859763))) (node (node (node (lf 1335443) (lf 3473693) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 136353132675083) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 981896874993221704) (lf 12953575599) (lf 12953575599)) (node (lf 50033349713947) (lf 7453232284685629177876) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 112711552868493) (lf 3375437) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919873962120) (lf 8855247889082935050268) (lf 92919873962120) (lf 92919873962120)) (node (lf 963883583311200390) (lf 1117021365884239974) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123710025179345) (lf 7969849220534656024624) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 8633895976193365557292) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323533) (lf 999883787524096026) (lf 130306155323533) (lf 130306155323533)) (lf 1080994218401956012)) (node (node (lf 120409073901723) (lf 1053941275965161483) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 864791188845625398) (lf 105015642841255) (lf 105015642841255)) (node (lf 8043744303020015894674) (lf 7305703361494888349704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130775))) (node (node (node (lf 10000343173) (lf 3162411) (lf 10000343173) (lf 10000343173)) (node (lf 810740302977712260) (lf 136353804247126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953567408) (lf 136354877718600) (lf 12953567408) (lf 12953567408)) (node (lf 999920078253801626) (lf 882790193923620890) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 385055) (lf 3408215) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 136349911416860) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436416069) (lf 1103496267042521096) (lf 5436416069) (lf 5436416069)) (lf 1053968771877191842)) (node (node (lf 12147990677) (lf 1008892084880637963) (lf 12147990677) (lf 12147990677)) (node (lf 106114751766673) (lf 918828888695078956) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 1103500666968145956) (lf 14027448519) (lf 14027448519)) (lf 1080992568866095278)) (node (node (lf 86322065875085) (lf 136351656099851) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362510377) (lf 1035927976699265078) (lf 4362510377) (lf 4362510377)) (node (lf 9003002018649834291348) (lf 7010429357724455305228) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1941725))) (node (node (node (lf 1368199) (lf 3506485) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 126450683117579) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14161600707) (lf 1117012568583127124) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 909818389160312864) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1695903) (lf 3440993) (lf 1695903) (lf 1695903)) (node (lf 11068316686594672508940) (lf 1116991674909098024) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 113813212455107) (lf 1103492968776024076) (lf 113813212455107) (lf 113813212455107)) (lf 15503777959)) (node (node (lf 84023517546408279781031942) (lf 136350717272104) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 8043645206227906461748) (lf 3959873587) (lf 3959873587)) (node (lf 101553901283135817486237712) (lf 1103503966308384816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 974899)) (node (node (lf 6375858207) (lf 136351925231674) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 1053944574500438074) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311441649815) (lf 792710503452639244) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 128649974579211) (lf 6644097059) (lf 6644097059)) (node (lf 35738356244535) (lf 1117010368217661504) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762043093) (lf 738671705165398036) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 6641602571436743295004) (lf 2751766537) (lf 2751766537)) (node (lf 1630279) (lf 136354072395866) (lf 1630279) (lf 1630279)) (node (lf 8265145767599913156766) (lf 7969849215037097885734) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 936845489248239752) (lf 3482023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228243495) (lf 7084360466799689891884) (lf 4228243495) (lf 4228243495)) (node (lf 12248998395249496195084) (lf 1103490770423824406) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 130307900137643)) (node (node (lf 1269787) (lf 819754097556504628) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 1117010367412355124) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5839151123) (lf 6272586614173472079880) (lf 5839151123) (lf 5839151123)) (lf 958565))) (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 1008922871206674443) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 136353132675144) (lf 12819325103) (lf 12819325103)) (node (lf 12765696388194831515674) (lf 7969741119849947774998) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 112711552966797) (lf 3539277) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747504683) (lf 1116992773615435804) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486466157489704943750) (lf 1103463281693196296) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709958095056) (lf 7674737344151785357360) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 1116994973712465964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707800064226900869260) (lf 134703328296992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974503)) (node (node (lf 8043618172539944263818) (lf 136351522578484) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 135802505322663) (lf 136351656247350) (lf 135802505322663) (lf 135802505322663)) (node (lf 48933972254741) (lf 7674728314962298044424) (lf 48933972254741) (lf 48933972254741)) (lf 2023607))) (node (node (node (lf 11074117765) (lf 3440941) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 119853479051275) (lf 56628540153895) (lf 56628540153895)) (node (lf 1581232) (lf 8043744298613848326220) (lf 1581232) (lf 1581232)) (node (lf 14832853205) (lf 6272640667264605274138) (lf 14832853205) (lf 14832853205))) (node (node (lf 1187979) (lf 3391835) (lf 1187979) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1117015863359963164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4899512329) (lf 1103463281961631756) (lf 4899512329) (lf 4899512329)) (lf 1892455)) (node (node (lf 14295670933) (lf 1080949679992307723) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607913) (lf 1117010366875484204) (lf 132504104607913) (lf 132504104607913)) (node (lf 14966972619) (lf 1103496269055787046) (lf 14966972619) (lf 14966972619)) (lf 16175177937)) (node (node (lf 990878240020267148) (lf 102263910105146) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 171528109342760) (lf 1117021362663014454) (lf 171528109342760) (lf 171528109342760)) (node (lf 52232775720983) (lf 7674512144379207122956) (lf 52232775720983) (lf 52232775720983)) (lf 16577716415))) (node (node (node (lf 9740205138888510980100) (lf 3227961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 16643817483) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8338874188302428700867) (lf 1117015867118059604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913148743045081579550) (lf 891820483057057824) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1140957193) (lf 3375461) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 8486367057400671240232) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 1103503963892465676) (lf 129206375243971) (lf 129206375243971)) (lf 6913040457)) (node (node (lf 12282224791) (lf 864785690750451723) (lf 12282224791) (lf 12282224791)) (node (lf 12148170899) (lf 1116998272784269364) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353743) (lf 1103496271069052996) (lf 132506252353743) (lf 132506252353743)) (lf 811091)) (node (node (lf 12819095703) (lf 105559827677195) (lf 12819095703) (lf 12819095703)) (node (lf 104466155454634) (lf 1117024661466382394) (lf 104466155454634) (lf 104466155454634)) (node (lf 118211661586583) (lf 909804095509102604) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 15235063971) (lf 16644104264) (lf 15235063971) (lf 15235063971)) (node (lf 11732412989545260630046) (lf 1008911876358930496) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16711885015) (lf 891794094777696276) (lf 16711885015) (lf 16711885015))) (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 335881) (lf 8486276978811053899804) (lf 335881) (lf 335881)) (node (lf 98530627489893313900199942) (lf 1053965465221365856) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 8191246172719034187814) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1812127763) (lf 3424627) (lf 1812127763) (lf 1812127763)) (node (lf 1450159) (lf 8043591158634331406380) (lf 1450159) (lf 1450159)) (node (lf 114912724082885) (lf 765696606900404250) (lf 114912724082885) (lf 114912724082885)) (lf 129207851638955)) (node (node (lf 85232590831888008332066826) (lf 98960878764043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309031) (lf 1035926877187637300) (lf 4228309031) (lf 4228309031)) (node (lf 14698586323) (lf 936823494652723208) (lf 14698586323) (lf 14698586323)) (lf 2007253))) (node (node (node (lf 4630585349) (lf 3326241) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552483) (lf 136353670029396) (lf 95119098552483) (lf 95119098552483)) (node (lf 7084410014100092207262) (lf 1008923970718318664) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 121510733439179) (lf 7305766419586253045782) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 7527046286980976582794) (lf 3342673) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 864776895194464284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 134699301470216) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 8191327243009885143088) (lf 6913040483) (lf 6913040483))) (node (node (lf 46732801122309) (lf 9060286475) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751783085) (lf 8486367059599694495788) (lf 106114751783085) (lf 106114751783085)) (node (lf 1695823) (lf 134705073340448) (lf 1695823) (lf 1695823)) (lf 1974447)) (node (node (lf 18143888236565) (lf 100064886849590) (lf 18143888236565) (lf 18143888236565)) (node (lf 1107989974220161190) (lf 8265096208204882935862) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308436063486509076) (lf 7969930263337716285448) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 16712122612))) (node (node (node (lf 13221798021) (lf 3178801) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 136354072313867) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6644342851) (lf 1117015866581188684) (lf 6644342851) (lf 6644342851)) (node (lf 15101305037) (lf 7305676349792728727578) (lf 15101305037) (lf 15101305037))) (node (node (lf 1695889) (lf 3539291) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 1117019161894895644) (lf 33538393350187) (lf 33538393350187)) (node (lf 5973286921) (lf 693631316683603980) (lf 5973286921) (lf 5973286921)) (lf 56631493189671)) (node (node (lf 117110136283269) (lf 136349911965724) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855234388183685070992) (lf 1117019162968637484) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1827023) (lf 909820591069544490) (lf 1827023) (lf 1827023)) (lf 132506990543024)) (node (node (lf 2214846487) (lf 102261292744715) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115755) (lf 954865381221662778) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151174) (lf 6125012663782550487052) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075))) (node (node (node (lf 11342520453) (lf 3440955) (lf 11342520453) (lf 11342520453)) (node (lf 22542605918217) (lf 136354877988966) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 1117021364676280404) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025195679) (lf 936857579513495584) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 2214731785) (lf 3539301) (lf 2214731785) (lf 2214731785)) (node (lf 130304007577741) (lf 136350716723240) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1103475377126588436) (lf 129207314768067) (lf 129207314768067)) (lf 7584129097)) (node (node (lf 118209782145171) (lf 954857684640038923) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824099) (lf 98962757976116) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353681) (lf 1103503967650562116) (lf 132506252353681) (lf 132506252353681)) (lf 2023669)) (node (node (lf 53328528793629) (lf 136352327270411) (lf 53328528793629) (lf 53328528793629)) (node (lf 855786745484361882) (lf 918839883811356736) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798002144061571270) (lf 7231889365801174908940) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3293455) (lf 548869) (lf 548869)) (node (lf 10625756967207516225552) (lf 116553870278667) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362575925) (lf 8265096213702441074752) (lf 4362575925) (lf 4362575925)) (node (lf 9076798001593970114710) (lf 7453277316283856453644) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 221195) (lf 3244351) (lf 221195) (lf 221195)) (node (lf 2751782921) (lf 136355146186763) (lf 2751782921) (lf 2751782921)) (node (lf 117111747289221) (lf 136353803960406) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321375) (lf 8191120070829955956772) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219409) (lf 3441003) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 1117010366607048744) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8634058124478159274122) (lf 1103496267847827476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1925227)) (node (node (lf 14563844233) (lf 1035922479140667403) (lf 14563844233) (lf 14563844233)) (node (lf 4094074917) (lf 8043735278220454035508) (lf 4094074917) (lf 4094074917)) (node (lf 1080987069898670224) (lf 1103500669920936016) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023635))) (node (node (node (lf 1204363) (lf 3375389) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1053954470104891403) (lf 15235113123) (lf 15235113123)) (node (lf 106115691372719) (lf 1117019164310814784) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117015867454570708) (lf 7453223277486374420500) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 95117487743109) (lf 3162443) (lf 95117487743109) (lf 95117487743109)) (node (lf 792726454291169416) (lf 810733701544968220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 118211393151171) (lf 136354877718628) (lf 118211393151171) (lf 118211393151171)) (node (lf 12986944728738332016672) (lf 7674755355251759988778) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 1433767) (lf 819749695013699628) (lf 1433767) (lf 1433767)) (node (lf 112713566560397) (lf 909811794976522266) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933)) (node (node (lf 120407060603027) (lf 981883680853491723) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307581975) (lf 1117021362528796724) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 7453232278088559411208) (lf 14430134419) (lf 14430134419)) (lf 7986667575))) (node (node (node (lf 4630683653) (lf 3260711) (lf 4630683653) (lf 4630683653)) (node (lf 99517145063557) (lf 117654455762955) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575905) (lf 136354475016264) (lf 4362575905) (lf 4362575905)) (node (lf 120410684874907) (lf 765696601867157530) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 253963) (lf 3490133) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 1116998271173656604) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964745) (lf 1103489669972656136) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007331) (lf 8191327254005001420868) (lf 15504007331) (lf 15504007331))) (node (node (lf 99516339626131) (lf 819740903416971292) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 963864884029227052) (lf 106114751766697) (lf 106114751766697)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (lf 1925295)) (node (node (lf 10478020867438799962124) (lf 981884783653765174) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362526773) (lf 8634058111277509328950) (lf 4362526773) (lf 4362526773)) (node (lf 9003002018649834406036) (lf 6124985642184786214924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 208915397509180))) (node (node (node (lf 581639) (lf 3375413) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 136354475335776) (lf 127005338443943) (lf 127005338443943)) (node (lf 14161584323) (lf 1117024662674341964) (lf 14161584323) (lf 14161584323)) (node (lf 8265136760400524181660) (lf 7674755346455666966554) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1433735) (lf 3342687) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 7084360464600666636328) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 855760902866583564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 127008828350631)) (node (node (lf 10256777031044682629126) (lf 92365687947275) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959857203) (lf 1116994974249336884) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 1103490772168654896) (lf 62128917192781) (lf 62128917192781)) (lf 1007735)) (node (node (lf 6375596059) (lf 1080966174479351866) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550600218) (lf 8634058113476532584506) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610110881991) (lf 7453178237092054122508) (lf 122610110881991) (lf 122610110881991)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 3422855203) (lf 6711476235) (lf 3422855203) (lf 3422855203)) (node (lf 4094074909) (lf 8043744292016778559552) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348809) (lf 6272586620770541846548) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1269899) (lf 3375425) (lf 1269899) (lf 1269899)) (node (lf 3288670245) (lf 136355549110384) (lf 3288670245) (lf 3288670245)) (node (lf 116561454579844) (lf 8634085152666482901082) (lf 116561454579844) (lf 116561454579844)) (node (lf 14967070879) (lf 7453277330577507614758) (lf 14967070879) (lf 14967070879))) (node (node (lf 11879456905) (lf 3285391) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1117019162700202024) (lf 4228259887) (lf 4228259887)) (node (lf 42336231399437) (lf 1103473178237517846) (lf 42336231399437) (lf 42336231399437)) (lf 13355992207350703931434)) (node (node (lf 118757323341960) (lf 136350985674796) (lf 118757323341960) (lf 118757323341960)) (node (lf 99517816152213) (lf 8634031088580233429044) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 5682263782215928414216) (lf 6107603027) (lf 6107603027)) (lf 1728691))) (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 136353133191244) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 1008918473160097864) (lf 12953575583) (lf 12953575583)) (node (lf 12765696389844703002698) (lf 7453250299084138692628) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 95118293049477) (lf 3440973) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768366002312) (lf 1116991674103791644) (lf 96768366002312) (lf 96768366002312)) (node (lf 1035941177349128326) (lf 1117024664419172454) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709890961617) (lf 7305793455477668479024) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446957) (lf 1116992774689177644) (lf 62126769446957) (lf 62126769446957)) (node (lf 130305886822541) (lf 134701180551200) (lf 130305886822541) (lf 130305886822541)) (lf 16175161575)) (node (node (lf 120409073868947) (lf 1080962874132037643) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 864791190724673590) (lf 105015642841239) (lf 105015642841239)) (node (lf 1744981) (lf 7453277314084833198088) (lf 1744981) (lf 1744981)) (lf 16712130743))) (node (node (node (lf 11074084997) (lf 3195179) (lf 11074084997) (lf 11074084997)) (node (lf 810742502000967812) (lf 136353803845643) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953567408) (lf 136355146186824) (lf 12953567408) (lf 12953567408)) (node (lf 990912328639266970) (lf 891797393312579610) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 647199) (lf 3424599) (lf 647199) (lf 647199)) (node (lf 6862972516324592599178) (lf 1117004868243521564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 1103500665089097736) (lf 44535120437257) (lf 44535120437257)) (lf 6778806341)) (node (node (lf 14295474325) (lf 85768618082315) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607917) (lf 8486421102795223040044) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966989007) (lf 1103503965503078436) (lf 14966989007) (lf 14966989007)) (lf 1974385)) (node (node (lf 86321998758028) (lf 136351656796214) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405158271735988264) (lf 1053942375477182518) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (lf 16376496348))) (node (node (node (lf 1630343) (lf 3522869) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 128649974808587) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15235342531) (lf 1008922871475208276) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 909820588183601184) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695919) (lf 3473761) (lf 1695919) (lf 1695919)) (node (lf 11068316684945203691532) (lf 1116992774420742184) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 120410416455883) (lf 909804098797781004) (lf 120410416455883) (lf 120410416455883)) (lf 135805189808295)) (node (node (lf 10671546515) (lf 810742499986800684) (lf 10671546515) (lf 10671546515)) (node (lf 12282405043) (lf 864790091213045812) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 1103489673596534846) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1007715)) (node (node (lf 10671579287) (lf 954868683179196480) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276699) (lf 136351924912186) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804250415255) (lf 855760899175350284) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 128652189450312) (lf 11208532131) (lf 11208532131)) (node (lf 96111964126363120197550110) (lf 981890278594658368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14564384981) (lf 765693303332274196) (lf 14564384981) (lf 14564384981))) (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288670217) (lf 6862963500321660567580) (lf 3288670217) (lf 3288670217)) (node (lf 47834058006599) (lf 1117019166055645274) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 7674728331454972461094) (lf 1843297) (lf 1843297))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 810742495758942252) (lf 11879702699) (lf 11879702699)) (node (lf 1495239061920104460) (lf 1103500666028621846) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 15772442827)) (node (node (lf 50031738724379) (lf 837768496066019380) (lf 50031738724379) (lf 50031738724379)) (node (lf 134152566636692) (lf 8634058110177997701172) (lf 134152566636692) (lf 134152566636692)) (node (lf 6107586627) (lf 7453178234893030866952) (lf 6107586627) (lf 6107586627)) (lf 958549))) (node (node (node (lf 872488965) (lf 3244321) (lf 872488965) (lf 872488965)) (node (lf 55528894275589) (lf 116554944118795) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325087) (lf 116554944118856) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825607806998102042) (lf 7453250300183650320406) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 6346382602072256233604) (lf 3178833) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438613270563) (lf 7084387479601361141788) (lf 32438613270563) (lf 32438613270563)) (node (lf 44535120453701) (lf 1103464381204840456) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958062288) (lf 7969885249331675054128) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 46731190509587) (lf 3539325) (lf 46731190509587) (lf 46731190509587)) (node (lf 91882494649641645491159056) (lf 864785691287486508) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8707854109071898132620) (lf 134703462531104) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175128783)) (node (node (lf 8043618171440365453450) (lf 837769595577647158) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 135802505322647) (lf 918834386253217846) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308436063486623812) (lf 7969876220142187741192) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975))) (node (node (node (lf 13221601413) (lf 3457325) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 1035947767908483083) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1597507) (lf 1117010369022967884) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 7453232287984164061210) (lf 14832853197) (lf 14832853197))) (node (node (lf 1187975) (lf 3440987) (lf 1187975) (lf 1187975)) (node (lf 8633913991695749628042) (lf 1035913683048103964) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973352521) (lf 666609718919331852) (lf 5973352521) (lf 5973352521)) (lf 6913024071)) (node (node (lf 99516339626117) (lf 136349911056391) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030800529) (lf 1117012565898772524) (lf 132503030800529) (lf 132503030800529)) (node (lf 1695947) (lf 1103500667102363686) (lf 1695947) (lf 1695947)) (lf 16175177905)) (node (node (lf 120956816359564) (lf 954865381221548043) (lf 120956816359564) (lf 120956816359564)) (node (lf 171528109326376) (lf 1117024661197946934) (lf 171528109326376) (lf 171528109326376)) (node (lf 52232641470535) (lf 7969660049559096819724) (lf 52232641470535) (lf 52232641470535)) (lf 1827007))) (node (node (node (lf 79791760605864921497911300) (lf 3277113) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 16644137060) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 1035944469373681748) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 936856480001851424) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 2214731789) (lf 3424613) (lf 2214731789) (lf 2214731789)) (node (lf 95119232770189) (lf 1116998271978962984) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314784459) (lf 1103464382010146836) (lf 129207314784459) (lf 129207314784459)) (lf 6913040425)) (node (node (lf 14429708439) (lf 94562832187403) (lf 14429708439) (lf 14429708439)) (node (lf 12550856883) (lf 954862082686779444) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353741) (lf 936856482887630916) (lf 132506252353741) (lf 132506252353741)) (lf 811059)) (node (node (lf 14966579351) (lf 1035933474257109003) (lf 14966579351) (lf 14966579351)) (node (lf 104466155454618) (lf 963875879145504832) (lf 104466155454618) (lf 104466155454618)) (node (lf 135804653068487) (lf 6272631652368769122316) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 16643588107) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405495) (lf 8634085138372831739968) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930389) (lf 936830091722489876) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 1116987276057215004) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 136354475049056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 7305793452179133595690) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 82814444134824463330082835) (lf 3506547) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 810742497637990444) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301387) (lf 765696607303057434) (lf 121510062301387) (lf 121510062301387)) (lf 1062978719843958954)) (node (node (lf 85232590957989897410068490) (lf 918833285130780683) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 1053941275965554740) (lf 4228309015) (lf 4228309015)) (node (lf 14295916739) (lf 6125057697579801018376) (lf 14295916739) (lf 14295916739)) (lf 2007221))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063587) (lf 136353669611531) (lf 99517145063587) (lf 99517145063587)) (node (lf 1581121) (lf 117654455763016) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 7969849206241004863510) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 7527046286980775231620) (lf 3375445) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 7822284264148849655836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933703852103) (lf 1103472077786349576) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181475939) (lf 7674737355146901635140) (lf 7181475939) (lf 7181475939))) (node (node (lf 10182836931262867980292) (lf 126452897726475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030849709) (lf 8633941012189639344172) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465227) (lf 1103473179177041956) (lf 5436465227) (lf 5436465227)) (lf 1925351)) (node (node (lf 18143888236557) (lf 918834388870463542) (lf 18143888236557) (lf 18143888236557)) (node (lf 1107989974220161174) (lf 954863183272247350) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 117112149942421) (lf 5534689831825006821388) (lf 117112149942421) (lf 117112149942421)) (lf 136905708437720))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 136354072715354) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033746499) (lf 1035940071327170636) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 7453250302382673575962) (lf 15101304989) (lf 15101304989))) (node (node (lf 1302667) (lf 3162463) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1117021360918183964) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 134699569905676) (lf 1663051) (lf 1663051)) (lf 65427854647335)) (node (node (lf 7822230220957683957892) (lf 774711497837576203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827497320592) (lf 1117021361991925804) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 909820591472197674) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 4228128799) (lf 102263910334522) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 136351924682810) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 6272586616372495335436) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139))) (node (node (node (lf 11342585993) (lf 3473723) (lf 11342585993) (lf 11342585993)) (node (lf 2751782949) (lf 136354877718539) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 1117024663211212884) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025162959) (lf 7453232293481722200100) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 3288473609) (lf 3408231) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 1117004869048827944) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 1103478675661520916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584129065)) (node (node (lf 7896026205551422750854) (lf 963864884028997643) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 1053941275965325364) (lf 12550824083) (lf 12550824083)) (node (lf 1080987069898670284) (lf 1103496271203270726) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2007267)) (node (node (lf 53330676293661) (lf 136352327884864) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575931) (lf 8633995066380284166208) (lf 4362575931) (lf 4362575931)) (node (lf 8191327264458147414166) (lf 7305676342096147333132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p39444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c3281ec36708023bba81dc55d20313bae10b824a909f213c15f480581223baa316c62d1ddd034e40280d29f9f14fc7e75039822640de2a680f0a06b044c819c54f01e131562ed8c54a06303c408581d6a05f226c3f6502d903a22727f2cfe5040d40ae030902a80f7018403d502b8fda01ea814c061050e01cc002825695532aa4069502786223e62812c1132041408e44e88a9925222a2810c091062e03c2281c0930a05407e03080d30ffe249c3f68077000a3e6a80ec35101e13efe030901c913f034c7df81669007034c3ff8803124e248c3f6889f203b01d4003849ca037186c35c45078126141a80cc06d063203c280bc6970add40561d38fa4a02700dc05150118a7e018422f84c3093d403e2bd80f090132024069500d80c2059a805c175077d3c2634e8f08a0131ffc069500781a61ffc493900590ba112419b50038bae3bba7cdcf9b04b1246e497891b0ef5400607f8fa49fff018413e803b00e53ff61ef84169ff71fc442f4f939f2601ea7fcc0fd05060c347d24ff780c200f426a80749feb111419b4ff38d3a15ba7d2c0611f8a23944248257001e00147d24fc580c21fd440b8fc495532aa412e4889921e2222400c01501a620043ef485191ca214244cc92311313fc610c8302914b22344524fef91ca208a7d6c3df01a63eb40cd4f0981a615bc78487fe9fdb3f4c1004feb80c203d47f5435b81b20d6a7f5c09f00ea3fa63f887fc85770f7c15d4fe78b2219ac318491380da244a7f2c813106d3f8e08582fb06b53ef6046810b05f63ef27f0c8e50fc53f7e18c826c9fbb104c22849138632244a46ac92f11a9201e40380d2918324bc4604fdb84ca0ef2447c269077921ee447887a9fb30f943f5c7eb10f53f5e2a880f0909f034c400884e909b249c4264fd5924621127e9c8370fe3248c3f84fd180c6034c7df816c9f9f041c0694fc9927221ea3fdc9290ff53e567ca83349ddf1dec3e38eef123124c649887c69f7b015405b4fb99252213a554cfbd10892a760328fc890832a74554823515ad1f96025804d03a91f7642088490fba1f943f688a31f713f3640180d29f733ee403b4fcb9246227a7e4c21104b13f1e22f85db09493eee0318fba9f8b01cc00181649f87024c2a580f09f833efc0694fbb9f76034a409c92310253efe4098fbd9246200a7ddc8051e520592431c7e510c53ee6003849e901f249c4074fb780c600ec07e80731f27034c7c987ec9043243c4104fa19f4221027dac1e302c93ece22483329f63249c420481d9252207244dc92711353ebe0698fad903a200649488009f571f7441982029f530194140844904ae0804420892710653e9e10080d31f2620ca0dac08f0369205640a890f108d3e960b280731f47203c7d0c9270fd9094604882509e3b024c78e4f9f80c605927cec7e51091241649789049f37212406987e5100d094619082d28493092400e82508373023c0dc4f998422095a0dcc12903713e5e1998f9581a621747c9c9270ffd244e10b826c8fd31fa44894f0180a23c023dfc08f037118563ce86150f7d3e4611082230f213e3e3d48f8d8c463d8a7c5c79d0f9d3e261aa84549f0f05e41e04f85815614ea7c1c19703893e060a68f6d8f3e3db23f5c7eb125724ac3e34f7f9eee1a827bec7a3093617727b6c36f072524b63e386a51eda24b27bdc7af1ec53de63518f7791d61f9e3f3892d0f8d3dd610d8032911f1fac4474f73829a1e6c1b883929ee31a847b7c8c11edb24bc4754f6b829e0742790c79d0b36185c331814f0b8d21a63e38f2110d13da63ce837102aa0e4a7b3c6570f9d3d963d6861d1ec71e6c3df491d923a1dea7b0c82b1187249446148d391a624e44134f5f825e1e427aec79b0f561ef27adc8db11e622027acc8bf1eaf24e44694f558c621dec46b892512393d4e2ee88bf119724e44654f5187ee0fe41be82d09e973d2c3c84f4f924a21a27a6c453068b0d641a280f09e9700b401786cc9e9319947a24f47844e0c8c1684f458156074a7a1c77f1ded3d0619082ce9e7f0c7c16845898e46195c27b85308aff15fc06e85889e7b1e5c306858d0b6d3cee00d802f09153ce61fb83fb0122086419082d09e6f10941fb460588d6181279ac0930aa611ac28343918f3e0e42799cf331b7a13046dd4f3389ae13146dc4f319082249c42e4f2f81b2037434a87b30c05221649388849e5b01bc25787b709593cae4508f29921e2052793c37107213c9607180e900653c8e3e388f71e432494498421b843608743c84f1f80de154c2564f1d8aaa141a78dc75d063a3c662ae80f09e2f197429b4f158f0a1e2c30048df924e237a789c65d0a753c4639587ce9e1f1e6c3d487be9e1b01a408782a501013c2e44d8f09924e22da302c0930aa613fa2ffc6050f0e17fa355c6ab0f9d3c1e2a68f0580de118c2574f038a9a161a780c0690222020277fc0690a9a12ba77ec54d09593bee3958ef98f023bde33287ce9deb1f0c2728ef38c5e3bc63e388d31ddf24e44954eed8e263bae19182d29dd3087c1674ee78f8613943864ee585d63b8e3e38857122a24ca770c7810e563b7e32e87ce9dbb1e3c3c3826907813b6e3e184e50c693b663768ed09daf04c40d94ed58b3e16840194ed38f8a0db420a83ff07c53b4610f831f04e93b3e3e1866b0b2218ba766c32f05d53b2e2b2856918b9) (ReplayFast.packedGroup 6 0x1fe603185db124a3cac0b64165807e018c07b90f102ca203c3fc50f18386027a877c30f088a105a876c79f049943ae01e80ff0536135403b50e98cbe075a873c03d097a127c872d02f00e9438e02580b8a1c30c743ac85510e991a2634490df8b46192286ec1ef025206c286dc72b0a7143663218ed6a1af0e7c7cf50d5813e20d410150d3888a077c7f650d183d20e9c7cf50cf8b46194c33b8648a19b05fc2f4819281f7092412583730725028e07d80430a22028a865c1b1036a04c4324505f80b6417a823c6cb208d432637186e90f21431e3308f8aa18b198c3e750c386360d7a860c46f08da1e427d6c08906263eb2427c08906260f7c42750bf8cba14c285ecfa104b142ee1d38119204e20547cf50b9850e409a85bcfb7091542d62a684aea1671d641af50b19202235c31750af88863fb2856c55b095d42ae1b78390808b046c0224fd986da3f62434c869071942a603581f501e1429e7d8909ca14b1ecc34087d8a1471c8c38f50a18032020284fc31d01e142761ce9026a1371d6c3e750998c52067a84bc6610f9d42563948304a127108c0785091863607e481a508f8e4e3bda846c1f91e31422e39387cea11304840bf504b83ea01ac82540a18406028441ac7fb106904fe0278080808b01141c4813ea10f3edc24750858fd60f8a841c2590026127a840c46309593c661948f18a0f7156483d507f902a097283ec7210e3d41ee2fc84b2a0f31564256507787463ed283ac36707c541ce33085c6a0e31a7c101506f88c6179c256506d88c6122a835c031091941a626c807aa0cf086c12550658f361f3a406c80f1019418e2ed816ca0c314242b6505f8b82123a82ec6d50969416e10d824ea0b31fc403b50578ab63c1281cc459093d40a619490138ab603c2806cf230da52346468880aa01304240404ff98fe201ea7fac46309193fce086852b01753fbe231848e9fd715044534fc78e4a0c0a7dbc46908ce1e427d4c0731f463ed27cdc0371fd92aa61868aa89d9b3e743fa8072878722cc48f43bb87761e241e14aa982063ea249cc01f1fdd24de0328f9a926b0194554493381fa40a23eec0670fb924be0ee8fb68577022415d49298a863fca493c30f1fe924962a38fc6924702147f5416583ba0592490c06f207124760ee900c922b07747fc490f810a404a03bc06100ed01ce030807280f3018403c407580c201d2386c7c10e191c3e3e0870e8e171f0438547098f821c2231bc7c30c6d18ce3e186328c5f1f0c31746d38f2a1b4a12bc06504ad028e04280a2857b022415e419d810e06720cfc087033d128603384a0893f019c24f409f810a027a274c08b09d11276033849c894b019c25244a380ce128a12dc06504b5097e032825e84b3019412c425d80ca09720b6c06302d9059e031816682d3018c0b4416b80c605aa273c08b09cd028604280a09213159c289438d8f320e322dec7970b7916ee3cb85ba8b731e5c2dc42bf81120afa275c08b09d50f8e3e283e28c6b1f0c31a46318f8618c21f5c7c507d50fa63e283e887cf1f141f343e58f8a0f922dbc7970b6d240e2048ecc9203249448e48cf924a233a438c92510e123de49288f6905324bc41448f39246240243ac92310e9229e49390088fb7249c3ed4895924e229a449c8951125220e44a888290df2254437485b912a216a418c8951061047e479811e91e323cc47848db91e6236a468c8f311a1231e47988c6916723cc459482f91e620ba47cc915121122c648a88b091cf245447c47e392721f8a472c9391205223644688e6917b223445e487991ca21e2471c90f11c521de48788769073243c41c47df92521f7a44bc929112d20fe494883e8f8f24dc3e3491f926a1f1a48cc9330f8d1dee490877a9017247c3bd47e392321dea08fc80b023d00563f180148fc31f8400a47df8fbe00523edc7db00293fb607e80611fd941561ef81e50626105a829c3210e62109416b502780ca409a7dac11d00c63ed2828c6631ed5066e0ed819a9fbf01b47ef4fe78f863f9a30ac7ad0c293d1e0488f469e7f024479f4f4181223d0277ec06f1df93c0e0888f0289ff024c27f40bf811a02fa05dc08d01750e563cf83949db301b476c426d80da09b2280c0930a011416049850484eb01b413a427180da09c2137c06d04dd09ce036827285af024416b42cf81220b3a168c09105a10b4e04882d29dd3024477442d581220b522e3c79d0b8d3bb60488eec895f01bc257417f80d605fa05cc08d017102de04680b6817b023405e45cd8f3a17322e4c79d0b9117163ce85c48b971e742e543938f3e0e4a1cbc79f072d1ef63cd87bc9daf023c76b41b3811e06ca0d8c08f036106de04781b6896301bc25844b380de12ca256c06f0959413e3d58f629e4f1e7c7934f1f88d63c7a768c06d1da14136194843ca0970ca47eb50498cca07427f6cfed00e5066e043811b037a066a823c6c90065411639187ce90af245442b50438e560c02199c30f020611141995001873a3e627fec72b0a613fbe018824e896b01bc25a4fe1850640027e7c813110d222e472888a9f330c5403281e51ffa21147cc48499fde21227d2c3a31f4921164228923110d22ae44688aa9037249c40d4fab802a3f8442447ff8206022c7e7869f1f561ffa0b2c11902c94106017801b091d02060348080a07f048c0194f0d809e)) (q (ReplayFast.packedGroup 6 0x192253dc65914ad29e6279864894db23ac3504a638f7605e430b860094af06a43254a39a202163c512c8d713ef230c2dc498790621f1a49fc243215505660ac85ca8c77239449545158b3a19221f5c3eb14c6145446d893f14ae194c31d898713ee29e43e0914093ef1cc44c383eb14c624fc52b86530f9e0fac531893f14ae194c33d878114fe19224c3c63b0a2a237444188d911f2215c0428089221229ec5128a790e4a27dc4c34a258a2a236447c91048c77145446c88f914720fac531893f14ae194c28a88d911f218ea49fc51511b223e4512893f14da18ee31d913294db24fc28a88d911f228e65369127225229e249fca250a2a236447c893f2265289628a88d911620fac531808b010a197432d8a251472443428c493f8a2a24fc53d87c311b645048908725130d45063e78793123d448628a88dd1106236442b8085011227de176832b065e27dc8a0844ca20b022c044870ca03b0cfc80e49ab8efa1f3a49fc51511b223e488246378f021f3a28ac087011614542c586370c6a295a31bd12107d6298c31b85150e621cec4d5893f010616a48ab864d0a0245662bb86b4a2af1e1c39d873d0fb207c4524511b8e7a1cec524c0f1142715f435a4515a2ae28e489083eb14c618dc4d5893f0106022c042911b14ae192c8ac855f0aea15f42bb8a13144a11e428a88af11863cf452487b30fb207c48adc73d01e145661f58a63135618dc35a5157a2420fac53186370f3a26ac35a91558eaa1f3a8a9c8b30a2e45462af86b4a29f056c1ca514d829e171a8a5c32f05d945263918f8aa263215c43f4637810e022c334867b0d02295c52485910c6d4496194874ca24329ec1f58a631356022c04280892236295c33d9121144a29fc32686490f021e1c3ec912503e20ca41f58a63127e020c045808501121d1407887cf0e26380408686b494ff448451291310e2229fa8a3c13b0391451645a913f90b60bba898ca7b01160214044912594f21c3448588b3226144861f58a630cf6449432484f709de1d3419491210fb144961f58a630cf61e1c3ec8329224a44b627b84ef0e9944961f58a630cf61e1c3ec83290b1644b451c808b011244fc53c874d0e1a154448388f90d62230c30485b708ee4494298513f8f024112896d121225944c628b8565142544b61f58a630cf61674324879d0fb20ca42ab874d0e221f3a88dc3eb14c626ac043808b220218cc31a8a390cd2162c2c88a490f66184c2fe86b11e0e17124d5c0870116194c32d89aa93c30d3c22a49ab94ae440451c4951869e114a3b2c3e90c733f2441343eba236021c045863914f244c41f587cf0f3e1e743c189ab147229b42078401080e449c4a889e113ee242c79b88db0352440452b43eba2624484043808b011244fc486890b110622cc46d876514ae18cc31a91010cd21de451c87d90cc6104c4a883eb081644b289fc639226544c631c8a790f82022c0449131227e450e49588e50e1944fe043808b01121e5c3b0876314721c3c32a890b14ae236c31a5131a23644fc31c8a790f8224ac4729130a27724ac1b38fc907d118e688d863914ff1f3c3cd8a7e8c7744ec3e7879f0c7626aa8a0c0870112104c1f3842513c144fe3c987cea2771f3c3cf87831356100420689e1130e349e16583f48c771004203912c8c73021c04580850c72254433186590cca28e452b8a2522022364458863a8c7318e44fb80870116102c889882d104e20c44588f570eca295c3e186350ec61f1a3b2c08b010a195c512863b8a2e158c5094639a242021c045876513c210943ec86690e6229ec89f89512276450452b86570c7618e45128d291a4e0f0c8975141810e022c3e1863311b2236c458891f225e1e5c5128661147144fe043808b0cc619643328a3914ae2894880912f227b22c446c513b8822103c4c389ab059644e61b883f48ecb021c0458765080a254433186590cca28e452b8a2522022364458912f0e6229ea3b2c7c52242021c045808922720f9c1f484130eca1f6448c892b0cd21cc44588f570c6629ec52b912f0cae289289cc0870116220444188db0f8e1e5c3b18a390c6a195452b513786ce0fa288dc08b010a446c53d91090e4e1c84394890b11ca28945368a79116614643ca87c108fe28e4495898708061024208840d13c227dc4a889ab06e210940ad83f5072a44d6191912b84320b4288dd11b225644bc5128723226729e4898d12714d944be0458085223144ae8958a6ca25b278421289f6a25722d442d88b3010a02243ca912714f21c944c39129123e0bbc3e2822b046a278479389aaa2531c944c38403081210344f089f713560dc4212871307e9449e0458089220d446e3a791210116021448588f91166446c892c72b0e46261c53c8a6d0f821e5448c8403081210344f089f713560dc421287d907ea0c8c2ae874ca247056c1cb51218f5229fa88fc347089d44762128450a237289488cc5670a2d445e1958452a22b1f541fb5113810e0214888c40b221f07fc0e3510d88fe29b2885c54f0afa03c2882c08b01121cc48825109811602243909104a20f1afc38751058e1a29e2881c7250f9d44062c78634a1ff22c441650fd80ca228c7e58f9d1f9a002c12c50fb8cae193a41ac201106a027a87cc057017110761ef841ca1ef140c28384651e2543d622f84c921e7127c878d02f00ed) (q (ReplayFast.packedGroup 6 0x25b204bc13504560e241cb89b48087384406f802702fe17bc7b289cf06da058412a91f512ba10149068a5f032e0f9443e887107562204417808d0122010c0e28135012e0f2409d896d1482166c30b85c70f9a1984517809d13260d1c1814097807e04d406f802702fe3d9421f808f136a0e5c144896d07ae090c43b89930fe6025c0398455054a364a021ce1101be009c0bf85ef1eca273c1b6816104aa47d44ae8405241a297c0cb83e510fa21c41d58f4f087e023c0e180f70086383c08f89b5072e115422e82872416363a22ec08f12da0f5c15288771b1e1fcc129c03700e5047e046809107920e344b6822b05c6264c1a382fe808703dc8fa80df004e05fc2f78f6512ba070c70889cf06da058412a8405241a297c0cb83e510fa21c41d582531102236c4618f4f110625043e280930106024404781810b2e32e46ca8d97062208442cc89b502aa29042c785bb0ef6047c318845d008607842a388008b330f241c6896d04560b8c15383471325165e8fa920301ee25740e18e11139e0db40b08255080a037c013817f0bde483452f819707ca21f443883ab1e9e1ecc21f87c5010600640148037050e01cc3f687f310ee0f5c1c18799071a0e040af859b0f221aec48085970b321f6a2f7c25523ea384401380df02fe038421e85ef1eca2574673895d080a0db4680888307ca065c9068a5e9a0310143e287c699cf023404787970f32339c6918a41136a07040aa8d008bdf009c06f817f1eca273a12ace11004e037c0bf82551eca273c20a89fe84ab104c01380df02fe17bc70880df004e05fc90b8e4723ea48640cb840508261eb44e7836d214a395412a8a8f1cce264c68e82b915121cfc54086f314ed16165478a6b01c60354046808f145e16146f44d1d8f8a024404783e91a3a1faa733ca8f14d6038c06a8093011e488454492230e5628bc2c284e50ace399a911c08d0032024401487cf06060c141a390eca443024c04887250e3e1dfc3e74255939e0db4070808d012200a439a873104ea2a0454486c104aa486c4c9921f8e520c0a90dc2b907d21c2c907c8f910fd0956048808f06aa0d3c12a4e5581be009c0bf87ad1c22273c20992171c8e47d490c819701c20244014808f089e483c90f873506aa09d4540825592da486c12a8e54a43f037c013817f0f5a2a3c53b921d8dfa2882907c413089e0d1c907896d151e1bfc53b521b81c203544c9835d05721cc454452199eca257290bc02701be48340bf4e479eca297a6f4c567013a37a2707c08d0122023c6ef8e470386383a90ac8f90e15484e3c686f0a1eb151487a52118c761c2a907c7cd011a02441a78302a10b1f1420190849fb31f147ec520d8126023c6f751ef8f8a4212725c243060937be2d1868b0ca137866f78de08bdf17bc2f487d89bdf47bc70d81c11bdd37866f08e4aa4170e5c904cf0d08a9481e34086b2a40b161c29b5203804e00643cf879d02bd480601b80751fd2243a8ffc7cd03a547f6046808f0cbe074a8fdc9cf13fe0f1c4da51f59c22009c06f91f502fe3c843e2808d011e073c0e9814d0cca197c3d68a2f14d6273c52089b50f2e10041e383c913fe25b422a832b06aa2a3c2b391f98fce47de4888752a3eb02340478183039d47ce195875293ef27dc49851f1a2f216da708c0df004e05fc7b289ec9bc338440e18de0a3df06f40df8dcca3db0c7c10f826ea3d7135414a86d115f547a614f8eeaa3cf0c6410b829f04dd1da602b80ba8bbb1da43ba85dc9e0b05e42cd85c50c02180c2ac8f04a10b0ae48424225844a089c3c851e58f22089c1fd50238a8a117c252902309d51f6e032820b0fb5478e08e889ea3c314042838657231d477e0458547114d3b1e18a81ed1f9939ee0a883969cf339e434c869f1cf539e6763869d1cf1477608582f50175476e0f883f1036147662ad84b2a3af0c5c1798219059d47562d18a56a3a71afc36951d1a39203c404783faa39f14342858dcea1cb439424e50f18a82130c87884a2a39b130c25151cb8dda09d28e4c091064203c28e3c65903a9471608c811d1b81470e29680bb0e52161244fc063113d470602e8032a37f1b143dc8790908b211420d51bd869a1cac8ddc0ad060546e6185820d05b60af28dbc26f003a02028dac1ef025205fa8d9c5e72363156425951858aa646127e0c1dd1f8205aa8d7c1f107e20c8421e51ad87e23d028d5c2fd2353042c05d51a7883e0ddc1fa51a58cca02d40eb51a397522bb437f8ba0a33f467c22a51a18c4a3c3a8c1c65b2305467e84886b8a33b01340404e35873e38d28cdc58d0c1616e28ccc14d07254536331914ca32f05541c951958f120e4a8c9c65b0f9d464632d85c4a31f168c325518d824606c2414c82911d5462e2ce85c4a3131c843e75187821a16128c2c46b095d460e35c86b308aa424422851818b8a1e1c7b1517f91ee241a249c05b09191226244801f092545f608680baa2f7149c232848aa2f3231c48f47ad8f5a3d8a8bbc8b10a2d45d632a859d0b8d45ce1158396a2e30dc41fd516f8b3a172a8b6c0850112452a8b5c371072945a61b88392a2cf05e43dd8606a2cb0dbc89951638f760efa8b0c59b0b913b8e77182eea2bf24648aec8f90e1d455e2cd85c6a283239442951338f7605e41df51298f3e1f3a890c371221b0b2c1fd51098f061f3a53fc65709ee) (ReplayFast.packedGroup 6 0x4a1e15c8ed2a50b13142688db2a507135426e8ec0a503084449b4a9d86222a72782c7bb1e0949fe545832f13f549f639487cea4f709e4921527983ba081a93bc025002e1e74247523f835248fa929c7b524a539d673a84c31ced085626d84dd1d91084e10a82130fc549d625d8db4a4e71e2c3c28602a4e31e7c77b526f92b207fc4fd526d862a4052727c66122ad37ce0ee8dbe9bcb379472781c11be537960e181bd1bc949ae1d383151f8149a639580b50a75499e074802524c9478e0f191e2a4cb1c9c3908500a1e7004c00290f2a4c7142424852618b1a3df292fc657225149762c685b6a1cf11648734e9d84be20540b64e4580de01b40358e4507463a7292dc7af0f79496632c81a903a1495e2128452a4ab19643e7525380da01ac2198377078949461a7824aa49f01b4035836f078123463d188d11ef949362c68f7d0d42232c474524b80da01ac21583baa49343b41825247803a09b27dfc7f31142130c7df50ef83be43ba922c6e50f21490e18689368fbb1f7412c524185ae48fe1bb83f6a47b19640eb523b88b212e424e52398ad6416682c88b8a46f007c012802b00623b542e452359e4a12ba293c52708ca13fa7d3c1df08863e9a919c6430f7d48c67c8826ca45f110414c8336a45b18ac0cf522b80c607ac403411983d2046486b52298b4a489e2398790a44b0c4412f522183d205b2344c65709de1a2290ccf550f2147d63cf8f10a29315e435a50bd83a643a409187be9eab155c38b84730a01184e30992069dcf065426f864c9d47246447c87089d2f220446d86309d1b3b9c71cc8f911b138de03580690315385e3e1836d032e3d5262fc6bf0d82317a705c8d3038d376e3dd87909abb05e43dd89e69a5b197c35a4d1d8f6a10ac3ec49e78b4619248c286068b671dd42d986d2938b10444e249df8f9a27260e981d100a602ea4e3c8b311f5271604e89bf923222c428d49b7878624224cbc6c10e11265639580b5060525c6310917492c3015c05f47db802a26dc04680910fb6265c4b882ff068e25824b8c7db12e200524b0c3c912c125c600c8029049a25061a384548fb7005468089e712761f6c4b0493b811a02441a3824305fd1f6e37f89de802b005409b89ec8b0b42f403b40158b0a46842c291fd002a264c4ae893b0cba25043ed8a5e9283264c20191fd12ba0db40cb897112822a224b8c65d0e463e2c691493b808603840468029011e28bc04e893b05722a246c78a5f032e376c4a3c73f04e924ee0468091011e377c0cb8d8f14bd161600a836d0086024c0488137132624ec22e8a5f128e28bc2c28a890572139471b8d5d23e9161609b801506da24ec4a3845d14be264c046808f0b0a385c4ae4585832e1cc42c249478cc2251c8a48a88928f198422e8a5f1326100c046808f057234744a381970f3225744da815b03a9251e15c866108ba297c20187c5011a023c48c90851a3a215c209819712ba0754227815b065626d453b823505d524ee09b8993080600541b687c5008629043cb893b132a25c44df8a89151e29ac07180d50b0e02444a385691441270e3d286c11ddd26fe04980910e461c7c35d86c31dde1e945404971826e24ec5358a411326288430889bf118a23e44b88a890e5e29dc37a8a8092e30ae44b8870a937f26542db847d14ed26f64da813b12b92656049808f0b16163c87d8a5e927704dc4c98015008624ea4b8c6c10e6a2a024a3c36d057242141cf8e38927728bc5208a6b01c6038406a808d0056006404880291442122c2c0856308f224ec7518e0b04da0b7c1718eb1053e3a3249dc56308f23a5c1d18e408ebf182478743d18d7a1e5477741378f521ef2023c5671efd00563e2843f0126023c4e78971080648644e489bd138e11744e18797123e231c7b289c5002a466c33481350c9a194432c878f128e0e4c09d8994802b1f142018797123e231c49d8093011a020c047860b0b1a3de42db85b9008e04d40e78947027604dc0e181bd0ebe379c1e882b708b621e400a49bd811a023c69689471c2e34b44a389c912e2100c3e2808d011e270c3cb8f65138a26f40ea813522f2466a4dec9c9138a19ac31480e301be1a544e180d50056006433289bf137a1604245856308f23b12696c1971eca2724314897108061f1407180df011e1a544e28fe70cd6236c696891ea43346844e752178c4a3d8a30cc6190f591dde3bb870a90e319744384ddd85c60722691c093011a00ac00c87231a45376e6ed83a31bb947d61cf90849ccf202c72ac8c70b6d391e33285369c2f198c0e94e118cc24112707c2b91bd31afc3854d978f8a247a6c9c6690ca1363e32987da90e31c9c4384d23891e14e2435c8e710d534060468091069e487a673c13503a932e632d861322ad25b63e388310391250615c8d1c90e3024c04685770a6d1f6e049808f0cf619323afc0911c1e1d7c0df81c11c2d1d7e707808d012237240de8dea8bdf1394384459989ca18ba2cbc58f0b711176049808f0757195404b42558d7e0ae4272870e823f21bc46440978b3a193a021c0df1c2247d412a802702fe48343e28f6512ba273c52f840506da065c1f2888300861d7c3e340439c2209548fa80df004e05fc2f78f6512ba10144e7836d241a297c0cb83e5110220bc43f885710fa21c40b083ab0086072422a832b012e0bc44c983470512)))) (q (q (ReplayFast.packedGroup 6 0x21c04280890f861f1452c89e30352347c17c8cdc93f327c41f5891712f627e44c4916d10b2215c45992fb148f44bc4e849f993e20fac48b866912f61e64043808b010a27e48b68a65148e246449588b11eae44bc28c863312ca11dc23f898112fa18849774a478f861f144fa898103524be24fcc3eb0cd225ec043808b010a214c42c8f57116618cc897851912ca19ec52a847f146618847878a5c93eb021c04580891a521c5468f49f187d6245c334897b010e022c4fc872513ea214c42c8f57116618cc89789f113a319ec4b24917880e4c2c39289f88e27267c48b871322a2291c203840113a1291e389915107d6021c0448a4713f22744392836713ea44c41f44a4787d625ec3e6808b010a461c897851712ca157c3588a4b0e4a291a8c3c8b51162216c97f4a4787d625ec3e6808b010a44bc28c851712ca157c3588621148e275c4be930310ae45b2389c97b0f9a022c04291870e26146428b855f0aca1ac43108a068e274c241f592f50f32022c04488b112321c443898d5e93eb0214044897522a627d28c3d30907d61d3c4bd850912ca159c8c3530987d625ec4a989f9261243fe4b2912f21fe444a984c7cd0d66292e1f5897b0c42292c51d515192f614243e691510352192c326878f0b520fec38a93058aae14028a8c3eb12f61424982896522a24c22985c407081a25d2503ca07147e291e23f8a46a6130fac982896512f61e643e680870116021452c89f90f86101c48c891f1162236c28b91010abe28ec983c6210d6145463e691510e4a020c043808b010a022438887130e8e1d147538e011cbe45f408681a1002e03c2982c3eb0e9e25ec28486970ace44bc45892fb230f1c4c8c352fb8f3229644fc87c3080e24628c3c08b010a022438887451d4e461c70049f3846a27d248bc99f07d625ec4f98965225e22c445a885b25fe22cc48b856725f54bfe98192ff0e4a278a981c7990f8a100448c52ffa5fe4c06200840d12e54bfe3cc89190f8a4be297ec78907e94bee21292f6a5f3021404489dd22a625ca97bd1f308a54bd6207840d12a61c944a152f1881e10344a149f3933e1f344f986b2a2ef10348a9c23505dd27ce1f5897b0c4227cc5148a469497285404580850aca11e428b88af11863cf430d8a4a948f022c0428a0f0aca11e428b88af11863cf430d8a4694cb276c4c24a298c1225ec3cc808b010a11fc28c88af116223dc46185bd0b6e1dc42d9838b123127ce4bd87cd011602140448a3b0e4a25f451b840d046a0bbc8a9885893b71c94537496592f6022c042808914ca1c944c18a61081a08d417788591166146423d8a0c929f145c2b289768e1b19ec4c043eb94521004203840f0e0e1d3c4bd8509010e022c04280890e5a0fac387890b1166236c89785190a2e157c386894f12ca45dc4f989db0c6a10942c887d90f6629124a7c94f1a5a29828bbc7cd08fe25944a689db14a628d4882c1a9257925963e686b48e1b101c043808b0cd218cc50186ff0e19258e3c48f368e1b1f5c38689f3223e2592386c67b13e2447c4b143eb810e022c04487750d821afc1f589dd13ea1ec421287d90e1a242c45988db225e18d4501ca0314c128a604580890e1a1f043cc863a940f187c507847f140d288e8bb891892f725ec3cc8a230e561c8c4c28a6f081a1f0431d9104940719ec52a497b810a022450192f112f61c9c3918a831316289e8938235081a44fc486497ba5e202140448a2912f61c8411a840d144e4bce1779141224d4bc6394872b1451280e37e92f325e21cac50152f38112021411a840d05de214c47291270de60fac7ae8a870e4628b2978c6fd12ed46061bb83bc935f1f348c0499f8116021497989af0e421c9c4d6899f1352449c48588b325e21462979c9a90de60fac7ae89b2a5e311ec4ce52ef8b3a4642976c31904e54bae016801b0499200e4018001001a4392766cecd04b926ee1d189baa5d33e8c03a52e78f1e0f02869c03921a5244e14f8912a5cb42240c952e385b60cca879c55706461c6c3a647dda1e61f72912c21124494b863d985a30d1617f296fc68b231d4b7602c815ea5b711fc8e952d9881e104459252d7936a29dc4ae8a2f027611fc68152d58cb6171a964c6fd25914b4e3dd87b909613cce37e86f9194d085610a8f32a5a3043c1b052cf87f60bcc79c52cd96fa30dc09d8aca842b132410a52cb98964b263818b0ca58f31ec23f8c62a58b1bcc961c6fd189948ce09892329e3301a40848f18a58320540b552bf84160c5412b50e38212438a95ec59d0c954aee3c88fb725731b1c01952b788c63bf2273c45b0a16139a79fc21f1e7d4ad618a839d1269120e07e80728093012426686d109054ace32f927ca15f077c85752b19842182c60652af842e09d2956c2cb06014aae17a92a980ae02da953c01f09594a9620392a386ca3bba950c66503ad4a7e33085caa53b1e043be8606a537163c2db40a1918223ac354403f807e028293dc20b24f54a6642182588a4b009400b852509193dde7bb86a8a52f18a434a52958c8a06ca357c6af0f9d20d60e180f710694a4e79584a49bf702140458dfaa523176c0b3528f89aa136c75f528d89aa35c2945c6570a6d367604482110fbd02860e180a09b371b6c142830d020643f4252800d0026490a6cccd991b3a12dc6cd5275898249d2944c3a71229) (q (ReplayFast.packedGroup 6 0x38144bd85091c0618ec00f85010aa637fc0608d8d009e01346fb83891b9118ee052899f07d623bc4bd85090aae257a060c0c10002130c31d807692bf02140448e03133e1404018846508d6093c6fe8dff1bee250e25b8a0f046a25da3d6c085011209dc4ed82491bed18ee060808501121fdc45e89291bd50b4e00e801f05a203bc28040c7933e0fac477832312f614241688031260902964cf83eb055618ec063810d0f9a1ad4084810b01b61c343d6897b0a12022c042808912ce02941698ea91d4e39bc34e8983144e2982169c0db0e1a3cfc16882d30432250c4af49738eea18d24b3c0c10002022c0448961017e007402a82d11d523a0c7508da91d4e39bc4ed84cf20b224a2063c70d0f5a25ec28480bb00a602f43b487cd010e022c063840d260226144aa91271302242c46d86352202162c2e5897c818f142405d8055009602f40dd87c10f32030400080c70116021404489671d523a0c6d489db1cde01cc3f9883904061a7451149678a1202ec02980550096007405e8f3f05a20c8418b897313b6259a4b9c1bb01163a246d08e271cfe3a2c14190d31cd525560d4864c8c77267c1f582ab0e1a25ec28487cd12e6037408685030a0200c400f846508e2192c31d8965017e07342e5899f12f6142405f89f52602093c4e8463b8f321ca40548955081e18ea4b9c97b0a121f344778769017a02ec00e801f00aa25cc282850101de152c16889f5260227424fac7cd13e706a44f8c64b0f1e0fea4e8c97b0f9a02244e889f11d0e3a1435a8e690d3a298423f8a3493e327c45078479146d27c611a89f093b708cc117898493a3021c04580850112146472d88ad116a06a47e4885b13124be2477c7ad0e1b25ec045808501121c3420688ee9313021c044913692e7007c029916f0a09259606d80dd05a200c428042ab87d6267c4bd808b010a02244a182ab0e1a23be537823505de2164459851908f62852155c99f07d6250c3cc808501121f044b982ab12ca08ac3e3913f11dd2596044808b1d060214700879912f618ec2848989017e014c4b24989811602240438e5f010a38040e68965871238ba155c973133e0fac4b28799128618ec04580851e7e0aac06d82d105a6007410c895f06ae042c6fd8df904fe276a4afc087011602144af8de71bf225d61f8897492bf25ec28480870116042405f8989039a0fc44af42ab933e1e641f589430c763cfc4b9896513a21d5c89a8085011637e40438de703e637ec0418e0704f2276c155806913c715744efc32301e125d604580851c12381c6fa8453088a27cc4ba49d19e7e25ec28480bd01760074025805500a60b44190831712bd262672b8e5313a2259e15589da92bf06ec0458085011226244e882ab12ce257c97989db92ce08d44af49d193a236841418e8893a309e413e8dae931339fc7498e2d1d1e39b46d3828d21a525ce4cf83eb0f3225ec4a1863b0f821424060800d0002032c043808b010a02242aa85010a0600c400f846508d6191412789731bbe394472d8e5d017645f48d581091cc239646ca84b7051a01dc3f6889b093e1b048af497386460b424b2c79912f6250c31d85090e59253e2ac906e8c771f043948a710c76449a4a1c40d0e1a23be4bd808b010a1eb44c29127121622cc28c847b12ed1eb64bd808b010a1ca438aca71224e242c389c8b30a3211ec50c470d95061ca44c443eb933e25ec3e68087011602241f587130cd21c3438a863314b2250c3d6840d25ea461c4c481a90cf625942b381d305f202a40578e5f1cc215548e147ad928622c447788b510620fac043808b0cd21c543198a59129e254c4e883eb12f614243cc8087010a159c48c89e30f5a33744ef810d1a55253e1f5897b0f9a021c04281c9026a04ec51d859d0b8e25c430489650ace1a824a1c3eb010e022c33487150c662964523897a8e2b0fac4bd87cd0116021446c88b1225e27e2386c713133e25ec045808501121c9438a89db0f861c344c08a55128608d423f82ef12e61462386c99f0e261c544ed89f50e4a1c341f5897b0a12022c04280890c8a1eb46af8cef129e02f48c3810b12ff0fc422949438e2a1c940428089130229545198235228a250a4b9c85b11691eb61f5897b035219ec8c3912f12c91c56392870d0cd20fac3e680870116100420692f512e6280c45688b11eae23bc319898103521eb44be859d0c9e1c5421283f88f5b0fac532897b0a1228a450389650ace1a84305897f0f5a2642503c7cd0d72074c08689de94070fac532872512f6022c0428519128627c623f897c93b7267c3cc83c3129f1f344cf897b010a022c28c83eb225e259428b855f0aca250c50386b89287022c042897b0a2e157c1f5912f12ca1f3448bc6210d711c361f5897b0f32022c042891713e2292c392870d0f8e246442d88b122da253a386c3eb12f6245c4f889db14961c944a189650f9a022c04287c313ea1c3428c847703e6436433d8a03036611fc09185cb14651c3645a885b22da1c324a1d12f116a20c442d911322da250a525c9db13e20fac48b897b12a6292c3e18a590cf643fa525c3eb12f61e643e6808b010a1f1c48c88311162444c4fcc51712ca157c52586b893b70fac48b866912f61e64043808b010a27e439289db13c6246449588b11eae44bc28c863312ca11dc23f8a5914964bbc51d49e38e4a) (ReplayFast.packedGroup 6 0xc42834e05877e37fe0f78129036537ae7678f59233534f61e38bd694e310946f54a399c0e28e41608a70955b2abc2058b74950718242fe4a718566137c6f584251d0e2ab43cc8a71155a3a1c6f58437084a0acc26f85570fa6141c73f847108e611940568dff0f9614ec089830704561e64541840f080e38145614aad9d0e389c6f584250566137c5418aad1a7a1bf45d04e879bd61094742c4331d0736345d34e7f8a0e00948e44e79832a0fda73bd1790b7539ae2b48f769cbb1b0470c443188620efa703c2c10f36155c7034a398aae28e272dc5a70f2137ee2c791011eb216da69ecdfb1a562df25b5c05d091d28e616080930a0e009451c8b6b1a7a4072703c50708e611c47034e15878e2efa703c7a91bfd2dae1608a3916d537fe3c883ed0fb12dae28380250586024c5b58d3d01e136761e38bc09a7b10dc3ec878907ed2dae2bd875c958310dc5374a398582141c017801f02be11942388d3d1e6a0acc26f819507e206cc06c81ef1cd60bd4179834b1cba369c5b58a390a3e426c040877d0c0e189c0c54a398f320acc6ff8a3914e32afc7034a399bfe1e64017801f02be0acc51c84071a56327c2038d9d15b528e65608a7114722b1a6ffc02f003e057c63e8dfd18522b7c6518d9d94e204ec0ff8d9d129238543688e5a96d7137c7138ba716d637fc5574a398f32103c09d8d2b1472305a737d0650a3e1d72736cf4f11ad39ae1f8875d0a3e29ba6ffc40b1a562e825b5cdff16d539762bb90f69cb7209c7ab91011929394e46991469bff2db45b791010d7e457446c4d3d858e414c4a842c1858234f2694c7991abd0b067298657016a39740e982c120ca34a40ca82b309be1e646af879917de37fc5ed4d29832a0acc6944e538cae02d40e982c11cb6397472980b509de191c0d18deb064246bc8e482d70f6a086411283070f360d248d14e69a5ca0642160ce5d09de13cc04982c09cbf100489b4d298f322fcc2008d288583394c05a8657234a0b040e94e538046039c16b42c1834e068c73482c1062e397c7294e6985ae03c410c834d060d39861e389ca9cbf01641834e5b9cbe195c72d4e5f812613bc72e80b5034637dc0118219203a0c1a72ec6570352396e77d864a9caf2404483870e9ca311f479e4d3d9a7a3942050c60b027607fc050919a9ca70b5c07380329ca3195c31bc6370c9538ce2078407158d38be3cc8e2d827627da710cc25078e2f426c6cc2916e70f1c5ea4aad955a102c5b94d3d9b1a34f26cacae1027631fa6c6c4ef012636546d48d8d1c41389e3cb8b909c43195c8ac8dea9c3f01741834ac19c3e103c2038ac09c3f327c3cc8d2a9c37018c7e04e198f82457a704c1ff1eed381e6958c789c0b1afc387890711ee474c23e8acc9c0718446254dff880e34aa6fec40f080e2b126fdcaa308162da2694cd2917e537e65b7840b154d2afe6fc840f080e2afa6fccaa508162daa6d7c7951a552dc6555840b16e1367609d89491ec216f24a4c1ff038925164a48999081625124a4c40f080e252269ecd3d09de36546d78d9d1b52161c3ac8307043237de19182d6905307fc3548829038937d610f831f05ad37ae3ec87b121e5379e70c84411c3536be00e801b05ae03ac0d84da981b6036416b802d0361369e3d487d89b4318443058c409b3b34f432b853b09e6123a6cac65707e229ba69ec65709de02b40498d8d14dd337666e86990d3e34f26c6c32123b607c401080f09abf10046944d2b8f821afc8af4d298f8a44ea3b2c3670eca0722691c797081e04ec4b64a718c1229c434c869f1cf216d47104a7194e2347e762869b1ced33be3058b9499bb34ec34e8d8895071f048a14a718b6a38cc34d8e1e933711f44cd4a6f8f9e1df43ec4a65820248e2530c65f2179295e07b90d4949707dc8664a4783ca3eb2427c1e5109d00fe07b803e946f1f249244a3582023efa514c2871f49289e187922e9447100c90d4a1980ca3b1a50ac10121e1283e30b8f04940f040c7d947f983d61fe220ec3130839280e0f490ba93f30c347f049db811a3c624e8c4051f05267e39292ac931701946ce4989899249d24c2c4c92505260e0f3922c9303186c903497d83d2435a15dc313057524a60828928924f040c493492580ce2492491c0371245255632c895492f7195488244e78a7e139a4bbc1f3252925d608592aa92cf1994934495f8cba348a4a1c3272395243e32c91d491df03d448747ad88022622390c1f324651c5602590088e2707cc86c470d8e323d1a1f5c31f1dd1030639487210e4e03041f580dd017a02ec4fa801f0a090fae39487210e4e0304281850113ea007c05f40c192ca0b4c05d40a5814a1c841f58a71133e25ec042808b01121c944c5840d046a0bbc3898858814b0fac4cf870d014a0214045871512f5029605280c1010a02240458e010e52267c3d691351bf11eb63948087010a022c6f380891c021d5c4ba8eec8557140c280859d08ca172a060c557014a022404287cd133e25ec28482ab07d623bc060863b0116140c28089f50062007c232846b2602093c6fe8dff1bee1eb42af8517115a1b447e4898913b91eb604280891286380a31dc557018f140c280803108e2295c16a40c1933e0fac47792f1133e0fac38687c112f61e640458085018e03042af8a228183267c05283eb055623bc3d680850112))) (q (ReplayFast.packedGroup 6 0x43c426f8919123e348c42b88b1105e065428b81cb0c9627c40ed810508e20acc79f82d30a02397417682ef02be14f493d8dc693df04ec74291d293830ddc8d3841f0f5e3cfc1de42e988fe241c48588f711664b6c17485188c7b102469540c7818e195c59f8aab1f8229bc5538abf0e7a13bc31e809309be27046048c0b167227bc56149c1818e2aac55390d70c7a367432b8b3f1f8229bc55f873d21ae13bc1e3809309be2ca45df89c11587403c5614b3f835a10dc3258ae98f0e1f62561c6bf046a1c248bf8bfe95572a9c063873d09de024c5c58735171a268437b8ae91722369c21b80f10af6457a553c0c70cae3f0453790d70c7a2e7c5538b3f15552ace1e38ab2954f195c7e08a6f21ae137c553879715622b0c54c840d14752b0e3cb840714752ac655883c715852a9e54a8aa108122a9c3cb8ba389be28ea5cfc0c70c7a2e7c26f8a6f1746435c09b8d8c9747195c86b9065081e1e5c51d8e20973f195c8b69065174d2bae5d18b9f0eba0d5c37b8aeaa2db29bc58a87970cae3f0439a84df2281457e1ab875ca28328ec5ce4ea386aa113a6fcc7b90781191e323879098ef1e5c8f84c23812a0bc25ffc6bf23a611dc29d875d012a0cac384914105e12cb61e38b2c97fb168c5e7c7bb02f218025c1c34508a92b5e3c783fc86870d5c1a180f08ee73cfc8c040c78c7a031c5378773157e435c56b8b8317820f1c6054bb9826e30325c1c79909be2e0c5d9c79914752e0e3e0873509be2e0c63b4ad78c7a031c5378773157e137c5c78b8b13e71e5451d47738c7a031c53790d70ee627cc56b8b3f95660f1c5624ad789be29bc0638b3f0e6a101c8af87c10f2e2e0c56b4b3f95862a64206915e93e71e5c0638a6f09be2a545558aa71542102451d40c78cb227cc39d80c68ee729bc86b863d1bf22ecc3b949c78a32271c36947738276103c26f8bb917fe2cfc3b98c22977304ec20784df179e2ee41e38b2d0ee702743b94bb9878e2ee25e7c3c7179d2ede23f809d22d92ece31e8df914de435c26f87c1081e1e5c48f88b314762edc595809d0a3211e45fc83c717652cae59583c716752ede5db83c717f937e653787351bf22dfe5cf8ba30dea2dfa6fcc4df162a06ec3cb873522be2e763e08b9d1bf22e0e3608ea296332e0c58c84111475461e3c487bc9a5711fc3cb891f126234ac45988f70a320b8c96d49f38cb227ca86cc58d0b711dce3cb823508fe436428c838d11621dcc48c517988e2489a8b6c13b081e146445788b5118620c42dd91470b1606543254b158822102c58a515f8f2e28ea8aec8f725b5450e2af875c9f7f1ee48c04ee3813a3b8a52cc09d123e22cc28c4a4980aa02e231ec0931f7e3f8431e91431492419431f83fb06fa296439d8501004a40740789151860644ee086875c94b303640768501003e02e452c4a499492435c5379137972244d67d98c0c90d721ac1c64e8591f623f443788c722760e32524c63d1ec229bc7428fbf0c7a3f848a18f61086e29245379135158e3efc31e8fe122863d8421b8a49226a435c7d28aae9493024c329873b0a02009452451358c7a29bc7df84df226a44dc610513594de435c26f9135226e45161e38bcaa26b102c89a514381b603bc19f85010606007c05c48939062224c0ff840b07f60fd40ca8413221e112c04a832b060544ee3bc85baa26f1f043cb913b184a30045ba847f081e247c48c88b311ce44da89dc7c10f2e102c0ff91350f8e04ec44988311292072c0ca809507f20c0c209913aa26b1f043cb8ba1170a247c48c847f1166239c28c913523a544fe08680b8a2770cac2255137a5b6146489ac22b2263025418251138c223132882cc0121ff0f1c5dd50f18b5606bc325463d8c7a29be2128a6f0fb218fc4b150cd8a96140231ec2b31f7e3f8426f90d70c7a40247199009219a36bc6c650d990da21bc46387c70ee216ea866c735201232a43cc90cc8c7b1e6c3d48da720ca0fb431e9218a1af10cc86ac7b50fb1434e5cf8e5d1739433672e8ca6a17b45e42de50bb8b1a27da30ec61d0bf941be2b18f76a0b311fc92e505386ee46fa81fc46b0aa61402804cba1155a36bc5d34fe18cb23f060d486369f7f195c16089f312893ece1e38bc29f5b0f345854fa5878e2ad27c1c3c7179126b657683cb16c52516160894501d2024c7b084370e7626b27b0d2fd0fb13d6e88483fa9ca70fd40f881b294b30c0c182834b049926b619489ac928b195c83284ef0582024c26f8ac114de10d43e784250f2626b44a28a8514e628ee3e086bf1d4526b680e91bb01e1254e043808514b226b44a98a3b16e2394c8804f599ec2466a7a3c7b30f21381e06d80dd1c0d2a8e2028aa29e3319ac7bc4eed91ee474a6fec0930b8a171c232903e96e337f45b84b698dfa313a5b2ceed16ca0ffc5b441598cc2121c0ac4f058f2a2e82776c40708022f62774c9b11d8f39844fd4ec58f3226c251ccf5b07d11d8e09d8dea85830b0451c87629d530c5c16b4a6d91aa29b2753c40708022f6a744c01f049928e67448a389d43163448040e9804a03a2749c5a500653a3e2de85b7071216ca745c47d17013a2605a866514de0fc40e940e981d2141a743c4730a0d28e61608a390ec539fe32e906492e7231c47d47638aae0c8c703476192e61d843b1870f1c7218d24b9c92b1c323d5c4b94e0785ae) (q (ReplayFast.packedGroup 6 0xfe40488b8a92c7258c64e4e158f861f0464c4deb97922f145dd8bd50cd63bd26cecaef079a2ec2691c31705a12e2e2128f5106460fe21e2c37708661ed45c583c499cf0fd43868790993b10943ec4c9392563d5c76d4c858f1e1e1c21983be98bf11942804c1f8cd629b47674c1d8c1e3de260cc14f03ad223e3dc888e883f107c8c04c178f5e3e32609c5510b0d30460ca82b30ec1302e3788c098ab612b25e6c1950c691dce1bb8772978f3d140784b718f3224c448c8f4f10ae0e34177809519cd2c6e0ca8b1986ee10cc1fb4adf85662b661bb843307e92b0e3e18b1894e30ddc21987b50ee5145e2b3809d0a2d270620f8450928b1e1c7c6450588ca14121feca71158503061fe80c10f3a19544a2859d0c96422c4e04945818225145e38945018219544b2c72720c9251606086550b3a192c0d6879d12ca25145d380c112f625145b88ad90caa1e7486b927d0e6a19542ce864b032a32a46328adf1852328c5af8cad17aa08d44cb86bd06ca254c41549458182251458d4aeb881a2a9e11a8aa6928b03044a28aeb178f188c2494aeb818219545754bc1974a2e845dfc6f517012ede3ce90c49767103454f47738ee60fd25d1c407081a2d025cfc7b90d8e1e425ced14518412e3e7c18c1a97173cfc1fa4b2d87f60fdc19082d096372b145cf4b038cc6053c2e54aeb8e4e3e2a4a2c94507fb0ff456cc0c1158b1e743939096957f135c26884c51d7d2ace3c683f4954f24c44a9cf4f11ee0e344a986d2928b03042ce86550c9606b44a2879d12cb25943e744938caa167424949f58c42460a4b2c42512c9265e04e910e928b03042ce865512f6192c4cb894513ea2ffc26f8bb2954b0f1c5974997818225ec4a2859d0caa192c4fa8bff09be1e643e0892b11ca1cd44cb8ca693eb06543e084df1e0a2c9454a8aa513ea2abc5d08b751e0a1f045cd8931123e40240ff88f7105e07140e3813505c6172c23b91d2954b2abc5ba819513822e145cd809d123e20bc8874aa18f6e1e42249c5c522ea119424949f58aee4c1a4e0c9c10a0200c4012801f0c4237f24e0c54b260d254e23b81350b95251639480c10ec719547c544818c2e321a1b5c7b925750b0630485c681d319542ce805d00b2172a060cbb70e4e03a42408b8f01820b043cd8ef7128a0dac4e089f517820f24581436b9816155c283847108e60dac6ce448189021d8c5db872705821e6c77b80e901822afc2ab850708e211cc1b584df0f3228ec70a8c088ec703a45db872705821e6c77b8aa5128a2c6c2088b8b0c3b1e545d143fd8e76140a1b5c79b06ee1ebc3c842c1890203a460682c101d2435c7d9436986ee0ff2160cb9101d30dac24090d70e6a03040748f350126137c553879b0f52369c39d8aa1086a10dc283850301e21874018802f003e115c232872705823bdc4a9857b049e057c5b88aeb15b20da460f8c1918261d8c5624369973a1f0c559813b06d22cb25cec3c7178d2b666498c9d190a1d8c56c4aa786d6120461480c10e6a435c1b58ba70f2e32a46568bd519321af43d287c30b1e4a92550c0c10e76140c3938aa68903030424082c1173d0dae0608aa106d62edc32e86b4962b395447d4ac18b1e2ac62c68c809543435c39a80c11e6a137c5db872705821204560879b0f521cec77b85070c3a2a845ff879714761f043cb8ab10276103c5ce892b11ca1c241e386c117992a8639a879709be2a548a0461d88e2187254acb15152a10245504ac1977e03045db82c10aae120486b879701d2137c283803108ca1cf41688ac11c4228ec5ffc407081e103454c4ac18e4e3bdc3328f610f062b048e8857b16512efe0608bb705822efc240c4251ec2155c39e84810a0d2efe0608bb717420b04393879701d2024c26f85570a0e00c4232873d14760b447b0843701e215ec5568b298cca3e12160c727018203a40498b2905822b0439d901c976f03045cfc5570a052e7660e8c111bd6305a5c6c40d123d2dfe3048c768d9f1b3c7774b3988fe31da595c61108fa16da594c66512890dae2a5836a9633163c63b4aab883e22761348fbe870b0e1477747df8812247a160c945058226523bcc47d17f5120601882d086d715dc28143698f2e08d44988e291c4a388c7158f4f1186150c0338481071a1de41b583690b721f7c2e9889d24752a9e2ab8e7f0a0527d61aa8e6e818f0d8c1fd40c189be031c3e487cd0e521c9c0608b3f154e18ec4b28425157e31f45c88bb318f118f62ed8dd88183031c39387290f9a1f2426f8735154e18ec0608b7f15be31946548bb716bd030606387290e4e18ec3e68b3f12ca10943e48aa7018218f4555840d0e4e137c56d8acf0f8234aa31dc7cd0c7627d2555c7350f2e1ca426f8a9f16ba2d044fa84070566397231ec7cd167e259421287c90e4e2a9c39484df164a1f045c28ba10c7a2dd24b2c72724ce1ca40498f610aae1cf44b280f0954f1ea46d3873b0a023d54238864b07de1e42169c2b3220d03060dd87c1018e1cd43cb87270182029439487cd09be2a9c207892b11ca2aac1698c5f0e112aae20790d70f2e28ec59584251b4e2d6a553c7c10e6a1e5c3938729154e10445558d2b16312b0e2128f60955706ec3cb90d305663d842128b9c954f06ec39a87970e522c946d38425162a4502537c42505db1d5c22742d3813a04ec20687c10f2e) (ReplayFast.packedGroup 6 0x2dcc178858f026e434c70a92490f662e2c64e808f032a068433486910c62235c46c88db11ee23e43f48795123e10345d389b10d7e4be46f48f4d09be139417082dd17522e1436987530de6199423b855f174a14cc3a58fbe8ef304dc8698e1524921de2178c13721a649243d98b99081a08d4178877326010bc68698c990d7e297c52d8e150f661e545c58c9d03421a447a68c9b25ee24c448c915d1476157c3a888f710ae316426f82f120921b4a5b9c137249210942198b731d072d045528b2496e710cc09b8bc7182249249848e8316e62e9a741c43321a6104c2128e8326121e542048e15126234f447b86bf262208d41e386d308fa2ed2988c735177e2e9269ecd3d17514c2621290d31c2a1de65ba8c29081a08d435f8795126223dc3bc86d29d0738549808e830b1e1e546358409065e1f7c3f389191a56231c4488857089643fc611c5b70d3e47e22dbc5b90b6e04d43688c23254143fe87f8b84a6032e3c5cc52b1832a45128e5c47f22ba4c5c2de4c6b8dfa2fea174cc9b211e3162172c6bf183630ac8478c0109ca11fc69582e90e1e0b841724c11978e434c63587b30f2a04dc5208b5318fa28f463692491722103411a8c111716109464e81a10d223d3463f8931123228ec97b88f710ae137c272855f0ea2474c62982f1209311dc33280950a65304611a840d0f2a3034498891911ee215c1e391d3178611dc56c8c110566137c27291531206314c04a8c7f0cca1c9c29c4fb38f2a2d4c63e87df11b60dc43cf822b1e72065476d863518a61994980908f18fd37ae70a87951bd61afc5af9311193137ae750840d1c5237ac5974ea19262247c98d88db1fce2f225e3d11d178d37ae98d88d6978f49245e3813718ea308409b8ca319062e6c6f58a71179537ae2c686bf0f821e543d392a499df1e9c7334bc7a5623ecc9248137178e33bc6f5860b078e29c45e24deb826e33bc53887951c2a2e8c48f88c7171e163c2dc8135078e4bfc6f58195209133be3ca8b25172a2e645d384090fbe19ac69588c711b645145c2919b032a19948e54bc7a5623ecc924813703522c646778b73026e49247d992b119de2e8c0d48b190f2a1f0435f893111ee2f1c11a8b551d422cba5e3c13703522c6432c92b11f664b6c1e38bbb139e272c5e3878f2612193a677c1a916321e545928b63172a33bc5d384090f4e16343e086bf18ee3bbc23f8363178e2e128aec7950f824572958cfb324921e5409b8c1518522d045ba92b10b1a1f0435f840d18ee247c498847f11b64c6c6008bb106ee2c645e381951fce306a987c73b0d293ece09b92491f6630325e3c1a9178d3ece3ca8c6916a631f45c884090f823ecc0ca81a9261e31b27d9cb191f654bfe5d88bd5165e2f1497f8bc8a64f1e9c1b2880aa2bf11e479e915f0a3525ce4b991d2a27b44f4289530b8cc606a42ce8bc70c9e0564985532583522e2a695c7c11a550b9617289c6a6471f043ca9301147538ae0168e2aa64302c495053098cb206a42799308a63f0d943ca931b263b162c4a94b71846a0d945b8531b86ca1e9c4804ea186ca1e9c7504b6f8c16416258fcb6f08122c7a98cc47d18ed34ae2728d2aa62f04d411583949bf737ec8e953158ace3dda980c4df065e10243ca87c710b60bc404a891911ce474c23b930123f14c4e23b86d2a62310349875275865e112c93a8dfb12054c3e7788fe6a61b053c31185c69677101c2068b3aa6134c2471251e5a3ca2cb2985c4f31c494c260a580b103a94bde3f3891125ed4c1e0ac84851c494c1623e8ac2a603157c299521592321afc90a52ff9fce236c3ef4bc78cca4bf47c58b2d07f60fdc0118321086e2f1a97ec68d09de193297dc55722f2141a97cd10125eb38e4384501380de404a979c435064644e2978c1951fcd025e33181a9012d4bbe2728512a2bb45744984dfb84563c9a169c4e508fe4a6c6fd88c5032a23e416983fa9b4311fc6d052e58f4e3bba955cb2d07f600b495552ada18212d2955c0310b5a089294ac32724611f7e3e087dea50703b42c0527588260acc89c52698b4a3d1a924c371233147e6197840923f148ee2d28790a45b24c4461922d0b7148e679c8f26a4673bc48a2522f9eae18c2916c13507253dc623c85630c223dc494d522780ae075290dc47918ed48662b38752a40b08ac17851f188122dd25c5c425171547562aa8500a39704d40e851c388f23cf28ddc3c718290f160bc83c4818f1b0472e87e30566031a8d1c66923071ecc64e517f8b1e13948b6c61108f2158c2db851322bf22c446251458b1e18c2608cb1918222b628a0c58f1db5107e8d38f3f0f6a107a647c7c30f82323a883c2b3012a0bba869c68b121d43165d18b7508122c92635c7c30f8231aa832cbcb0c222ed26cecb81173618445c84af79b3a0f1c1e48af69f0b023404980d501c648126d0c58d18ed2db67c28da116d9403e71283f4859b008c11482cd01e13e167c28c74a01307448da818c9f7f02ac0784f8b811e00a45964f85988e18346414b6d98d2183c61d49458cc6053c31189450b8d29b67f3866b14d92c7658e840916d93e0e360870a972f1f0c3e08b969ea3056c1c949ad935a2dd27a2c3f707f202447124e7f811e02441fc4e6f8b363d1a72ace25006638ae0d28b2c9c532d5c7f38b549c4b0df41bf80329c47023c04681d49717))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed43d0879514762d7c5a08b2f0d7e4a9251dc7950c761ea470a8ba312563d5c284877d05d21ed416e8f8b046a28ec0ca81a10c6a137c58e847719063b1c6084b1d8f2a24644738c7723a631f251dc2dd1f160fdc5968435086e1f54011899b954a34b2166c63b05ba38ac7c582cd12de266c09b8ba314762d4c561847d169528ee3e18795174624ac7ab891910ae38a416e8f8b046a28ec0ca81a10c6219a486b87d9086a34b47638aa4947718ec16e8f8b07ee2cb41fd8f49255610d421b8023056647243e48aa505de02542ab8f16933725bc31d879505ba266c60d8d2b1c2a32646368b5719021f7c48c82350b1a231c42b85b9171e04d456c910721d1266e8d082dc92df18ec16e8e2b1f162c745c9899b12de0b365c58425193a114c0d083f50d0a3cfc18b870d05a2008c0188219059a2a942d685070156339c3e48f1693371df43d487b1211e26665d286f3175125be58e8b9312de2e445928a3b1d162b0a4b7c63b05ba38ac7c5865f0f36259495581a11bd2339c3c88435133225bc5918b87172e1bcc590499985ba1e6c7c58e2b0c764aac6f48ce7086a1e4471c8999134210244cd8ac29c73068416e879b0c763e2c5528b87172e1b3400e848f1a5a30443428506972f0b740d08aa50d8e39540588d2d0d0a3a1c950805b18212e4e88e8b930f5238a43d887a90f3e423c5cb8b610de62d725cbc7b10f521e7c8478391072604d45cb87c30f2a10244fb8fb29c53163c2c88c68972f2dec6154b938f3e423c3e187950f7a38a45428a3d13f6263c93f858f08121f7c48c88c71c712e1e7db847318212dee3798c26963b18ec16e8e2b1f1639e45cc8b93172e2e1c3cd87a90b1a4aac6f48edb163a31dc23e8b7a9db710946734e798c7614243cf82e91c523dcc52d42e98f521ec417486f3192d38a616e8f8b1c5618ec3cf92391bd238a271cc8570b6d38a63cf8791034218ec7c582dd25e60e4c552879f02ae34b43428e87210e30426f4c1a10f0e16b40128fb708e23044641c43506460fd2608c65f154a14cc0558d2d0d0a03c2552c5790ae203c231dc2dd1f16197c0d4867b07ee2cb459f89551f8210d4011863b1e924bf4078441f8f1e4c1a1d0ce391db50b7620f82dd026e327a16ec137083e0b7465442f1832a324a16ed11d083e04dc5528ba105ba0ddc71042dd883e04dc5ad8aa505e232545d082dd07423c8464343a18f8210343cc892b1eae3f9c1d08e7885e3107c09b82f117412a961b88c10883f04dc5528ca3026e2a9420f837117361e3c16e866316b20d8c6414aa59bd22a9409b841f06ee2f5488e83c7185137a6552841f06e204dc5d3486b846a103443591d2991f1c2471c863299071afc3e08aeb8f2a2baa552c2dd1e422a925b8c7511f292a9616e86630d7e1f0420f837706c61e5409b8aa5264a2dc45978b5516ae1e9c2c8890111ae2a9c7144b71826e1e5420f836306e20ddc3e086bf05ba2a943c7932516e2198c5754b718cc62d8c5ca87a71732164448088d71fce2a9e0ca8f6a954b04dc5b8841f06ee2a9409b8b7117460b7433186bf0f82107c1b1878f0f2a2a9a5b8c2dd0cc6107c1b8878f026e26d44d88ef5173225ec0d4864f0d1a4c2c0a782aa883f2dc420f81371945107e16e8f211f0e2dc409b8b59081a0b746f48c91191e320c2c8841f17961e9c951441f883e468a951c6bf0f2a4a8a8f8cca50dfa311a649c7c1192547963c5859f1815468e7c38b71026e29c45ce51398f6e1e44824c6c525713efe5cf80329f0f0b745b881371ea22e6a750c4850b9537ae018824a98233d4416e483d917a20f25b8c2dd1e4244745388c1105ba198c09b91991dea37ac0ca8b709bd72e8c3e186290f2a37ac7c3823516aa16447504deb8eea1afc6f58c8a9f0f1f0c3148ba30f2a24c497f931f23752dc609b919918223bd43e182dd0cc60fec1598f8717462d7c5b88bd49f0f3bd43e181370d7e2e8c3ca9210954b2a945a04ef585ba1e7409b8795174e2c945ca8a3b0cd6164477a8b85211e3d365d48ef18dfa2e02608cef11e6e109460883f49de329c48cc8ef105ba04dc6f48b8e9de30b7409b8b991bd306a41fb879d0b3a25ec3ea91e49a57306c2048b56984708fc123803298230fc42284bc7a1fe30025b9c7bb1f0d28ee5d191f08ef31c9c29d47738b4a1b1455043c58b4a46fa16ec2dd026e327c5ad8c7919521e5c3e09249174210341e28b8b032a06a464a8ef11fce45148d18c86878b04dc5ad92491742103465487c1193e1e5c48f88db05e2325471083c516324bc464343a188663882178c1a91632388216ecbc721a60b7464782f108a204dc65186bf16b21e5461083a117362d6461086bf0f2a2e741cdc39b15b10e8689c839b8566102490842f185ba04dc212843324920b865ce8b9a85bb2f1c924813716e60b74592845116820f1455242dd96e604dc5e390d31c2a304492487b30f2a0bc416e8779081224c448f88f711b60e6c69582e1074208d41e391d308fa0f145da43a197522e1484787d90f0619a495883f687372e9c1e383c517a90b863ca90d31c2a102448c88570f6634ac1cd823512060acc56c90ff0cca0b821cdc4091a561afc19787950b1e2e141d0839b0ee62d8a1d0c32f0f2a102448c88571262230c2c78c2287371f9c448844b07360e8477742e188124c8a16ecc11178e) (q (ReplayFast.packedGroup 6 0x48ea979c305060e0cfc16b52f197f6183460a52e58ac6313295cc21716e5357e15c8d5ea5630dbc8df52ab85720baa72dc7b71cb54a8e047809107f545b60a5805e8787158c8b685130ee20f0a941c7bf03a5472e04991caa4ff07e41fb4af7834e2bda91cc317059d48be06c928286b703ac1ad42d584320b528eec1f10f7d472e2328032a347059c00488a6a0eb100483a4ba7974e2c92238c47109fd458e3c783929c4f1e64713511b8aee45f2883c17916e6458c192826e9d6b15642574eb18f7e07426edc36f1bb536c66d88eb1097a3ad287fc4bb1b75062e0b9818aa1b747543274ab19c522ac463650938346192a745ce8b0eb9419657e8b050c222c2a811c7b91d0e1e427f9c46324693f062318f729f67292c0c44fad86ce42127c5c12d0f212e9e5b382b9174d3e1e3dd8e5a828f051c0194f7386e60dd40194e8786f23a1a7b5c0571fe53d8e5a58b590c222d4a77ac1f703213b6e76d818902ee1efa76dc17303113b1e2d18b229d1715442c04e8786f600ca73cc54f0b0139c6193826e9cdb158c3544b2196422e6a72ac1a303a12f3e0bc8bcf0bfe16942574cef99de3032723c0b51c8d38e60bc83ba9c5705341cb4de9a2ce189a6d1cd9d1a7a0f1c6c6d065178534f65fd8c0d0c223082695c441088639c2401c067100533be58283cd17213266315902298230a7414c82891b45049609281270f212e1e33290da964719643244b219f5a3082427c211109d2b662b18ad895ef16ac3254ad988f2184476149ad95ee26b251dc421212526d63928b8e935f02a41a683028ebf16a4280441fa23a107a31dc47d18a1107e06386090c76107a276c4ed1e2d18ee1bb8f8b05ba2b64172863a89db43dc2768f1c8a4314843e7441fa492031c30482dd0cbe26d43af898f132628ec4d7841f0f1e171251dc5b716a62d543068b4a936b4924063875f05ba16dc16e8609136a2c84862865f16461e3c1b1878305d228ec3e79301046a14b471486b303a6075c3348195026a18c4736838c96470b745908ee91f160b946418aa496430b74304865f0d7126d616e865f135e1e3c1b185c70b8a3ba409a8477083e2a2443589b4935f26bc591475f8ebe031e59082dd018e29c432f8f21029e2e1c607d1b503a12e660d4864e972f0b745c7c65f0f9d2e1e0a7818c96bf2d7411a8ba4968f08d41198ae496470b747c582e507ea18ee191863b16452c9e3c48f62935f10dc21a843305ba197c3ce87cf1f162c8c35c8529135e3ba2591c65f154a1ae2590c2dd0c42031a58ec463096129be2ba857d23a125ce35f87088eab1bd4657463b80460b42178cc2307210b4e2c7858d181d031e16e865f018e1e0c16982f10f9e29bc31d42cd88fe0b3231dc2dd0cbe1e0c3e7908f06ee0dc41b1878f05ba197c1748e15226e2c746c6863b0eaa406a31dc7950d7e2e3c2c7897316aa2d4431d8b2e92e708d44b9847f22092c7670a8795170a2e9c5b18b9908fe1afc2c78e670f4a1cd45d242f1818e0b4c3c182dd0cbe2e5c16e82f10b6f197c4c042f1a23a0ddc1b883630f1e431416e82e9147636348628a3b226a38543ca8b8f1c522c8469e893105e21f1c19788c310b616da51dce150f2a2e645d38b9516c638a43efc6bf25c918ee23f8cee85e3163c35f87c10f2a2b0c498847d168e4c6c59342e98cf629ea169c2dd0f12485a063c79505ba197c7c580c70fbe28ec48782f11c2a0b4c5af8a8518ca326423f858f2536230c1748b1d0c762e1a58ecb5f0e5a44a4498840d174d0ba64878e1516390b4e17880c70fbe28ec17482d316a230d423e8973045608d41c88b8485d30bc43ef80c714760b7448782e91f16197c52d8c11164618ee2ba857d0c7606841a280f10842114a591c72d22522c8a608cb87018d2d5e21290a496472d5c62c8b99081a08d48ae42e985ba243c70a8b2305a62d4460082e918692e5e39687ce96471e546958b5718b224c48ae88c3046a472c5cc42f1818e1f7c51d82dd121e2d4c63e8c5318da1394591855f187611ec28988af11ee0bc48e9490f8cee243a3efc7df018d2e4e5b0823517512e1e16e8b238cbe406a4b9c97325352c866358c2a9637136c65f4a3b8c320b723efc2dd1f161a041728c83214a109486b86190fbe3ba44cd47df8f3e423c86982dd0d02429430c8e1505ca3e2c64184250f2a34b42af8aa513f6263c8fc8a8a8c770b7432f8b2d07f6074c00e91dd08a90e6e917892a85e308ac11a839117210ba6204930485cb10dc0d083f6859b11f461a40c7a23a0b3431d82dd0cbe0bc43be87a90f9e1cb41748e2907361d3c31d87a91c2a1ec43da87a10efa1e5458e80c705a60b943ef88c70b7204d41c990fe818f30346298c7b08121394649892b032a031a174c7a91c2a1df41748d2b18da368464042f1859a28ec09b82f107372d4c5af82d316a10bc651d82cd026e38a43e18795163a1afc1788383174624c458d82d318020e6c87f4b1b9c521f0c6348c532636324c58d8bc2963b31f46148c6508122ce2178ca3b059a04dc714863b05ba3e2c3ca865f05e20b4c5c28c0114561e7c3ef87cf2556236c396819503422c72178ce2917223034629879f08120bc49554b1d8c6219a44b74a3b859a18ec09b8d2b1c2a31b46408da118b125be32f911a859b18ec284896f059a1df43d482e91c52447431d87a91c2a) (ReplayFast.packedGroup 6 0x1e743cf93db0c2213749648ba1193e32ac09d8adb21d21ae438a85770912331a9edc79b18954f663418f1aa7af1e6c3ce93d718f21e6c3ce870118754f5e3cd879d1609339e3e5878101c64c4434a4c8f89ca323a389c36705720fa21f9c3f30e26339a9eac349060d4f4e0548306a7a3194486e8606a79f179c78f53cd88662272955c40325554f2e16383faa0d7007483553c980a602fa985d30b00654f1e27b8954a78b1ecc34987d8a4ff07cc93f436b9d0e0daa238c5a308e14f0e215844ca783166c9dfc7bb02f2180a9dec6530cbe06ca084c7cd0605012e0258108a2fb01548be4a638b36298a9ddc05b0b893d4e92e858d1ea54ee62c88598a76f05e40c753b58c8e0fea9d9c72505960fe41fa878d025e25dc38f53b18246049c32553af8cc6172a85fc577217d4eb63e581d0a7570c5412e53a98db64dba9d3c74d274b15743ec53258a9a12ca726d32f0fb11d863e087609c3b1e5c3f34df19be234640e18cda9be307040de8cde9bc7378c0e081bd1be1378e6f181c31c99384e7098dd0884f044477e802b003e03c404084272649384e70e81bf1c254e8e5868aed046a2b92117c22f04622e829d0c70119554e3e01d938ea73f0a6c03d539d807601d29cdc79d23254e661418a34a72f00ac2465395844a0b3a9c9c1f107e2432a9c8c2251e814e3e1468072a71b20e4103538b8226160a9c4c0d901da160a9c3c12d02fd245e32d8916a70b06c49bdc01b26f54e0e017801b0e4612329c0c36d07c94dfe0f981b0a6fb0ecc226498b8622262a9bdc02f09194dde018802f26ed4de60878454a6ef0e047db4fe583ba3f947cf4f9781120c2c16d8f96a6eb0c2c19b4e9187463a42838c10520e14dce10f831f04d912d62a9846b09693bae1248eeb26e30dbc02c8392a6df43f424f936d801a004c49b529988ca47524c5c98b25314dae27b90faa6d3194c33d864aa6cf0c9c13953658caa4b7a216c681085a1ada5a7c17903211a8e33586a2969b14fc2b64b4380ba093a3d5cb51169a1ef43d58b4f0dea2d0a8c3d18707214ae67b9803302860e4a883c36f2572441a9b1c42b08a14d860ad8f6ca6bf1e3c3c48600a5631e7c958535d82aa0e5a9adc4290899445e2099116a6b313f4324510f86da10148878415104e3f241f2526f80ba472a925c68b1d8d48563ca9214a1732f4c61383c7174909c67c88270a12f00e408d81bd01fa06749838074a0c7142c0245033874642e273cc11100d207e48194e6b8a8a117c24e4e6183c6059a515c1eb20c5268608886ad1cf114964d081370a4a492c4e583c9145625a2533c567125928ae0368069002e008c515824f055928ae0368069068e0aba292c9a1026e49bc3cc852514ce01b403589fb078e101c4e59253078227a43c783630f8a499c3048a1d26b22a147308a2b1cd62a2a515c9e90f8a28ac3e6872914e6263c35f8aea945739844f489fb080e1e743cc935b0ac6425c515535b8f8a3dda730c06b00d239829acd3590e622a2a9acca1d26aa01b403786f925f229f29a6c34b049d4af632a92bc93434d344d08f8f13614d362d7926f80d601a409b86270321499e03580690321445607f80769fcf06542f04e9b8f121e1c0d4911514f5398674d926e8a4b14947f387a913621ed47304fe78f5227ea7e9c71b0a013a6e0a7818894b7065c7f345e186ce10041f2452594b61ecc29287a90f6a272c526934d147a1e8453385e11d353a461cf8e908bc316343ea919b117e232c1d185e09d37296c29287a90f6629349a6806f00da189c74d47d580d601a43ea4e4581fa08047e9807494b71ea43d98a4d0f6229f424d8a1c8fab04d40c445258f66299c3d487b10f6a293450e8a7d1396126c2928e450faa1142292c7a90efa1e1c07280210cd219ac52d86550c92192c3e792670a4a0ff42e5814f03614d5e09d85bca49f1ed4927535580da01ac3c2c78d0f0a0f029a9c7c506ce1f8a9a8c5db0021299e09b8a66a69f1fc403a534d947a182c533530d8646089492052a58dda39c290bcf6d04993eae1058fab257d25262058948955b38cc556441d83ca10724fcc3a313f12e1e05a8b86973319645cc4bff8cc64c3254acbff1529276e0fc89da95ef196457b518b8caa462a782c7991e09184e32d86128f5f1ebc90b526b8f324a924e1c7c1138518b63e1862c8a6b019493545338a6a1f34299534b873a4afa513c30f100e218c51350e5899e00f403a4a35908e1fcc039800504b1004651a84c31e522474008800321c9478e04391e2a69315dc3978500a68f013c7ba53458f2a1f9a9a1c34d067a03c2994c65326514d062128453069a2e2a99fc243072110b6852842f085a1544078933d82261152870d0e10899122e02d848aa6770c8c64183f9025e06ca96ac62125a94ce6204832f08954cde3e284050fcd456e39d915aa66b090c793533389de1922998c451265f10bc21680f0a65b10b418e8452a657188435953298cf61ad2992c34108994c8e0ff86a2a63f015c02d81cea62f02340498538a623023c049864ea1ff261487f8db682fb05f43018eb50c014c2e7438f86a5e305c41e04ead8f7209a46054109821202ea739d2f1181934ae6958ead089239ca941c0d925054c2603f8e8aa60f20743f753058dd61e4297fc58f0b754bf60c382aea5f31ee437852f78e5e1ce416b523b8f76))) (q (ReplayFast.packedGroup 6 0x3c6c0b781889e371e7c1a5879b069e50dc1a5879f25d64bdca1d833f0042009c80e943f288200bc00d874f1e36352c29e877d0f361e743c0848f1a8a133c87287f7117a15b42b7850b0d2e352431385550aa6181a78dc78125ee50ec19f8021004e4074a1f94410a7a1df43cd879d06a21ca43a7803b23d62a4478d80750ab61fdc30388bd202e189a119c79b0f3e312c57e8233170147ae97b834b28760cfc0108027203a50fc017801b0f3a123c8f58d74a88712f46bf5441820203f469c543f8042009c3be879b0f3a1e0449090350aea189c0b98606a8774bdc038834b069e50eaa1ec79b0f3a15d45b6543b8f3e1e6ca1b818ea8731a7c59052f78696006c1a8808125ed50c63be87830f361e7ca184cdd8f361e7c6c38cdd164150de0b889aca5ef0d2c548879f25d632fc00d802f0f361e742478cc70da2312a78dc021004e1e0c3c08f1b03ee07cc0994a9186960d44548943725ee1d646ba8d7f09923334a19c05101014fa68f691e706094bde3ac921d286650dc54887cb0f3a0d4419f8729199a35d49f48489285e0c1497b8536a86f135425d8a91286e1d646bf5437952250cc3ac8ccc946f00c400f8a36a86b0e644d6543395220d2c1a8808100a250cc3ac8d74a8670d2c5488351010200743be87830f361e7c1a784d10eb2361c952818528630f044d64a91899a0d2c548871524ee50bc26d8cc6a85f015c4de52778982136c6644a918e52157c3e587830f3a1e7c1a58351067e2a44244942f0a6e0c1438d927708ca155c810848f003a50c416b52f78e361e0c3cf806f0ab6118c4de80f1215a007497b9431a4fe0302548c7cb0f3e33a426d8cc727da02046a2804d1a6a0a4c0eb8d030712070c548542f8f961e74244805d0a6e50b6232848e9c13102c7044d9f85260a746cf542b87f607c41fa4a258b1e28943175429825e06c255cc40b07fe2ae2a13c40908162a6aa12c4cd1d91508e00e94218062123a4e8c1ff13a12a862cd8aa0a83f056c3318e22a83b0534711541b830e0ac2a0cc3ff06da10548f75417a12a4d3472454158126024483e51c7811a023c8e34e4b8ace1aa270cc2b91c31279615c89e49c0302340488e4a93cb024c0468091011e02747008ddf09ca065c4f25095811a024484a534d803200a49a6824ca827261c4e852f589ca4bd4317493ba05a24ec00a541184d20aba947c09d0a35487e7e48ed29c930234048921e9c2713249474ded9bda07047244de59bca384aa07c3470029503607080df002a10f2909c789242546567878187232a1ef2a04cdc50da2373a850c0d5214145c67e5849ea05b02440479170924b24948168982a43b50247ae8a770e6a48745475409a81204dc53b86f51441502e2d18650a81304dc5405407806200bc1c053138b161dd498993aea80b090c715537f8f821e642c884e52636241c38450fb805e16a487d937f0c91500e3958ef69e8b00cc0d78f44a80313bc33c864892ff25fc18153ff8e560cf49a18aa509de3c5a4cfc2cb133e4ff618293fb821602e29fcc24306014fde1d18fe49bd31ad46f44d318886110469853f58d3a07841034fe9997a112466148ef9fd223ba9f4c4d509b613246ba93e91afd4fce68080149aa30f1c5da4d1195da2e843808b809a1f343c6a883a31a21343e1cf839d1a1d4fc63c180290122006404692a3146e00527fdcffb066d4fbe3cd879f13594fb63cf804f049a086412487c90e2a3c3418153eba686114a9f4c05d13794f9e2958488a7bb04ec5c253d78f361e743cf8c3b170244ee09d8acca21713946b946b18afa1ae233fcc791c06327a2dad3d7221616d433f84c509ae137426886090d6244ea9ecc79d1aea33346bf93ad80a23fba89dc609026a3e240c6879b0f3a1e7c0bc8da2937b1e747f746b18d6201fc2be8ccc8d6326f49ee87cb0f9244ec9ec86b0a27704d43ce8577091235c43e586b30bf2063233fc9bd026a1e6c3ce879f18762e0409d8acd0cfe1f2c3e483572276075a33fc60927ba1df43c0867f11b2276e2ad85fc91b303b43e4854f1e3519fe30493dd0cfe2364075915a8cff18249ee877d0f0218040bb915a8b6b182409a877d0f361e7c3c089bd27ce16d433f8c511702312c962813b159a1a0c62393ad13b619a434d86990bfa12ac2c38d38a75b1824501c07f0325276e30493dd0efa1e743c089db0bfa18046be84a9095605dc24780f100fa017413382ac93b718249ee874b0aba236607881f327591a0e3e592068cff4f9c2d885b50c121f2c3cd84c50c22137433f9207193d19fe9f389bd27ba09dc09a87cb0f361e7c37a86fd175232bc652813b15c21acc35c90e9275a19a433f86830cee025408681951936160c07886310a4614ac5c3826711b2354c6b88cc716c2215c2fc89db081a454c6898a031add4f9e3cd879d27cb31e49f1cc7f27c31bf461d53df864e0aba4dec1350f961e6c3ce879f1c4626f452053db8f064f6a9eec77d0f0201ac0378602a7b74a8c021510b826a1e6c3ce879f172a31a409d8ad30f3629346438a510c121f2c3ce8b6d18821bd437e86b30d724eb46448c8d03e61ce488553d7a7b616d49eb53dba7b61e6c30493d70f3e2bb409d8a93026a4f729edc60927ae4f6c38093dea0631f2c81853df826a1e6c3cf8b8102762b349eec7cb03ae1c540c953db8c124f5c09a87cb0f36) (q (ReplayFast.packedGroup 6 0xebc1db8fe31ba240561948cee9fc7430477e4fa182f2150429f8dd11f333c7c6e94e739ce604440c94e739ce6064a79dc2571f4201ea739cdc302f205c40ba806b0732033c29e8dd70886109c6e885450a92374c6ec809301e20c9c191831d1b8e37246e5821105022aa47cc81bb12ee3702213c4271dfa4adc9929237209e39ca78dcfb7238138c60368cd5271e01cc6e28035042e00f40198fb71b9d37c60ee8de9830a36fa6a4c7d71b99350e22482069a8306146eb4d3f82fe36fa571ccd5003a00c411182211a7e087c11580dd0222043c6e582ff043e372416d8dd71baa370c34f803119aa12b42f886b7051e2b8a69fc5eb095a0374040463da11a18f269cc217054209ba677c54919de3762697c00f04ad346e08080769a330c3c6e6456f842e485a083c1070ea215ba686c3230aae1c6c87985010a0600c431fc63f24fa0b4213cc2db04f20cd2685d2470101341e044928099f702240458dc91ba6152c8e44cef8a8a15046e98dd5012639e2673c51d1b9d338e2fc8f1e8b0b0004005858499bf27e46df4cdda02a36fa66dc337197711246e14be79e1a09ec6e24b4d8152075a573c3570eba04441584a37946e36dc2618ec2946f12dc25e8dbc839b1f040e648d98572485241ac40306da47ba406c72906964fe22f5c5eb0bc61e422f8c5f10bee3e42139c80d04e514466a58d450a223382406d2af056116d66068ac702762dd22b6c5fb0f210cfe32c909284071bb48ec41cd8f861f145f3416f8cca14c2051c0a31c62143c6ea40a38a22142c6e94045808a028c0e68cbc808b1e6c3cf834b069e26b410181cd0f361e7c1a5834f008a05bc51b8cf90b6a34ea0b7cb4d008b0d2c1cc8203039a05bc3be87830e52061468583c1077e20d438a8d2f19f21f2c18281d723b634646f88fb5101a0112101c34b06a246720e6c79b0f3e0d2c1a79435067e336c0c4834f0696028c66d833f196e1d6466693ef0ada01b40b7877d0f060d4439483bf040623640e693e891b309ac95242038efa1e0c19f834f06964fbc1df856d069e0d2c9f7875911b201b457341cd83ba04143ce879f011a0af40e681bb19763ed440988370406423434e8cd099b70d2c1a7879b0f3e26b41a5856d11b20cfc3ac806d0efa1e0c1a883bf010200749528ae795ce07e42ae8f1a95cf1f2c3cd879d0f0237a241ac04f16410cfe46c856d01460d2c19f834f05b206149f78183076632d4662844303be2b9c65f8fe3164232cc01a883495cf1e7c1c4829315cd2a461498afa91b31d643e586b90ada01b454888d90f361e746c6817916d923663e586b906960d441a793ef19ba05d40bc8f1b19ce2362548ca91169b0d2c1a8919d03192a46548819096431e7c10b824c8b6b16d45904a9180d60d3c1a580a327de05d478d81790f361e7c6678a37287a50e4666456d8ada0d3c1a5806b0f361e7c4d681750e763c6a2dac79b0f3a1e7c2da860b19dd28de03587cb0d721acc2ba81f71e35248e2a0869f097e15ba2b6c34b069e50c2119c1790c4d028e54880a3069608ca15ec05302bd067602b879d22f504763ce93e681470d2c19f834f014603f407a8d2f1fc6337a051ca9101461d643ce834b067e0d3c16c811d1a9635d47f182f300ba33c451b926324010476051875902de1e743cf82d9023a067415e8d3519d2248c0dd81c325ba340a15ec34b05e628dc3e5879d0e520b6402e84910a1214dc15e920119bd0af63cf834b00ba093410b820900461e741798a37092214240b782d90e9e33ec96e920119ca338c66a8311007201d43f687f7109a22f415e89290ada2d343838cf5019e336c78e8629212d33ee3ce834b146e124428487cb05b206ec0e9892319c62d3445c87f119db0a1c03d4b4d8e9e24a42b68cf50a7a07cc78d419d8f3a1e7c6978d4519c2248c0dd81c319f6066e02d815e823b028c3ce82fb1a8a015c8bd80a305f6351402b816f0f3a1e7c3a78d49023a01d401c8cfb02be02d4244411d8a7e1e743fb88bd0ada142424440a38eb20d2c19f834f05b21d3c23b803d1a72028c17d8d4b099e01d43f887f7117204743fe8d48823b0d2c17d80750fda206c6a582f51a8205bc3ce879f067e1d3c45288bd1252353c2aa811d033a259c059815f12ee33ec68d819b0fae0f7c6a1411d8c52191408e8d1a833b13fc30285030062115c6a3872f04de150424f86db1a7d04760ed879d0f3e01d484b87ed0fe633ec40d883900a6057c0dd9071033a353408e81831a19028e16c834f067e0d2c3ac8d39007a11dc0b787cb0f3a1e7c394874f0a76028c6788ce1099e0bcc51b80750fee22f44948cf50aba1ff467684ff0c52191466d81d303b6425c96e8cd48ffb142c5a640a382de0b64548803d01461ff46a540a3807a1e743cf807512461fbc0dd81c30ff64b740518d069a7300f46978d391fc6133c66f87fd8ffa028a78dc79f06a21ca480e9021011a4d3418247fda69e1ff20b7cf1b067e00b41a5877d0f0605bc090834f0f3e1e6c4d683c104de1b541cc812325ee4bac017801b0f3a1d3c3ac92a51e7600ec1488233091e405c2679442a02f34947d48d129e771e746868d1b1a96351c7da85410986439c40c8d45117a418479d4f1b869605bc090834f0f3e1e6c4d6839902464bdc97580fd1a1634646978fb500760a447948a910fe601e20b7d2f700e2) (ReplayFast.packedGroup 6 0x334c66b874f0de6370c43c843f088e0d7c77782d9041e08ea43cc10127e9211636d820b1b860774034825b108e3ca4422816b1f3e11242ed91c51b963764047810f2119116614984991b9a370c0ee84591b8e1d944238f2919c605aa3b2c20b17ed11666e181dd064a11641518dcb0892487473c8dd90bb605ac40b887907a9116619281111b8607748508f01010239e46e7801d1bb2116413785db0daa4a4c0b5449989323754149820180ce370c0ee8541020a1d946e3839f0886104c42288a1110e205c409888b10f220dc49983cf040237241c3821f063e10640ca808701a60c3c6e582a31fbe39c492086d50e36374c260845f093d10660e488271f92397c20c48879b860774033816b1f3e176c00491c51bb2034c04781f3061e372c087903a908b370c08281dd19a6335c794883910ee3ed410083cf081e25b23b2c39f041609ec18a8257108e3f547948fcd00123e7a24cc39f1b86110c0ee84991b8e082c13d8315108a095a24ccdc308262fe46e78f0104ee0a8c6e5844d0932105e081830f073e110c11581dd05b20bfc19982b310be2174430881310ea221441c8fb5079e105c10083870ec9126613b839f088612645d78bad0dfa249c1ea887710c112660818277073e110c0ee8269093237241f583d921de221c43a83d48933019c16d8f97166e126459e4bf99b86110c209829309761b4457d8bf905461132879c39f1b7d439e09f8dc49dff3bfc00f8080a0ff41fc0b55097a30a374a849d0c1095d40a690e86db20523742838c3df033d41860f48063074e3a747e68fd11faa003c12f4e9d8012002c74e502f8b0e3752812c1dd03be3e2e6df83b31b99076e04486ed1ba2019c07980dd01b2036c06a81db1b1604447228dd51b86372c2a0875106160b6c1478f95066a219445e8df11246375a0edc20d04561bb46e886d501e6037401d84c9052a01dc87a87ed0fde1fd46e9884d03b620fc4318dcb06160b6c8dc823b066a1c1ca04875108ca375428e850083b7044c6ea81db0a823d7e3768dd083b7370c0898dd501e6036401d86d5011233543768dd1142a173c0ed83131b9a1b94375892f1b7e338e2ed8e72925f0ecc0bf812b1f15076e030892f114e36fc0ed81df1b8237341d991b48be3044c6ea853f0a82150c6e98dd119c637621d6c10f1b1600ec6e181131baa03cc06d81dd1ebe371c1d6853f0a8217c46e98dd104de09d425a82770732173c0398fa302d50eb6079810f1b16370c7af8dc703ba00ec04480dd01b633548178dd1204a09bc13a8277073201cc49787ed0626203c6e6816b075a0ed42e792aca05f370c0878d8b03ba01840898dd501e6130c00885db273a37643f889331a91409601880dd095d17c666a853f0a82150c6e98dd11bb217c425a4f5f83ba0c445144d3f8b9e176c69f4f0983c2370a703ced91da2374436a84c909451ffe2fc8dd88bef150c784445b87e21c8403781f90ab247240798cd508b6372c0878d8b0bee28a46e345f787d60d249b991ed0f720eb4373879088b70fc4390855903f2472466a845b1ba63c7c3228e070bee1efc38e8f5e88b740941f887210ab207e48e480f30642018c66a808b0a7e202445587ff1bae253c2f38dcf239e12b422d84e9006236a638382d68fff03cc031853f0116034c41c83f101221a7c3ff8207037610fc8ed8da9235e006c01786c32045409603191851d6a46cc6e9802f1bae476c0dd87fea02f22e445b881323453916034810f01e117661cc83b31f6a36fa2b7c39907b210cc6e6844308310a4626184c71baa1ab46eb4213899237642b78dc303c2175c2ec8fb10c820e6403080f3052237341d98dc7050e01ec3f988390426229c00582568427078407980dd01b2035c6698cd71fc6375434e8207088e24ac1098bf78db6096a148c1e1110a19040bc81710732018407980d908862fdc7d388a71b960c540898dc71baa18fc34e8dd3040e139c41b82911ff12fde04380c90002370420b8e4507b2200e0dd81b08adf3764320856f1bb2237c34b8dc303c219ca2b7c4c902f219046e181e101e6037406c80d7100615bc6ea81131fc6372c6e3844926fa2fda2b7c69d18790a4613b82911b8a01742b7489580e2062432081790226375407980dd09ce42046e89011098622943fb807b273a01d413b82871b8a00d42b78dc689cf044c6ea8dc301e6037406c8dcf239e439426787ed0fee225445e84e70ad618a434b869d0d2a37627d3c1df061e229a323c4c9053a127c817807a8c7f0ecc6e6832707620ee4320817102ea01ac1cc8cd50126155c07880f31b863e9c6e4821f0e3618fc97d92410dca191a7d3c44303be022418980d31f4e22240dd9055082e37041ec81b08c7f0c9c10f871b21e64bec31f9240926702241898fcc8c830edc0c983b71b160314068853d02f20e643208dd50a8214fc6e88dd3210212d46e786d50dda43946e387ed050e3ec412e4641876e362c06280d10a7a05e40ba806b19aa3b346e88fa10a9215146ec8dd30d5a24cc04986951b8e1ed432083b1064e1e440788f550e2e1b942bd93a69d9b0e6466a9081264a12b46e786d50f72430401e83b11b8e0a1c76643b7830a0eda499c0cf01a20e647d08dcd1b86110c20d88870fe23f544994fe3861a0c446e590251b913e862a48e738fae37621dbc17919aa3e846ea8e731b9a)))) (q (q (ReplayFast.packedGroup 6 0x371c1868dcb018a37340078dd51b86150408280111b1601e46e38f0d1b8a09ec1d18844818b003c6ea8dc30a82041403c8dc7062a1b6c830407389323712007c0791b8e0a2406280731b96003c6c580791b8e08ec6df81f51b9a4d2c7868dc4847708ec31ec161031908ee06280731b96003c6c580791b8e03b406c8f0d1b8a4d2c1058dcd03ea36fc1d1825b0eca1b546e884b30eb2186c2c340c59b8601e46e381d9108e3ca444480c51b7e41dc1d18dc103e2373418a8443083503160fa8dcd108e21dc6e180791b8e0e7422183d480e7370c08180791b8e0a140ec80ed01b201cc2c38697018a37342228207106e21d41ce83d4818b1a5c6e1810300f2371c0fa81f11b7e471422493f680e71d3c03c8dc7001e362c1428dc3020601e46e3830d03b2112419b885f10c2204c7ea8839040e01cc6ec869b1bae06146df83a31a5e3e7a039c1f912fa3732007c00f01fa370a01ac7590b0d003e00780791b8e0a2c0ec80351ba21b6c264936f062a37345038fa300f500d60628dd3011601e46e3828b0476376400781d901da039406f8cd50c7a375c40d8ff71ffe01cc6e78dc5006a001484084631e0e1edc2f186d50dc61e4449b92431c4a0c446e591d71b91206e04580791b8e1fb43f8880f143237340fa81f11b7e41dc6e0463d80f2371c145823b1bb2137403d87ed0fe2203c50c8dcd03ea07c46df8dc10baa471473040c588d601e46e3828b047603b40758cd5230a3c7c79686d5018a373c01e84d500ee1fb47d88a9d1b921c6c79a91e10b4606b412ec22505ad031678f851d245e32e4244400f80f2371c14580ed01b2031411d8dd90a92151c6e88dd308d6003c26a91851b9e147491793490b05003e062823b1bb215246e8800f205508ee03c8dc703b207dc0fc8dbf24da3732007cfb11036203c06880791b8e08ec36a8a9d04b209746e48209001e18f46df83a71b9a07e46e18dd9123a151c2e78f988c7b076407680eb03de07dc6e08dd90a8e374c235871b05ae141c1ec90988477203c06280791b8e076431e8dcd047637640fb926d1b7d18f60fa81f103f2370c6df91c51bb224742a385cf096a374a11dc547212d05ee26a84c91b9e37443768f0682031f343ae407982f6076411d8dcb0546362c0808bf700f237346ec87f31072370c07e8443040e21e434b8dd50eb2105e07680d90b0d08ee11d81678206370a080c101101e105c0ec81f503e2281c6df91c51ba2059c31e8942847732ec080880f02f6076411d885f10c21fc441c80791b160a846e18dc5040e2bcc4268dd095e7281c6e6897d15e637625fcc74f0b0d25f60fb81f31b7e47144be4af39b861a6c6eb84991bd1213620b86ed01da03ac13a8333806212ba11dc32b082e05ec11d83331ba20ac410b8942866708ec6c580790fe20184080880f082e07640758a071b9a0c3c19992af0daa2fdc6ec85491f9a0034323433386560ac40bd423b8202203c20b817b047603ac1508dc31b8a21346e4821f1db237440338a071b9a0ccc16c82d10e36374c04585451f4d281e0ec81f503e207e46df91c525223762080c41702f608ec0ec87ed1066217403c8d8b05460a846e18dcb1b8a112408182070d2e04047688dc9109b0c2c16d8a06820308ec0bd82a31b96370c224810301d61b5413186ed1ba20404493833926ea373416c8dc903ea07c40fc82d10e3636fc6e08dd90e0e374c2ed8c98820303b406c874f0ea240ba03cc17b047621346e5829f1b8a00ec080807909923d7a426c41701d603fc9cf938f099237146e886ed255d04060398079020213542648dd50feb373c7838dd0882f105c4438bf8882f05ec134839903b20a8c15081751b8637146df8417102e3ed40b58dc10b9e07c48ec8dcd0932374220bcdcb1b8a0e6411d888b10c610ec6e6841721de4b8c6e483d907d505ee579817b1b1605d4685417b82f62bcc6e180fd00c207dc6ec81ef1b8207d46e6823b03b2036407580730fda1fd43f8884d10c640ec13693730412085c6e48dc525c624cc15d8dcb0a860b641ae87591ba940ee0ba8af282f72bcc07580e501be335401d803d1b8a373c10b826f04da1ee41d8817b1e352bce11d8af301b200740408bae9cf303b406c92a70101342e06c80eb1a152fe60ba8dbe847739e411d8bf89cf309dc075826d003a03640408bf8847739e4135823b0532372a73cc27701b203ac8db4bf9853a362a579d2a515e637425fbc1f7175f221c6df4af381d609b41cc81d902ea36fc57985db1bb207e40f98dcd1b82370c7da8887102e08ec4458dcb08920c3c20d4af381d609b40ba8dbf073209bc36a81d902d6206479488a50fe62bcc6c584c900f2001c2504af381d609b406c823b1b86372c9ad844928662bcc25d8dce967b37649e78dd295f7176c251496d810e3eea443c16103111fbe8408dce8c7b087c6e482171b8a00a401187ef0dda076c31e8dd08fdf173c01884b119c6374236bc21f1b92085c6e285cf006200a401186d7211a37642ed8dd10db31bb425846d78616372c0ed83ac8baf42346ec444783ea05fa149d21d0226154480c423b821e0a8c18c826f010201446e7804f28123714151829315f612ec7af420f8076136c68d87f7117a1fb444d85570aba374c6ec90111cd6175c36c86d7041e24a46e1420f81ba00ec26d8d1b0fe620e43f7883f0632) (q (ReplayFast.packedGroup 6 0x9f60618309022e00bc00d8021004e00b40048dc7062a0c341888dcd1b96372420d8dd508b639146e18d8b08320f6471283f11b82158416892cf203a37143eb874d007609f46ec87d30d3a15ac2d585071ba63ffc98389828ad71b5406880c319aa1e448648dd1098643d45328dd30a123d522b0cdc7062a37347398dc70622372438d8dd30e0e0c546e6841907e237041ec80211b86106c6ea80d1019a045c017869d0c56260c41288ab111a13ac337845f0b9e30246e844199b8e0c346e58009004e0c2422d8e451b160c546e680211b8603c420d8dd50622372406880c3005e00b466a82d71e821c641a6843d06f63e1c3eb84190e7e376409684b11b7e4d446e8445b9b8e155c6e9855d1bb2008420d8dd50622372418a8dcd01a203341848117005a1d1416b83d907e237043158983104a2234338869d1b85106e00485511fc510663e987190f210f3e2ab871723c105ee6e180f31b9601c408a81dd0732002414b84491f8a222c2b783cf1f3e3ca43f9817b00f50f3e0ee8117000647144018fec80ef00ec13b810500e2002490e84db079e01dc80c87ed0fe60d2444288df10722ebc6e1807119aa10646e681df088621e46ec87d108b60e642b7841b07d614d61898dc888b70c9c525802d025604b4922827488330c9c0048cd507661f5c6ec87d30a86078434e86730b9e24bc11186e504e90f3e2ad820f1ba10e1e3f988770fda22140f48443215e0f3c1c38418884f47b46e4427f89b601d211dc283222905ae6e18dd70d3e157c0808dcb0cd2078435b8543020a05ac8c286d50dda371c26b8a0d24f505ae2af855b1ba605ac6e386ed095e118c6e78533239e132c617416b8116150c0828065061a49ec8ef86d5116e12bc2318dcf239e132c2b541018ab6002418e921d1c8903f6186810303ba082c12c8843108e3e7444b88e301fa37642a1922b0d3a341c0458dc91ba61c6c78f8f350b9e18a433740fd8ab6179c9e7894f095a374c6e7845720c5032618e8fd6814703f403a404981120b6c7ca40118222153c0078dd11b8601a4004921d01e201246e581030fae0c9c1918dcd1b8e37240ef844500221b6c54e88471faa20e442f820726ea1a5c5fc404980d2153c0888009243a427a007c00f08d6374c04584631b9e115c00f802b0ab2370c03480090192375429980a3020a14fc2668049236637c436a8101021e406472290210102371c1848dc904ee341a080ca011baa04140348dcb0ea20a645138af91b9a01fc84640499baa13340828dc31bae1a7c617856b117222640248dc51e1a372c3a88c3302021ae2064c00f08d611b4231802f0ab2370c034800919aa03246eb816b1b7e41ec2fc817f084e46fc22183af1b9905ae0078463001211ac31e80c98ab2179c35689a10d2a3c0c39386570a71003e75a800f018b1bb46e3400f818a003c6ea85591b86002490e801101920c241868e451b95032675a86d50ab212b42e785f91b7e077403c8dcd020a341c8f18dc908b63702062cdc30ab212b42fc8dbf03ba173c75a86d501a200441d1907e80f30e9c96093aa802309fc1428dc51e1a372a007cdc30ab212b42fc8dbf03ba173c75a86d500d2002408887d71b9a48741d380f102d60c8c40b8dc91f3a4892004c1d900f2371c0078dd5020a00246e180111bb207dc0fc81f31b7e37346e091c5062a0e9c0438fbb0ac20312008c00f1baa370c34e8543020a01e46e3806503b200446df81f503de37346e08315010e034c41c84988023003c6ea85430192362c6e181050022374403c8dc701da14d40f88dcd062a0e9c11d86d5096646142e78dd30116386a29ac0791b8e03246c58535061a372c7868dc5041637040078dd51b861a742a180111ba2076407683a320ee09ec40b88191f3a223412d86d5096646142e78dd30c5619ba29acdc1010e47140078dd50a86041403c8dc703b20e8c7dd40c98012003c26d8dd48013003c6ea80090a7e374c2a18dd90022374406493cf1bad032603c8dc7001e375400485431bb207e46e681f71b7e0e9c6e181f3238a041434f80c588863f92004c00f1baa04140628dc30012362c0648dcd03ea36fc0fc8dd90d3a07c48e28dc100f2371c1d190771fca205c2248f9d1b963c346e2820b04f6096a064c00f1baa041406280091b1603246e180791b8e01940ec831501a620e411d8dbf03ee376434e84998886081a11dc0791b8e003c6ea81050192076418a80111ba20e9c83089350b9e09dc73c40c9801e375408280111ba201e46e380ed0116021c0648dd31b8211ac0f781f11b7e373483085cf095900260078dd5020a01e46e3823b010e00040048dc103de07c46df8dcd25d2434211dc00f1baa041406280791b8e0764145901f062a37340fa81f11b7e370403d87ed101e41da082c1051b85031636a8dc3002237440078dd500f2371c07684af09664614231846d0b9e374c299808b239e05dc6df85351b9a07c40fc8dc10ca237643158c2c802301e46e380111b7e07d46e68315001e37546e18105018a362c261854104760a1c3ee423b80f21b6c6e340c5802236fc0c2800f1baa00446df8dc303ee376434e8dd70d6e12fc2e98177187900460078dd50a8201e46e381d91b86041400885db1bb207e40f98dcd1b82471418a83a712d900460078dd51b8604142a080c51b9a07c46e091e300f2) (ReplayFast.packedGroup 6 0x371c03a800504bd09be01784ad04fa37642f38dd702d23ca426c87f304dd09f6082802f095e1b5425685a70b9e04b46df80c3022e33540f585431fa2021c74e8dc11b8e04bc13e426f82ce4e7a000c027005a002466a800106324064490826f1ba905a60968dbf022e173c0b4427f8516161449a4001825a36fc08b802f00020c6418d83171b8e37346e484ad095e173c36a9221102a4892000c12d1b7e030c08b8021004e002407889211c8a03cc6ea8d8b1b8607747cf8fbb1e5200043f9827e84df14fc6e986ed0a6a10620f2c12d21e5076e411888b10a2207c7ea8211074e0aec12b832d20a904b60618117005e3354094812b025a370404381db03ca0c741948323064e372c6e68dc91b8e059c1ef8065052609bc6e884e91bb20f3c6e989830a8e3eba137c1db063a372c1938dc705020ca46e683231b9242740ed83271b8e01940948dc1065237341918dc907be084418e8dcb02ce079407780870186045c01788431faa3ee440e8fcd057e067c2a2870704dd0a4e0ed83271b8e0c8c6e48211063a372c0b383291b9a03bc0948dc1025a04ac0618cd50daa43246e88285083a212412c426f8c52141c6e941e583b6036c0948dc10042009c0f381e51bb242346e641db87b6009c010800903b603c407982931b9a09bc6e3806502523704043812d0256030c08b802f005a33543e987d70f2237640f383131ba6151c8ef862b01a6201c404885d1042238c7ce88ab130619d41ec85cf07c20b5c6e48d07204e1b541cc874d087a1d3c21f8345066e372a1f0c7070d8613ac258845f1ba10f6e01381db04de0ea46e343138e2e18f20edc26f1b8e0c4c0ed83a58ab637420edc3a51baa09bc6e3845903b63724108853d00ca04a46e080870186045c6698cd70aba155c6ec8dd303ce13040698fcd126e20847e586dd0dbe260c73583db07c2400a1d2c0dd05263734013904a86270a146e5828717ce362a0edc1291b82076c0f3855d1bb1076e29e826f1b8e01940948dc1010e030c0698809104222ac29e8117005a156c2ae85571ba237646e9862b1306117c0ed429384de371c03281291b82021c09580c3022e00b420981e508b212d441082930a7a156c2ae8557101237446ec8dd3115618ac4c1845f07be0c4c2754293896a208422c81291b82104c1378dc7025a04ac013802d19aa0e9436a90c91ba20ea420e82931b9110760f280c3022e00bc10883df1a0e2a740cf8545108618a46e98fb90a0e1c1c15f43a980120a141458dcb1c8a362a149c73f05250e960138021001203c425a882108b204a46e081e5082609bc6e3812d0256045c017802d0ad6191c1d28dd30ba60a4c78e8dc90c5241c21d2c02f0c8e11640948dc1010e030c0f2826f1b8e0194095812d004e008400480f10ad6201c42884b5111220842098117005a334c66a856d052637243e8821107be291c20e82bb0f22067c20883a9074a1aec316456d80ca335438387d10f221c642b6464788b204a46e08087018607941378dc700ca00bc095812d004e008400480f10ad6202445584b51042104c08b802d19aa37643238dd30c56260c1ef8dc905261c64383879109d6117c6e885fb0961191e6e085d30c7b141c28086570c95174e03287070e3615b64278dc88ad733542b58dd90a92151c6e88dd3079f12c41e7856c8ad733542748dd10a8237542b585451ba515ae2e9857b0e624752274c5f9096112d622c81291b8207941378dc700ca021c096812b018600bc66a80d30ad6376427485410a7e37446e985f9219212d2274c02f025604b40948dc103ca021c061826f1b8e019422c80d3004e0084004853d01e215ac6ec8861108e104c0168cd51baa40d40888dc31b96362c2228283066e1d3c2748dd10a8a374c2e986d5153a372438d82928ba71d342b7c7170fa21e42274ccd509d115ae66a85491ba213a686490ac88b30084013800901e6041407885511ba90c4e3838dc905270fdc16b426f82e209ba13ec6e70dde1e42137ccd5025a04ac016836904e9076e27583d91b51030e18481db005a09f4061894681a3375408981111b96362c264939e8187076c39f837b07320c4c6e881db0e0e09f406880cd01860c2408b802f00360084013802d19aa09bc13b82931b960c2c1878dc91b9a1c6438d83b3076a1e446e98dbf1daa04c422f8dc10ad6362c1508dc50bb220444548459091e13a48e78dd48ad73e7c79487f30ac3132403d42938012479c1518dc51b1601dc1498dd48a6b00bc01689430dda1c5c1bd8f870961116e0108027022240da189c27d005e1bb4856431188b605b20edc27d0612045c01681db0aa2156c2ae85571baa37446ec8dd3062209d41cc84c1062636fc2ed8a2b08b73cac7354313805a09f4184831104ea3354094812d07720ecc6e6930d0a690c463a481da853b1fe46df41db84fa03440618309005e006c0108027005a002466a80f106220b5c6e4830b0626372c6e68e451b16106436a86e50dda076c6e88dc512260e6481183b30c8e0a740988dbf000e3ea46e044198e9a0d5c1374311804e0c24010800901e209f4017801b005a3354712831106d209d43a6826f06ae10cc68c8dca86d31b949824311805e009c010801b1c4a0f6413e8309022e00b409685ab026236fc2838dc11ba60c4436a86ed1ba20fdc4928e72862309d4219924106d1))) (q (ReplayFast.packedGroup 6 0x24d2007c00900d2044490e83251fad002e0b38277243a370c034800b1b8e0a846e28449001e36fc0ee80211ba208040b58dcd0d3a01fc2eb40218ea2059c6e180cb040e20dc41d881310c64dd449383391b92373416c821f1db246b401040cb9b861a74065416b89821504103883d020d003e6e1800b1b8e11241508dc50ea2059c13b81851bae135c0078dd1124622e445d887511e6218c1eb8705046a0ce2007c00f02d63762005c75104ee370c0008009061a002c6df825f01fa374413e8865117a06146eb84d7020e24a46ec85f9076e05fa13ec16719b503f6186854109821b6c08388b91f963f54841400b861a059c13b8dc303ba002c6e8854109824ea2005c27d1b86077418680650ea2059c13b800b01fa375c803853f0a862cf207ec00b1b86077418680650ea2059c26b85f70197003c6ec400b9b860774186806502ce022c065800b1ba611ac2a980fd1bae135c08388b9202e3f542e7905d04b103f60458dd30aa611ac6e1921d00d2000466a8f1f230a3cb42f186d5268e03f46e2427d9b86077400486970d3a1a7c6ec8dd704fa022c04380cb1ba637042aa86450d2a173c2f38d9b1ba109f66e1869d1bb2077418680650ea2059c13b8449001e0cdc6e88feb10b909be0b38d42802300446ec42678aae0c74722425f9b861a7c6a041e58a8212dc81c41e39b8615042ae8dd909821a7408341db9ba2371c18681050a7a15746ec84c11e124ea2024c55d1bb2019c082853d042e087c6e28dc906163c243a88048833f07ac0f68f8a82db156c90e8169801201dc80c413187b243ba03bd1e71b8a044c6ea813100ee4bb2098c1131baa370c81291e71b8a0184079829509b601ec3f881311b7e0ecc6e6864100ee24cc213413181e6044c6ea84db23ce371414a807b0fda203c6e1839900760eb47da8dc91b820e1c8f6821f1b9a0d248d640a38076028c6e1412f8506059c7fc412d9b7e07a466e4117898e134c3fa40d39e0e373a062ccdf1b15030e2c1865d0b0d018e0028dd4804317646e0400199aa00bc0008dd1018a37040978131004214f42a485451bb2374c322856f0a0d00860318dd90186059c01080c9863a372a061c12d1b7e018c6ec80c9025a36fc0b68dc7074604b46df80c3022e05a40698fba82d305a404483231b9105a609681691b7d05b6193816c82f709dc03d416d80c6376401080c51b8204c4097812d1b7e030c08b802d19aa370c0ee836901a6097c13a40c983d23522010c021004e0024079810501e2153c6ea4063818a370403180c9073200b40b68dc7064a09d466a8131025e0da2064c16d1b8e018c192812d1b7e07ac0008dd10bb603146e08131025e030c08b802d19aa28ac40c88a508b23f44044808b001a37246e984a507e21b546fa82750e3a0ed43c840638042009c00480c91b9a00046e88117025a36fc0f28a2b10322294409816d1b8e07ac2ed80c51b8204bc03180c3005a3f44499800d1b92129418f86d504ea1ed41df416d82da372c0968dbf03d600046e885db0186045c18e8459113e034e0628dc1005e00b4044808b1b92034c6e9416d825a36fc0f580011ba2176c061811702ce370c44f802d0112022c6e48dd302da1c6c6fb416d818a37040008dd1025a36fc08b83d907e237341d38a2b1f9e43ba069c5570e360b5c0d7850681a343f49b684a4818b03440628dc7025a36fc0f180c3004e002418e845901a639145148d8a81a704b46df81e3010e00046e88063018614f42ab855d0aa220246e98dd91baa229422f85db09821272068c12d1b7e03146e383a31b9603440628dc7000237440968dbf01a637340b68cef1b1624546e1416d9b96034c6e68167025a36fc0f1808700023744061811719c63f42069c0d102ce03146e3816d000237440968dbf0042009c004853d0a8203c46ea81111b164a246e140d182ce03146e3812d1b7e078c0008dd10186045c01780ef06520c8c6e68dc9074e0f7c0ed816d033e15143148dd30e8e141a062c021004e002406280c981e604140b38dd50192372a062c087025a36fc0f180c300c6031406880d31e52045c016832704ea0e647cf40d1800237440968dbf0042009c01680090a7a15242a08dd91baa0c9c81a827501e204440bd8d8a818b099c6ea80c5064a11640968dbf03c6021c0008dd100c6030c01080270012154407880d10fda3e844534267818a0c9422c86d5025a36fc0f180870002374403180c30a82202445284c115f639ca12fc3991f7505b60968dbf010e078c0b4c11701863eea062cdcd000237440968dbf0042009c0048327018a14f42a080f11baa044444340c5825a0c9c22c8dbf03c6021c03180c3022e034c79481e51f3d00060b480c5025a36fc1d1800082d300bc2578001073204b46df802d01de09d41d18dc6800300042ac8dd9025a36fc29e81eb0a9a375408281170186154c6e9808b1f7500060968dbf018600bc00d8009095a12bc2e786d5000237540b48d8b08b604446e1808103ba09dc133907f1b8d05a612f8dcb005e12b42e784af025a36fc08b81690bce37640f5816d1e52059c36a80c3273203120b4c25f1b96059c01784ad1bae05a479487f309ba4e7a12fc0011baa00840138009000b044c0644001805e12bc36a84ad0186041413e8dd90bce375c0078d8b04de05a426c8dcb102e3ca40008f9d0fe6) (q (ReplayFast.packedGroup 6 0x362c0078283092a076c0108dcd065201cc03a8dbf2152023c6e081e71ce501d60f58e7280e7000c6e380890a82002c6c584c3001e0c341418167009301847c940218006371c108800b1b16130c00780031b8e0c3414181671e76000c1ce8dc680070c9c0018dd500da002490e8fd6800701b400781670016362c0308009243a0a6c3a884db01e214f4039855b1ba201242ae855704ea37646e98399033e022c0018dbf0766289c6e640038bb60c447358003114a1fdc01040739ebe1b540058d8b09b6003c0b385571ba6404445287f7273d003e0078dca80c7160c0618f108043130c68d400f8016362c004921d001e1b5401080731b8e01b40b491e71b8a01d46e8800500c501d6005816d1b1501ce007921d00121b6c6e8831d2025003e007800b1b1601bc6e884c91422003c037806d00d6484c6fc800f00de01b40058d8b1ba213246e3806b137636fa031c20f1ba9004626487dc801f48740058d8b0012001418e8dd501e2041426d855b0aae37446e99011114a1fdc008802121ea00ec6e291e7001e371a010c00b1b160a2c14a8dc723ce3712008c009243a00146ea800b1b16155c6e9855b1ba2404445287f70aba376426d8105001e371c37580750016362c0008cd5000600f401d8dcf1b8a244c10b8f1b07320ec414e400f801633b46c5400b801201a490e80210daa01cc0058dcb063a018c39b80f0801700446e8800b00f2003c6ea407980e6008436a80111ba2487403480090a8213043a88079064e03c42ab81e31ba622e422f917080e7043c6e58299004201cc6e386eb0dca043c6e581111baa1d440088dd10982150436a8dc3001233540648dbf04be041c45c88bb1f96218c25189270b9e032e4978dcc819301cc6e3810f1b9604446ea875100223744260854101e6008436a80671b8601a400081dd0192041c45c88bb116e3f2c431849f03ca128c493800d08be373c6e688a71ba6014436b91ca819300840888dd5021e372c07986d5002237446e1869d1bb203241878d4881930774260854100ce032444d88a7001a127a064c751200901ce0088dd1022237542608541021e372c07980dd01b6008436a921d1b860ea418680c901f900860088dd1243a370c0108dc70db601cc06d80dd01e6043c08883a91b96375407e830d0a821304064c25f1be64dba039c0111ba200846e386db243a370c034800900e601e46e58005063a099c6ea80f11ba61504260855d08be376424f8f0b125101e66e38011243a01a4004828500f203c42a881db1ba901e614280111ba21b6c6e18323065237246e68a9d1e62249a039c0111ba200846e386db001648746e1806900121d3c0318dcb0ea20a146ea855101e20ca46e68445089a2bd2031c0111ba2002c90e8dc300d20024002831d04ce0d846ea80f11ba610fc08285410982157422f8dd9093e078434e938d114100860058dc3064e4d9c8f68e711a7240946e4801d1b8a020404480111ba2019c079810f0222372c6ea830b05b60a3c2a08b708023002c008802100e637140318dc715c639c2031c1011b9600440888dd50ea201cc6e2828f1b86018c45d8863124e373445c8fd50042036c0b3855b00123354186820b04f20cdc19a82571b9210fc16c83990e1a10f425984af07da49a2039c0210202372c00881111baa1d4406d8d391b8e0c3414280631176218c13e4063804204046e58011022237543a881670ab6018c25740658ffe36fa010c1011b9600440888dd50ea2059c90e806900021b543768dc7061a0a14010885f10ca3f5445e82590412082c6e2804f0066018e231846b1b9e374c26687fc804304046e586ed1b8e0a141868011022237543a8827c802304046e5855b001648746e18069001203c4184832706460ca46e38dc91b9a0a1410880110daa09647ea885f25c6439a008cdc3065237340ef83231b9202240808dcb064e371c14280650612059c00580111baa1d44493885f10ba3f5445390270a7e150c1d38dd31bb236fc23584e88023044477f400f9e02373c25d800b1e02044409f8dc528122a42005d21d00d200240058dcb001e0414031400f8016372c1528dc50546371c105810f04ee48746e18069000200240078e450a7a0044066841b062a37546e6810104ce15748148dd11ba63764260845f0d3a127c45088a311c63e7412d83991a7e19ca008d21d0012002c6e5800f1c8a14f41518dc704ee370c0348005020215746ea8dd11bb2130436d81e126dd003e064800b9b864874034800b1baa0444004800f0a9a03c41948dcd03be11141938dc706463724108830904ee00041ce900104ae2aa46e088470376222409881b0801f002c6ea811102ce09dc90e8dc300d200040048dd10022003c2a880f1064e0c8c1948dc71b9237340448211153a11140ef9243108e15142a488391ba6376410281bb12ee40046e0400f8d2e003a008c111243a01a400486db1b8e0c9c7eb400f9ba2003c6df800b1baa044413b921d00d2002400880210112022c6e48dd30a96277a008c549002100866e180211b9a0c3c033811102ce3e9c42e827d0e9e304a010c111243a412a007c1670656370c224800f1b9a113401082a100e500866e6839f1b8607740b082771b8e0eec36d89b9256a01e424b8bac801f370c0ee800b1baa04440b3827700d2002467d800f1b8e106c36d83a3202a) (ReplayFast.packedGroup 6 0x44fa105c0530171082686084b0840f02541598302840b1c7c18285570a4d080620a8ed310f6112a0f6c2891b3d002600481df9e66077c65541e797f62ed41e38b8083cb19f419f41e38efa3c420efcf330ea9077601881db86460b3a0e0c02d0036092a0cfc72505960c120bdd3bd0f9d05b63938ede82d7166c2cf8eac82d305d41bb843082cf1ca41a7875c8263121c94f412fa6e242aa096c36f02a20e5208bc76b0ece27da083c0330286485a082c36f16e50406395830681fb0dbc8558f6d089e0ef402c91e881e710ac85240d796c22d642b38b5081a707cc3df40d18f32357a067ca37099e36ea066c7290e56160a065c4e5227a4ee2064c73b0d6203c2001c06d000503161b3840f046a1c4c15c915303820e32051c61722ad01ee2088a5880f310447714077981e062203ac72505961c7a039c4f7214501960198ed5090a4eba030c7230e560b72024c7c300431e5c91940138e56391a008c62b18a9003e0f881ce801b0c74859400b8a661cac79a86570a75002662592c518a1001e02b91ca800300046df800b110d000e10b8f1a8003001c0bc8009000e000c0058d8b0002371c03b87b7001d0006003800b001a000444d80030012044c6ea80070b9e002c6c584c30a821b6c251400f8002226c00180090226375400385cf01b6002c6c58cd500ee244c36a8dc50076003c91885f51ba217c48e6400f8006002c6c5800900ee1b540898dd5000e173c13b8a15001b064c2f68dd08003000c00481131baa001c079800b1b1633543f6800d1b8e01dc3db80011bae17b42f28dd11f22130c007817b1fbd003e0018009022637546e180070002375c2f48dd90d3a00346e3883301e60ecc81284991b99000600380030016362c004800d1b8e01dc3db87ed0226375407980d701aa000466a84d9014643946e28dcf1226085c1d88f1a801b1fb40058d8b050e000c00481131baa001c079800b1b1641a46eb85ed1ba2130c03d4009800e00346e885ed1bae372c0048dc7061a002c6c58283000603cc00884d91baa003c08b88390daa28d2008c00b1b16372c0048dc7025e20dc007c007001a37442fc8dd90bda375c6e58dc303c21a6c137400d9b9600246e3830d0016362c14180070b9e003c3f6889b1f62003436d825900261282006c00f0fda372c0048dc7061a001c2e7800b1b16131c6eb86db0bd200346ec400f8016362c6e580091b8e0a0c00180f30ac100260038cd502f200246e885f50bf63e444a14009800e05e46e5800301e6036c0058d8b00121fb49c78dc5042e09b413b85608013226c00381791b96173c0058d8b001237642a4800f0616381c6e4400f8016000c06d800d0daa09ca006c5491136000c079800b1b160184252800d1e12229a004c00b0002292a003c00301e603540058d8b000200240bf8399001e372c0038dc707660ee41d88dcd08820a5c71887f310ee0f52003c0071ba21b6c0078dcb061a002c6c58283000e3744000800902fe190400180f30021003e0038dd1000200240bf800301e6002c6c581131baa130c0078dcd0766371c143807b0fda1f5c109400f800e3744000800902fe19041cc800f1b8e1b6c00180f30016362c18a8dc303be044c6ea84c304fd003e001800b1b160004004817f00c201dc36a88950c7e374a003c001001205fc320800301ba002c6c59081000e04542738f98800f0004004817f000603cc06e80d70016362c66a81131d9a372c77e93251fc60c3c36287b90196371a001c0071ba2156c0038dd10016362c0018dc700f2003c6df81e91b9a002403791c91b9201243f68fb12065003e01080071ba201bc00780031b8e002c6c58283000200240bf839900921fb47d890271b9202444ef4049804201246ea80071ba2002c6c5800f0006371c14180730fdd00860328dcd00f2008403a8dbe804301246ea8021000e37440018dc7001e002c6c585ed0bf2375c6ec84d90d3204bc45c810680cb01e40038dd103d207b4032407980f2372404880071ba201bc00489df000e0e9203cc0491baa00840038dd1001e000c6e3830d0016362c141816700c202246838fcd0daa1fc403990571b9d01ce01e84cf1a35012601080071ba201bc00780031b8e0c340058d8b0506059c03080090a9a487407883231b9202240248fcd1a0e1fc436a90eb01a501260038dd100de1534004921d01e20ca46e681df1b8500860248dd9001e000c6e3830d02ce002c6c58283004204b46e680071ba201bc90e908c8093003c0018dc7061a059c0058d8b050600840968dcd000e374403780090a86151c6ea8dd306523f0a010c0071ba201bc0058d8b001e000c6e3828302ce0004004864102fe17b42fc8dd71bb2150c2a38dd51ba648747e184dd273e412c19187ed1b9a429c6e440078002002401080cf0092001c2e7864102fd00860018dc70db6002c6c5800f05060c340b38010800f012403580210a8a15246e980071bb1008600780031b8e0c340058d8b0506059c36d80d0800f00846ea854f0016362c0048fc3000e12f41488ce70b01001e00780031b8e002c6c5828306461b6c6e48a9d10963ec445287ed0942001c11d4049801e000c6e3800b0189008624a800f0006371c186800b1b160a0c0b3800903b6130c2a080211b92024419180f100d636fc039893d009101ce0f480751b9900860018dc70016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8455d8563013a146c37a82a1115e2fc447b872f23a62fca403c1551eda198c79086ff83a2075c188d1b506211b9e7b491970f123e345f546e586e6465a285c40f106512b633185cc87530c9c13a433188764f12150cbf50dfa2f7a136cca916d232c2111c85b255508861108c5127422c4a110d2c925961bfc57e404f80a226f4231804f0dda2c7425780ef04ea08841118e6f2841013e028804f010209844de846304d248d41bd8b1d1d6a4b4c5319086809f118c02889bd00d2035406e8e87095e12b413586e710350046027821705422c84040826d01b634e400887b901aa01a4403836f21820ea2008c217009e0a84136808101b634e43dc8b210dca208c414836f0f22142c9048c850021049e25d94248023013c040806901aa0dbc3dc8811102a1f5c06c8f810f223b5c76a858b0f7a1cd439f92fb024e01a4027808101aa0dbc40d8f8102223c3438a822b0a663db409a8187104214cc00881cd0662102c22f93e48023004471d48378b2210c2419d357027618b21f5c3eb1bc120a6027821705420932412cdf70605208e150804f0102036c69c86e5042e09b4590824d0c121ee408880d500d20dbc40d8791209e3b545b686b70fae20540c08f6c8a170a84027821704da060490b40119d6e3acc75e8eb91d763994285801090432b1c6068bdb18023094614840522b9207e3ca879718f1207623f89be903748ec9854819978a30541e58b06902b1ee440a48178ba6172240ac36f077d204e2c88c048dd7101437548118f22203e2d585a9006520265eb8c2b082a2fd2403c04f04991a663c586989007155c03a47ff880a100455747fd80fe04523fcc2cb1f8d110e121839687d7110c20984411bda379a128c3eb04a20ef23fbc5571fa504ce2d581328feb02444f143ef83e20fbca1447f3884a0fd2358c6b11e2909b604080db04d91fc60a081ce8fdf013c07d47ed81c613ec846864c86b707d4228835a8fbb073c91e81b8824f1e441c981271e35161e08985868ef71f3435c476b8cba15dc3b3c75d0a6e042c3a84765930e25223aac78f0b3e1684611914e8ea314dc9548530862b16440cb83148e3b1ed433d87d88e33183c2c8866b11a11c4e13082ac87a31e8c1e8470d8d7a11f42a0411f823e165a384c1970d291c163ca93368ddf21f444088c3105e236c2cb83b30d364512375c58f032e1f1402489f70d36087a371c59b0146185c2a985d308c61712186c7b3061a1f6211cc83f04711b7e00c93968dbb155c27f433195260cc457046d7805e007c0af46b19d6a49ca34fc1970b1e3a5c9c0469d82762892129c23d048a00ca07ac0f504a51a6609990488d2b10549c046739c3a23ac3cb84790ac6184414386a9038626fa338d4291e9606c2337cb0d184a0f345d046478aee1d72321c5a30d164b7c3d990dd0c0119060f882788c7f4dec2f2463da1c60a9a317cf550c9118b608f838c8bf317e44f345fb9ede4d5a2fcc5e921ba463a2fbc7890f061e3c12e412b8256111a2f8c2251bed1796142864e8bc710043f345d98cd6159c06545d78c2e30222e9c14502a600ca1b5c17106d50ece20783b2892f0c3c24b45858f3a2a822c0c4f321f500d6089803483c719740f1456f8e56497a006c113001915b63308ea08ad7194ca0045618e4e42fa2acc21d1685154e30b93c08a2b19748a441ef8caa14520dcc1ef0371152621a933a8a8f01a49a343c38f2e0f0a2a1c40924e915063cb8e668a7f1e7c96b453d8e524bca29dc40b105114d620489968a4f1e6498d4507881e27ba275c40f228d13a63cf8dda89cf196472a44d98d1e2cfa265c379173d12fe78f92b70a6d12e602c8f74896b197435c44a58c8a3c72251c78725cd033e0678a37098e12fc25c8db4819f033c25184d3099636e2251cebf09b236ca067c0cf1d8112860aa80a2893f1a84317855f09be05ba24ec68b0caa4b8481f851489331ca45db4497a8060b72241c78f0f0e32743218f3688d710944a8445f8f2e27da22dd3872112171a22cc65f233e1142225c621229911163da8b1906ee10cc7024431832e0e6a213cf1f1ff9107632f86b28837102c49844198c3617fa1f0c41112610f7e32d932a87b719748ac43d7815a13b21eac46524c90f3e1a283b98fae114a067c0cf1d910ede1968ed107e90ed602e9421049d0ece09d81c4875b2ea413dcbd7078e30aa01ac5510069046613d83a30232205495f43a9825e4ae21d3c74501e10e963a280f10d1e39321c3c7950f2e30da1b4c6610b890ce6a0390c0866f0d9c200838c866b0a9c196c32504e90846108898a863f2c9c1c8431589ca0e843844313832e4e02188c04b031103f621580fc861f1c8c77b430d88264e02185c68b17f90b7e3e2836d12350b6e34586571ab90b5e34582cf8b4629fa15fc0730f164daa15dc47d050d0a7615c8e5e853300c460542958eae1f3a149c6bd0f461dea148c60f0cd63dfa147d32f278a456a145c28b15320ffc54b428b8812100c55b428980de3f02143c79721790a160d881b703e61922141d0c109590a0602d908684ff0b9c16f8e8081ff03fc24184491ff509f63d887d884f341343ec426f80b201540ea426785723e0a12fc1271d25096e32d81550b8e1e3c2cf85a118460e5212cc70b241e0f8a12bc36f25623efa11dc7290ec5087e20294128427048c0d9420f80a6) (ReplayFast.packedGroup 6 0x845a5845118960e1c110800912263d341b38413210a1cfc136402198862f7c43d80210f961f1c44188df0fb5244e9b18941176a11445a5836d12262b340cb873f122b313c35f8a229227104c9b18bb506da49c439188f3a10a313a471c8d117bd237e0ca8197159a02d40e9430d86da0962010c8d110f61caca018edf159a311c0cb80210f8e19a43358883061a3102468c403080210145a58b8111762b3245ecf4f066d03f63da80fc91771e7ca0148b7987622dc62148b9812a137c29948b797be217c452838710f6312c136822117f61afc1ff89190f8e23e444188b7176a22ec45c8b4a91772fec1ff887b0f8e21bc48f88c70b1e24fc7a688bd0da222ec2dd48bd866e22ee09a91a510b922de1ff836d082a22dc8428b4b078e090c5c048b985721c2a45bc36d082a3b4c34a90850566065c5a58acd0e5602d418248ab84d20412111c22311f9229609b8c35114a2f7c45587351886312c1c387311876163c6278c4d0d7e139443d92f512e619a44838d1d176a0db43d289009157310c5ef8c4b11562fec1ff8c4f115b13944f948ab8e62229609b8c3518860e1c4528bdf189621ec4568bfb115622d6201822112822d2a456c38710f60ffc455c92b11ca09b4454c4e512e5229e4a08220914b04dc42f48a3832e02740e448a183ea09e244fc6091585226e20183ff166d226600b88292661225e3d887a90011225632a879d231122361658ab300e902fe05f896100a6172a445ca7f278e1e2c4424889826a45a2443c6571e2121ee09b887a910b195c27b80732726193243dc7c110c2313a166cc3b059a312a43cc017101e4d6401948778ca6210a43ac6530cf61e2c38b864890cb1cc40044863802e411a430c73110bf1cfc00447f78b521fda42ed13b1875214630b9174909f050c178c01705e1213600b823f18461b2440843fd993a1df43c3842504fa3d844b181af035a194c324817b07fa1c9c686484b8cae13dc3918a7f0c9a3be42d581b0908719ec35947f191d64c8a3eac65720891dde19f82788b7b1a2c300439b834a1fc215dc27d08261ddc1f1414788160e6a073c7271e2501b63e18ef280d712141b44069802e055c0a340258706079a011c1132031005e09b8843004a1f544b4834700da01a41568017004629cc12792670c12287442180250faa25a41a3898f01ce2564208806b00d216f44f487c5031204d40aa82bb1479212620287c508bd211e391865d2251210e22a80248fab28743ea870315151f5613b87d4907b101434f483ba3120b72403c4bd1cf9039e035806901cd1f56012806d00d2005c0118c1124a207b2373c65522dd1b3e3e18930820302d408045258d9e31da21ec3ff0d29039e0a6818881cb056c8b193ae804b1b9c09b852524ce182401280e701ca272c50e85bd087a27a420a883d099220ea2decf2722d23da41158135147a29cc23e85bd118a239c8e986f5150a29f437e872f15151496927802480df1e5c85d4025a4ce04dc7748025026e26c2012c06d00d61ed41e0836324a64d5437381371d8a01a40128407079a25a44f487c500de201c3108a4d147a16343ea8ead055a29f4115838d10de0a4c539406f80da01ac1dd84a300de14943eb9166907b01bc036806b1d2238f241dc06d00d601a46d283a31b21201e035806d094601bc34091668fdf1ca489447ed8b1a1502373c13713f51b9602d92268bbb1c94884910c8baf167476b45478f3a465c1cb86e5243a1e3c3c4878d06ea188c2ee8c230a8e175c03682af0de20d5400445dd8dca188c31091970f1e15b43f78f890886201c01286e7107617743ca91f1107a1bf4633847b0fd920f637286170c46210c62047ed8c46158c41e87ed0e6a2b8241ec73516c11fb63e289c48bbb1b9c22186e50c460e5c12391970f1e15b4403883b0c4202fc01286170c1208ac1ba8f6d243a3da45e88c9f18c2321c5ad8c4b15b620f42b1809d0bba146c45688b51eae216c52d82ef192a0ae42288655195220a41f787ed265d177656d84770976172c32a81b7192a164452d81970cd6235c66c8e17119e1772422c7cd0645210e37286230c421b9c3e29197243a311c566845110520fbc997883f188620de3358836907f1a3495e483d97a21e9c643483b8806101454f482986a611523f7cf89001104fe09f86e50c2e05543f791968def20a437b86fb994e1c0462646f78df61bdc625482995fa2c3437a8b0e8fdf3db41cb87ef105103ee02e80fa90673c340c4413f827e0d3422a413f82aa3db41cb8443232e1b9430b813f10531144095818890371e343c4878f252a1bc2372c1551eda0e5c7b486e501aa24ec021813f031d1b960aa8397232e1e3c2e4805d05121e247c68f6d0dca206c228878d0f121e3c3eb85fd0256063c00886f10011208e201840515352086624908516910c8e38f83232729206e02e8f8913c2092a0b3c16704411f6e7ee93808dcf05547b68f690fb61b9c4fa86211c6d1b9e8cb87891f1a0dd43c78155072e3da437385cb275e4a7c32a81b71036110c12380bf17de2f7c5f08abb166a11ec04e8de30001206e8cb87891f1a3da440a46e79ed205548cb87891f1a1b9c221881597de2bc43808bde8dcf1b9c8cb87891f1a3da45f746e782aa0e5c02e84770dce3da47b687db232e1e247c6822b06ea1e3c3728b3513d200cc5ef856d100e)) (q (ReplayFast.packedGroup 6 0x2e0449583671f92239462783e50f6a00921f2c6530cf61f6420989731dce0f922fcc7b30bf2190a292c0170cf61cc46c785250f6a1cec3ec873d087603c42be9328879f0b341e7470587ba1c143ed889b18960c3643d830d189d1c16010807307ba1c1432c87290f9e1e043be876d0d16492c19f903f22ce09e23b6c48916da189c1668d788e0b0f7403987db00420e1c33d8d8f0b124acc29286d1802e1ed43ec843b12dd162600b8d8f0cf61e040f2896e8a4b226c5a5887b12563f245fd8c4f05723b4c5da43dd8e6201ca1e7cb4b10f624c463b828711ee16342d9823516f10afe3cf9188822f432c3264073826e1f6c010838710f6312c45a8657187601cc46881170cd219ec3458c4716da31042c687e713ee31dc47584770d42157c2c48c4f057e0c3646c8b4a857f04d478891a527ad045e08b8d1d176a0db44688c3b0cae21ec15f8f1116960f745b68c410b1a1e9c29242bf8cae1e0453f891c822f005c68e8bb506da288428a83cf11e6313499486bd0ae23934031878716964da453f81951446313a039cc51187621ec5fd83ff00e6311c3f389310f8e23ac461885b022e19a43458b6d18821a84991919b24ba157c566813508ee4a842c491a5012a313c5a582b92295045e1ff887b1876311c3e3885b1262230c32b8117176a0c2c15f8b4b07ba310492e830d0f463134197873f189e1b4495543dd8cae168c16b8649189e137c15c8dae861b0ffc43d892b1f9224c446187e71122466c09a83dd26720c340ff8acc87bb0ffc49888c324ba16343e3885b0a4a1b441ee8902861b3db40e88fe717010afe08b8bb507fe21ec49588e50cae0afc62085a305ae192462784df12e50afe43d8c3b1262230c8cd8135234a21747b68b80822f0ffc43d892b1f92195c1b686951da6065415992df0c960afc620858b0fbe313a039cbfb07fe30ec32b887b0cf601cc5668705125624044488fc90f421db442187d908260f941868609022d0c3609d8b810ade06f499c8b4a80e7005c33d8a2111c62fec1ff8bb5082a1ddc5a58073061a313a039c67b0cae13dc43a8a7f0c9a01cc3c391af0fb10c3635f82b906191dde33d94031df61df43bb4901802e19ec5fd83ff144221ec498892b1f9224045da87b50fb20ca421d8aa5265124061ff887b06da1a54769819505664da415f858b189e1afc4804915913615bc5b248b5987624542448c4b004222d42bf8c3518a20b3462385670442248c7618b6d0d16347a491c0171442189c3d9868b0de631343a488291c9922d6628802110ee182433d8653189622d4166887b0de631dc626858b0e7e2476324861d8c3a313a45ac915116a1f6a48acc3b189624545fd8c510fb60ffc010838710f624c449588c31f9230d41668c47136e159c5b784df1882492c2d1868b159a194470481950d2a0c2e3048b6d0616363248acc5118961f6c48a80210ca60e1c43d8c350de624c462688c30e7e210c627860913e6416426f90cf188124561ff8bfa91e7005c3d887491c99238e3da87d9087210ec4cd48a58e7e1cb2438c62510851f6e09b8bde87af19ec1ed43cf802e1df43c0867b0ad6145472641d58ace3b0a010c1370041051e00b88710aee1c9c343873107ae456a010c8a5004221ec0ea814717ba30dc5a287db0e62236461c4147802e051c45280210e4e0f3c48e8b6d0e762884147857b06b21d7246fc577096918c633280ab25050f3e62183cf0042051c0ea8bdf0c6203f46258b4b159a2ed40cb836d0e62245245bc68107b518c66258b4b1702217411a88e2879f310c4528021028e0f3c39381d5070e2f7c93888df1896311c2c786650e4e21ec9a2891f158627dc47588db08ee04d424f8f890cd607449508c410e2a3b6a1e7c871002e15dc39d8d2d0d0e0f3a0eac02113c2051a0b7c4130bc1051e61d8021114a0e1c5ef816f03aa226c45b86311a7a310c6238acd0dd621740a38b808c63310c1c38c47159a1bac42e8631170122de62188a500421c9c9388bdf03aa226c0b7838710f622dc3048d9d1ec62db41b388f3046a1f1c4378da3071a05e409a818c91e7380c62248b78b1e1c9c938889b10f62e045a58c4706ce2b0c495891f004a11dc7ab88f10f6a127c33487d90e62104c47941d582de2f7c01088a5116e2d940808c4303aa36741c38c4710ba1bac56641d5870e0752080d403008a04044ca821911731cc46fb41d58b1e21ec0ea8665170238b456641d58b1e21ec5c08ac3125627dc23b8f57026a217405a8b8703aa137c5e648b798861e7c45b83870c6234f40a3cb6d0e7618242c7872724e221ec5668197028e24ac3348fc90e6a1a545e78bb48c63163c3cf88b70e4e49c443d8bfb159a311c0cb8e09158624ac3e3855f08ee3d5c4188635117244420b7cbdf004222941c38923124a18c40b78c428c6319742bb891b0c6105be32e85771236226c43d858f0aee1c9c63b847702de137c03686691a5924963cf816c9247229432e80210aee2f7c3f78913123a18c63188c42923b19742bb891b8c121ae2318c58f17022b340cb813b0b2e22fc7ab86310cd21ad2489c5770e4e02d400985570e6243da471c11f066d237e2018401162d22ee2008aa2804304dc01048b787fe226c2029403157900860108c3a8fb7100c2008405168a2ddc45d8ac8804322dc452838711c6310c5ef9363176a) (q (ReplayFast.packedGroup 6 0x11dc283880a8d3b19742bb856109be246c34e477ba1ae35422a1c021186a0b342a143b3802e0eca2a1c58d0b7622fc7ab83c7176a435c39886690cf6313c9dc8c428a33031c625806100421e7c185816d159a0b34620858d0a861e7c0b68c35118a22c43bd865318861fdc5a5809d0a321394405c731189d1fde99a87db8e6a1bda3bdc8e70f3e46246fd8c4e8ebf0084444875e8a8722242dd40c798960184010865f23fa150c3ed8981018e0f3c5608c35059a197c1c3887b0ebe31dc09a860921d21ae404a855f1039031e32f879f029a0afc3f78b8f22d643a4063917d0c121dea3edc54312261cc420f475f870e21ec1668e768a87005c32f867b09b225ba1d9c681214a186c21b915b0afa1ada185c01706e21a04852861b0e7a10dc53786b680c3018409b8c3a83ab49240104061826e018203cc6c924d101865fd8c4b061601840ea807900420e1c43d8c51159a311c2058e1d11220ecc3ed840b10f631443e3885b03fe150c5a5933504410ece43d8acd0816247c4178e1d1122106c46187c703fe1d7c5c0885d0766165c0ca8c430fc7195c96f475f90b607fc205887b06e2150c5a5872b11260b2c1599215189d0c2e5fd838700c20754010887b18a230d41668acd188e159c70489c504422d2c99a8d9d078e079c185844483f710cc8b241d583f619740ea430d8c361aca0fdc1fb10ee01846288c4b0e0a0c321ebc6f3189907ee30d807880c301e4010838710f6434c03086650cbe0f5a030cbfb18960754010875f00c201e462881fb24921f6e6ce83c705d62ed20fdc02121a6310c2c7838703f51d7e0ea80790042434c1c3887b07af312c5fd8c51186a0b346238c4304420f5c3af86f3136e3134272873f189d1d7e2038409170250147b143d7859a0884561840708122e04a028b4a85d70ddc219913283ab260403cc87b00f20bac1eb8b6d03aa195c6208bfb159a311c621840b1c3a07fc47586a287af310403c865d05d6312c1eb8c510e0b1bcc39f8c4c85d701e4332865f03a901e6620807905d62db4010838710f616345fd8acd081627dc09a885d22d22e02292c37124590f760ff840b26290bae620858d00f20754010806118962db41c38c5117f607ee0fd9271170107ee43d84070f8e27dc42d8135234a2d2c11a832f078e0bac56f8bb483ab189c5b6857f0912314461a82cd03aa311a03cc021070e312c03c83dd18821634292887b03f62fec6278acd155a2e0435f841b10ba149c4fb8bb50c121ed41bb84331632210c70241fb802e1634284869710f61e7c1b8902d1e2219c43f387c71122216c6288bfb159a2d2c197854303f6320c38289f70c121acc35c868715491c1609a803f240a0e52338d427157a104459b45258e461f3c2928c408b1319ec53f45258b1a1e7c43d8bfb27ae2ab45c089f70c120f1c43b844517690f7603c8c4b10be31041ebc87b0b1a2fec1668acd061a102c5bf8876861b310c5fd8c35189e2b34272840b13e501e600b8c4b004201e406587810f921e0c95182e519062a9435c8609061a031c69680b505d213b2186c017154a34b434280f1165202ac874853709ea417a065cf11061e107a03cc02100f219ec0d482e912aa1fdc4f840799882312c03c885f00121d2418687cf07ae18243bd86b3188630d41668c4f0abe19a406543d7986a163443d847f18ee2fec1e7c40717010c362818489188630d4166910b189d01e600b80210f3e0dc481687cf05ca217c39680090e92320c078814d169901ce33d93690ebe1932012c65310e1008609b8c3b0042009432b8073061a0f3c0108073004a0c3439886570e4e01e489483d70fb60e1c43d83dd1882311c6278acd1702163435f83670276466c46288bf1192215c7e487e310de03143d38b4b176a0f96215895087bb0084039802507ae2db432b872722521f6c18688bb070e21ec61f92cd21750c3600b807900e6009439380210cae3be4988873b061a492c147873509e646142bd80ab16524b8482f81d6861b0084012865700e601e439387cf0e62040489483d70fb60e1c5b68627061a313c5c08b4b057208d46b082d51a990c365be83671fba208203cc021004a195c0398079061a0f3e34587350bf10c360108073004a01e41eb87db122a1c9c32b838710f62db4620858d13ee4f5c3e7407980421f6c0128073122a1c9c1c3810124e21cc46258bfb1696313c5c082b906ce4c0c11a908510ae110417540259876005c0398021004a01e43d9868b241a1cec726835908a901e629283dd061a009403987db070e2db44f0882300f20f9407e83ce80f3208c5b6838710f630c45658c3f18922d242c682b913ee01e409a91732599149600b802500e600846c793290afa15d4997875908990c3600b802500e6008418685a30d16483439d833f17050c360108073004a1cc418687db070e312c9b183e590f6310462783e5176a163435f88c706da1e9c405430d802e196433d8d8f1a5a16243e7875b0afa15d49978452804b01cc3ed8021070e1c140128c4b07ba1ddc29285a30f661a2c3ec87350e7a17e43e687cb04ba1bdc186834b0602042452480d9209a19c48b387dfa07e1942292c87b0a4a1dde1ff840515791db643d85259262230c1f2cc3518822dbc623402580e61f6c01083870ca600943f78524804b00840398c4b16ca1cc43ed838710f6) (ReplayFast.packedGroup 6 0x1e742ce865522ea462c0a281530bca1bcc3f884cb18991a560aa91751886065c34a8f6d1769210e5ef887b0cb6184c4218c411886164421886690d65210e32d88428c3b008430e862317f518760108623126e1e5430e8609012e008443d8acd0816185c3108f6903ce31443da84332302311c6208b8103fe4c541e68c3515fa2274132887b123e23c47bc86a30cd2310c89681ee926f00843118c4a8c3b00843118bfb0042185c49b80970eee182443d8c4b0f2a2b346288c47188207fc98a8f79186a19a43358c430b3a29fc30e81ee927b05547b649378c42008249ac2ab0bc917e634585f892670cec1a480f08eef2ae43bb8bd8925f2f7c5fd84151769209611e882485fb1a44078409785fa447404b42fd80420bf4390c14f0e411c1638287d8925310aca068820924b47743df88d98d0e1f623b4c68512251c86331879d0f9e1da433187870b3a168439081d08ed3198c9d7852f03ad0bf604b80210cc61e743e782fd0e5a053c331879d0f9e075c3b48787275e015c8d587d308a51da633181d10ed216742d087208ed3198c0eb8e230f3a1f3c9d7906b2706015c3b48863235620a43c88453027e10ac1c042fd8042053c17e4721a3ba1c843ec4755a3ba4f143df470583de477217ec0970042198c3ce87cf03ae0bf422a45dd8e9222620b5c82308a9025e04b8f0f0c46008204bcc51012e05ac01080cd05ba1c1462545d98cd624b21fecf69004103360a786630c42075c35c8f6b0959025e6288bfb0042053c8d2802102d60334331814f1c463c843ce809707fa18248a684ad0f0e1e3c2d0859f08ee41ac24688d900ae067c61a8c47188631042ec8c4e87fb00840668f2110f6312c3ca8c35188e310c62085670cd6307c536804709ca06542038c4f22422e0204bc6630352025c41f85dd055503360a786630f3a1f3c31086b30d722d3434280cc84e313dc04b416b804225140b54223a6ee12320b5ca2107fa008443d82710cd21d545b28f051896053c62891f102d630d40238609229a12b42cf8721263e12320b5c75517be312c5fd802104420024111878b02d6079a111cc510042053c00486630b96469423b873f12362d2c136832f0446474a032c15900c91d5613880210cc6056c11080090eaa3db42e385cb129e3d447158375242600447d9427187fa0084331879d04e22d9478289250f6a053c6258c51044200248f8891d04d2172c39f847704da24a461a81590ada0dac34e83c0925321ec4db84df09ca07bc621492780ae075a492c27103cd246e48d8b80801f09e400787d8924707d4303436186020c14085836084e30084331815b01ca0e4c1cb805d06e60dd414481d704e2248c07d42718042056c1cb83930f121e3c072805d1eda1e74a0280a905f6020440d827118222bf244dc89b17b21024599492382b6198c715824700ca248c06c80bb03ad248e3f8905103de1efa1fec3fd004124763c5816a923708d45a549159a5a03c408690e88feb07c40e843fd8cc6112c0a786210d661c840e8428f86b21fda030c73b051d0086010911d00c10f3e33d83fc80c304dc030407b821602f2030cc3b026e2fec09b8021079e018403d4017802e1fd2489c0172661204600b8810901f005c4074699802e1a6240bc017102d1b8e00b86e28973005c25c4755802e1d52129c01704a5174e00b85d286d7005c1b543a7802e0e9a22cc01708b10e9600b83a48687005c1a1425b802e096a083c017020d097e00b825e9207005c8244901802e44e212bc01704ad032600b80c8851f005c14748e3802e3f0a003c017000d236600b8f1a91a3005c9374005802e0012032c01700c922ee00b93fe916b005c9f54893802e408a448c0171e89222600b903090e3005c726485d802e403a411c0172685208600b932e885b005c216481d802e4ae23fbc01722b51fc600b91ca8fdf005c51d477b802e3dca3b6c01715491d7e00b8a6e8d3b005c7434671802e2e0a333c017184516c600b8e248a87005c6fe4535802e4aea292c0172391146600b89f4892f005c80e4387802e42321a2c017212107ee00b903483ab005c1a240f1802e03c2019c0170065031e00b8ed480f70bac0f34061879e031c030807b03aa1e7c01081fb1b1a311c24b8acd08160dc41c3887b0a321cc479391691e7204d40ca87648a33008499a83cb15f9075603d80610f3e008439387cf0cae031c24b838710f62b34621840b0b1e149203dc3cf018e0184010838710f601ec0ea85190ce23d8c3e38831188e30d4566875f03fe02742d881ca80f7031c1e7806100420e1c43d81d51896146433887c70fce20c44758b4b188e30d41668acd00f614d459c8ac32646137c0ca858b1b26310a28cc017205a0dc43cf87b30e7a1cec39487ef0cce1a2c2d187d91e8e10dc8e88f55203a19441f89150879f031c0308021079e14646208b6d0a86311c5668b8110ba466c3bd88c10cd21fc22a1c4970f060b940a381e68a3331041e780610e4e1e7c3e78657018e49c45b6838710f6311c5668c4303fe102c78c43cf818e0e1c6258519079e2de4203876c879f163461a8b6d10f60f3c59c45199896031c5b681d50a32310443d858d167230d228cc40b1599051e21990d7247e4c3a063d1a117f601840108c4b018e14645108acd170221741d98c410a861dec334867b1886051c5a582350d3a)))) (q (q (ReplayFast.packedGroup 6 0x7d49af49f38e5602b49ea45558e861404076918d0aa927c619d82a893df07c432649638f1e258c9b447a581da1e92245c7911f6e16fc24540b18162017a4f4c6911131279e0aa916325a9278e3c7856d13bd0396a0f8069090a03920a4c1490cce0e5a4efc373029204c43bd48139026300a178c77b05e1272e59d8b1e8453098c11449bd88a211543a4835312510bc640e802d05e11ade34086b6937719ec69649b985f646a2427c84f22d126c622889a19cd207d40c8499b848e39ea114c2c70451265e212827c931f449485245d78bae0fea4c5c1f50fb126260d689870c9a1e3c93f4987835a193a40dc783103509ce13982ae85db10bc17646718e7619c24c1d3c50fed19c603080d90ce1166621b93c487df163c2cc415787de07c48c6839280d3055c123823f00d125f63348ec682af0e441cb81570ef517fe0fc81f50bfd01a63bd8069072525de1b88f2722560fd24b7c7c10f8d18be329862e92db1d0c8ba49698e56431a4b1c67b07de1f624b0c6631e42053c37f43118622074204bc79d012d256670989891b6613346dc49558c2e166c330806b0ba6028a4a9c197053925463bd81490725237e31088de924b24940d1867b04f1253e30d83aa88b3103c22c49478ca617924a2c653225124de88f88290e922082211c4230ce124be254877a81931cf432d883b0c42032248dcae70fed18be3c5867b0c5d241e1a488ff80fe0ac246cc43b2015082e085820a8b4f1d1427f405580aa01640eb441982f210620bec5a702f922f645e8930916b1a2c86f434588aa114435983450d7122a636083148cfb19f435a417d8f7605f2421c1ff1cd915ce2bd857301e120ee3da843b11b120d62078e2e8c5b194c3e7428b851618b420284111661202e00d80ba88d71f142354555a57a15543a147a58dce4e1495e47438b3a19542f281230c9d1d0606387908e1f1e742ce87908dc31874019417582ea0eea351c2c70601150e3e4875c82bb18742a1414982ba052234ac6610d2a171c2e284850ba51a56330859f018e174c24385cc8cf31b1c3c586c50ba6171a323c0f1277a284a316c40b051518769dd85c680cb053c03240e98b3a03a22b5c1f901e106de09181b689f7157468e4149829200ca12bc7b904d20dec3cf812d04ad0dee1bd92f089f319e4324856b1a5a13e427d90cc8267069c09945d18aba22d22cac74b0e9203c2074c79d01d2416a2c9c9031021143e2d48a7888d71f045f642598826096222cc58d027618b42dc412d848e04b212fc25f028624021fec5a51201096e310825a87e71c9c32343e5816a19940e943d58e4e49c21d5d1fd08b21072177c65d23e90afe3a0874301e10a561b681e78572079a027c30304360154126402180423e3c02780210f3a072c177842507560a5441d873117160afc5c083d5176a3a8c1e48afc87ab10943da83f31a390eae02781cb08d60bbe1ea8acd07ca2d2c5ef8c4b009e00845628c35057e2e0448d880b06ce027420186bf05720bbc287885307d223940ca81970e1e310c26f83aa87ab0f945a58bdf1896072c02780210f3a198c5db8ac5231230d4627813f1702246c1ea83fd17690f5615c850f0e6a3134331840310f60db41f481950f4a164c621859d107e193c1ea8b028b270ae435f84030f2a09542728907263a395a287c6bf10fa21fc47b885711f21b4c8bb850f0e1d0f9662581cb009e008411d849907ca2b145da895117be310c5668405032e104c9c0887f11f2310c61a87311152313a1f9c3f3234d0a563ce865b084a0a521fec04f085600843ce8663052b0a5422743d191ca095215fc021027e072a103cd1d0e761a3c0ea93c283cf13942c88197147218d20e5c1cb18962fec027887b03ce2e0420383c7176a1cc46278adf2429079e1fe81cb9896013c0108843057e2e045ef861d0f2a21ec0e58b4b03ce2b3449587c71f92216c43780c51015079e5a58bdf17020d9c30e887b0cc63c846208735189a1af41e8858b15d5072e5c08c4717be18743ca8bfb10f61ca424c8acd0f8e20c41e68afd06961cd40e586551886065c88882071a51072e62681e717022fec3ca887b188e2b344958f571436287c5078c4114b6310c2ce83c70f2a1f1c1e6883112563f2499b88ff11d624c40ff83670d7a1e8c4a98eef04560e2411b85950b261d940e58195012a4af417f866905664c8c83a85d11f561b8215fc8431896013c0108bfb188e1e5415f8acd03fe2f7c30e887b266e24ac4758fc9106a2d2c34a86090c2e3de462086690d461cd46218c4d0e6207bc35e8c4f09be386241ac1550e523db43b18bb50e12310a15fcbdf0cc612647c082bf16962ed44978835189d210e010804f0cb618843bb8a211085227624c883a91371ddc421483b8f3a198c41d48438e7a03223bbc6870d65187644d84990eed151e705863487430e8412a404f80423e3c02743d786a60d04078404f98a20084027813f18964d8c5da8b8114421bcc1e48c4d0bba2bf210fc749122504fe0aa8547027d013e30e8f0f17f618747878c511896087c02781e717020f3457e93cd07ad087e1fe804f8c3a3c3c0278bfa812f166c480404f8c3a3c3c04b87770c3a008443d8c4b0f2a2f7c6288acd1086311c0ff891f1256236c7e4869503ce2e0444e8c43032e087c52d85e1026a3104209855322c24edc0278e38913b) (q (ReplayFast.packedGroup 6 0x18c247821e843b02043db85dd07821dac1c9805904be087410b86f08ed7177440d425f8f3e0e3c12f43c190360e42192d363064a3d940404325878215fc04083250fa624ec1a0894b115204fc4a8823f048e25e44c2876b004126163cf85eb08de20724bcc081071e00843b585ed03111ef63de860692a30e44156837304e9252e3e9893b010222a4254894b047e091c40e494b92760e5c4a3c39102a21dea454c3c10afe04fc244821e8b0b12242c24833872e02042f68832864b1f4c4548273055e0c9422648a98fa624ec09f83c10afe020445483970726091c24480210ef612a44ac48a9927602043cf82b100b20e3c11f825e8fa70f0411047bd830617f21e0c08108aa0d541a787bd0f7642ac1e08b4e8f7b11541aec359069e02041418060851328ec14440ef8d721acc089909b0a9e160a06ec0ef01ba0d723b5c21520da07b60f684dd09a2135c6da475ba1fe261494247578aa2263a39bc6c307fb396c1fe80328e67133c2618eae8b0b15fc10f431f8d861612040c08124160c7a040c14d01011ba60a6819283db07b426684d51b791abe6288c350ace311a18fc081029a0c7a214cae50e022d6a211cac509190cd641090e0810304fc040432d9476024c2328950850740b400a424ba2c61722040c24b05063e248ca808100110afe151921281031cfc040428384960a0c855839106e60afc1aa873506690afe12582830562092c4cd8283215624ec1c8837306ea1e34793808106a60d1c1a09239065a0ab48c38275004226c4313884708a20afc9c486ed12b10cb624487f121450a0e04087310506115215fc2bf06590a0e53e824b026e0a7c1a9823f133602043cf8627108e0c7c2448143071e4d8c49d80210012218c1418787084643244ac44238aa2160a1adc0cf0041092e532824a862b3b2c6338c7f15b23292125ca790102092c8c3872f0ded092e53c831f02a202044f0845508a21ccc3ac872f09660c54125942d043d0c56048842323ad092e83e86cb049507b676184db1b6d075602d848e810302040ea920913a90756040879f063e050c0ea90ab07223c9c3c483730f7a00843c789e11f1211541ad8fdf0c4e07b4357816d0912256478f8947161a2c1c5498b1115e22bfc58486bf06290756040831f03aa0d5411f873526c628f218fca4708a1075604089e112f2020422a835908a227841c781430306281418f81d50eae2a2c79c84290dd2155c49446e981020c7c4f0876b2252194c5ef8c4d189e31045668c351152310a214c08108aa11444f08a050eae0e3c0ea91d90f3e1abc02c8959285a1dac3e990b683ab02040a189e108aa1144502831f03060e3c3cf87370eae2a2c79c86e90eb605b48948653129607542148bb517be313c6208acd169630d4621840505291ba660486e921811d6e040845513c2281402c879f13421abe3ad86ae940b04dc31349a1934225624eac397009a3e2452c4979a6c60d6a4a5ca17140a27544bc894b13ca282a545c4510322189c0f893bd22510e7654583a3073a38fa545ce351d292a166588c4f0df232b2532d20914c929f69b189b0934337ac24743c19eda0dbc7758183078120463cf902d06e220421adc9a106b61132537c6af0eda1cb210fc9590041020653e839702a242ac5379379010224ec09b821f001129be53e90ab026e0e441b9822105620ab41a08a6f04e929f653c8247047e090c22a8f0d026e00242288a47028620a453e802b0bb929f6792892885070a0c3784a79826e0882539c54d0b0d29be49d85dc94cb0e5c0268a59a6f20202526c41103cd0a0e8608f2505050d6e0c8835b1cd129263cb86ea948f0e4c0958188806f00e401b8000896f36ac25b8dac947b0abc196844e866b0cd42274a3b80b601741cb4a398a9e1aca4efc5c1090a277a51bc65300e528d615c8b52907b2b6c5f78bd1107a325218fc4550f5e189418f8f0d136128ae2b18c669453159423c928e822f20ec329871d0cf6045c2ab850100e6286601781b08e3b10cc38e4a1590761d2c449c76d26511dd62ce8a1508ca193a29ed1bf1206224a1a8c351017214f2341cf21143117fe09a845e8bef110495545bd8b461ecc2de45998eea16ea1d9c091011a0c121cdc65711690c2e30b859b06d1015605a86650e4e0404847873b0e7a16640228a290ae6265402a839b043217da06fc30b01be0eca185c7b30d020c2c13c43b38f661cec39a90a50c360ecc341904d13ea424c2ff4a29a12a125c9e980f0944b065c21e4a2394961f6250ec14f254628742e94a2181aa03841af48138b021e42169c2d3102528761be82c714370feca1582128d4700c41a582530e521a8a50cc65f029e188480449df93be0e4a50ac59d21b64af2509c3051d520c1a2fbc9670fe2004a1a8c72901b60d442fb830094234b848c288b4940f15a462d42fd8d260bf218cc31904e9280605480f0852f1e6c14b49df8f1e277a4fdc6210755213e1b8884e8cfb194c33e49638f324d4a494c4251251032e33280ca8b031e244b140e78aee039a1d7c6570b0104ae1d7812a8adb167c2b644318f8a10c22a4c7c12421041e083824c85231f0c148453f81d615221e1c47907850a5e901853e81ff0a5c07f49f78f824852100c3ff04010a4e3ca8292912339fc448499f8e4a267a216c61b0859217673f885c93eb186c8528681209a) (ReplayFast.packedGroup 6 0x30946548bef17a250645ad41cd931607340f3881f11c6110c005828b0042122414483c516da189c1cb822b05aa3a942f5858708eb141465443c5839a16041c943a99296470c64583a9178909566548bef16b6321c65382b909363a7a0f3c59d0caa186437341cd8886002c145898b127604dc0e68295128e0a4c4bc84890042079c115832d11ea23ec7e488e5118e17d412a91c319160ea65aa928717c90a566308ca917de2b6c5e88c9516b60a5464341e788860e543c7878d06e60dd439d83a90a0612cc23a803300fa017c03d82a6839b262c221813712f2002c4a381cd0516096c1e280210f2a079c11583d108f631745678c5718b207fc3358c1c87a318f437a88f517e232b464b8c6307a22d720f3c44300160a2c1ca83630dea2fc46568add1912325c63181e716b924ee4c5800b0886261409b81cd0516207c4a38923127624ac7e488e50bea09544d086f317e2289464b49a199522fbc9438b5a931704dc4d0898b0e620c524d8cc8918f6182c6504315891200845b686270afe0c524d0d1a110c9262e39889859f1e00221e2cc6117de2b6c5e88c9f192a2d6c04e83c492f32a244ae89ed132628bc4f28a5e92a3211490f892a85031ecc34585a30b7a09e43ec860703e20a024a7c6f5194109565d58bd1165e2f2412a8bd4852703f45e18c6d18d231ec63c8be3129638a41b688830525252e5e18c7d16a64a1c5f1463d8da6474c35e8cac809b18f4026494784ba2d045638bb1180230545ed8c1b052a30a249dcadd0de62b6a491ccb118ce2f5c6468b6115c2326c14a8bf491c71f143e08bf2915330ac5bd8c24910b306c60688758dd63082422c40b07fe2aea07dce2301f5037640480dc907b06d40f881f30fb11a3e27e883c867f1a3c19f4053933e014c0cf45a78e4a0e7438f801f0b4d20f634787d902ae1942419c019100d0d5e1ab8750903b20ec3fb446f88de1ef240dc75b0041201e015848f262d1f7e3da84391fb51f7632f867b1b1e2bdc0348031003e21e234fc14d1c56266c34f45bd8d161ecc2de898b04f108760aa8617072e08fc10e41498b3a1ec4361870f06e60dd40a445f98caa17e22c4c67b10ea16244428ae884bf19ec329825f10f11f4e3918ede89eb1c8c8634493892625b212ec25d09ea2d02113ca1b044e084e59687a5042513d612e84f4899f366473a84cf100d1e9607582d1285508a636382288ed731f45a98be317864a1c60641e583ca03c23a1c54d271518fe2e391570f0e479218ac31505123b0a30cc2ab0c7d102620486188e6f3c349844717a7be09ca374cef51cd114165f782b916b5105e20b88e28557141494c87a5055517d62fa8be08d5f430479292ac8d131a240eb469fa1d216ce4dc80bb009616ca07dc37503ae03ec0e88689817603643df4409880610245ed4619966a0ffc5a045f598022eec5a8928718c909d613a82a88bd731f451a8be28b67036c139458792320a1c63b88e70b65077636481dd0101161602581d6832301fc0c845338c1a31e227ac40b153d049e55f81271d86130476043c5832e443a1e0c6fd19190e769fe830085130a241928c78869f24c4776834e871f474c136435d887a31b40cb8ad086330ac418c82ac869f31f46328da119150cb614486f523a632b20edc1db21450c9623c847d18c10a2623d847d18a50a0e42285e48503179c3ef424b9d961aba10ec3930f1a1e243c7879f0b8e092c3e6832d0645052622e821d0291097e32990f084bb10442048ac68483124c3a1421f9a560e745d840fb86e21dec0ee80fa843b00bc32a84fd0bc907e607580d906bd0706560845e825f20f463c41078f3e1a2c407940b09fa1c5c3bd8f4681fb1f0c3e28be881f71e34040877a81c72904535860b14a1037663f8bd715c2326c34f8bf481871e243c781f91245020627a90a2809b0bfc183872504b9002e005804d241242aa026c00b009a2504532404d801648240264059a182180a026c00b072e013452c82830722002c1cb8081030e06044f4935e801701647c0800a80b3002c040894f010201640618d010ce1030e02c800b010204fc0a686e9031246942f6858480b3115402c8081050619c202cc00b2332030c010828301c603741c780fb00b2087a071c38f06e20dd4005808106820d4c123818902ee1f7407889b90d12199475840c39c56002e061800b0102186c5a740c388aa0204061834f05060182061c00b0186020430c8220818724ec005842d0101018e5ad86fd16c1002e0408f650186278400590ab01860904192872b127e02043dd836f025e1e7c09f908700c6038c8834063811a018c7c240e386de1e7c1e28106818703f400540638126035407180c30a65002e22a835d08aa018c09f832514e6097c00583930512008402cc83303d9002e192813f00c629cc12f800b230a07047de80590439097e00c808d012608767f7853283834614040839106e60a240a8881d094e161c299810b1225002e031813f064a02043cf87b7095612a42c3821d128e3ef402c838f0382090439b9087001507061c780590f3e070448189010bd617d40c8421d80c602043db813f0f3e008410e8391050208fc123898503d9087604080630952266c3bd406388aa04fc031821d010201861ac806081bb03742c3421d827e018c10e800880c71e7c00c802b01aa038c816801527e6))) (q (ReplayFast.packedGroup 6 0x3413e827903e24da42d5866728360e52145c7350812207c39f88e30f8e220c12f82d504b71bf4010415ba43a096a0abc35f07d501ce039940500e64cfc0058443026a16040ab815b039f2114563840517b5056e40f80fd0f8e220c0ad834f17c5056e40f891f118e07340e7415782ae01ce005804d0e6a1e7c39f807302b60a2a039c7490f6201ca145c00b009a1cfc4718409128e25e412d881f0f8e247c44188c70bea0ea401040738cf6194c039864104f9041e0838449099d097630f8f7a844f24940e841079b621ccc25b404d826e0132082c76d1e2d01360828371267e0134082879f020e1c9c3e78657211e0dc4816822722d2084c018884e844f1cc4083c10506e24cfc02682270cca041c082825d05160b7212ec79f061d089e0829335020e1ecc0828371205a01343cf884f072601e493492290736089a083c10506e246640828371267e041c0828371001609741e8829311520e4c1c881351e72065416687c115090b3640f891f118e1c241898765059a3292149c107020a0dc4816804d0cba213c1c98031042619ec2874107820e1e7c187804c820f041499a804d0f3e1f54026810506e20e4c09a800b04ba1e7c3e9829306a21f0c5b6810686a3325c64d86f319290a4e3cf8e1100990a2e3ab901a820b013408283d5001107065fa8b6110124214658416d83820a4a082c009020a4cfc40683731171041602680090e4e1e7c145836f0fbe0d4409a816d06623d9c1db881f020a22dc855829f0eba0d742b9416d80120a2c3da8351009a0edc1b787df0f3e050c0a890ab047e1abc0b68419210e00843138127243a15ca20cc7b511b10d467b6828b80121e7c005804d0e4e3d9c39883d1103e0b5414580210dea0d4461343d3903e238c5f18bc3181a17ac4a842c5903e0b12097cac1001604bc07e8b6d263200821e8c009076f2b14026435181fa1e543e388830c31090e6128bef15b6325464f82430c722742162c2c5108a0d445ed42c581fa24c43e382c5123d04be64a8c87025e19ac64f435d92ba29044f68a5f0dd629aa1a8c885158d0d3e5e1835d181903ee30d80fa81c7294452080e300dd0cb637a8020863311f401042cd8de63282162c8c311b6220c141831305260b3443a82c486272b44569919b15a90b3614982c50dd6065c21e8bca858b32048cd8c90852731a46368a5b18e90a0e5f18be523362faa12fcae117ea20245eb8313193504be6128505025d090e5f78bd1144a32520e7cac10b7503ee32e9206809b013492480fa820f070463d8c790de631fa07dc04d280a04dc0268f81001603ec121822b020e008440f82d511c610241414107820e090c11581cf01f6238c005840904be207c5b681cd069e0b5212fc04d029a198c37f42439c5601320e7c04d1f021a7c026415b8e5a2e3a07dc04d280a01340a6804d01f60e4c1b98375072e091c0ad87551eda16cc0e7415b8cb2471c3458878820f01340ad8663014503ee39880fb020e04dc18a40fb809a197c3cf87dd171e1c940a68393072e091c07d417b8aca281a083c04d2246091c121866302b64d842d981d6809b01347938247205a08fc162880f22d20dc43cf817b1e8e1ecc345810708de1b32083c7b3048e08fc1b8902d0f3e21340d7810682f704dc14982c5009a0dc499f8f27047e08ac005879f04ba097c5388f390f4a0edc8da81af02f60b34313881f091207345b68d7b1d32390c1a783a317a10b361b886530cf61ad416684350ebd05ee396817b0629097e398804d058a3c9c123823f205a097c1498314859b1cf44bb42c5826e0134793823f06e24cfc8b4886504250a4e7b4804c850331a463d849b187508e66548ca708ea39720e6c2890599037e3ca900c809b002c0e680df127e4cfc1b9804d04720a046fb880d001108e6345878f0f661d143ec82790d1e12bc061404d81be4cfc1b9804d047237dc406415784864d72026c0df267e1e34121893f0e4a169c7008ed1058a037c99f83730f1e110c121893f039a1ecc3cf804d06320d240c0818705fa4d7a06fc1cd0f66002c11c873b0e62037c34585a30fb2055ca05903f23c211cc30384e911410a0e791832c81bf0a0c06f82390e6204dc00580210a061bd46568c7b192e318c8bf8ca081bf08e409b81cd0e6225e439e829327920f1406f42939eda073411c80df8016037a141c1551eda08e439881370042002c281917305061bd461342838f2a238c1e8847b16a22f845dd8c6505722542140c7b30d160a044508da6847308e40e642558f3e0e4c1cb878d06ea0a0c27e866684733d94004420d8ab610620e6c1370ec207340a8820d04864cfc1b98351001108360e681550ec2054409a800b05164f24149800b04ee1e7c1c18b6d0c4e008424482891c1a23ec1cc836f0f6a09441e982551d4a21cc020820d05c608e247dc289103e0b5447182870e2f1bd463d4293801207349e4876102aa002c149836f0fbe045c4bc83c48527008409a82930cf6194c35a8877030e1d6438b429385120a2c4a3829505262b042dd88bf1f92186637a86188ec304dc4324709990e31e48cd8c9e8c332fc456e8c970e122f4a282cbef082a2f420e6cf6d0399095640f88e3004208245b6908705120d3c12a4503851631846548bef15b6325423a819709ca1d821e2c83b0e760d0c078857d0ff9073609b81cc85ab) (q (ReplayFast.packedGroup 6 0x32720fdc9ab0fb207cc18e81fb0f7e191429b443d87aa12e20a5c14b264110c63df81412541102e27b8b988813199427b81a30c990ff68fe8d2d0a2a23cc2b8833487d747f46968515067b15c4438432189da25fc19e876c820b199405a81d303e61cac8fe88bb0c8a2654229832102090ee61ed835507710f560188e8887a726bc3f742518f8a178a003d06b26f6001a123c24704a21efa0cfc795046a3b92040c2cb033e02cc0568081011a16c4a15814286e31cac32e895f0f9e1e0c3bf837087a31974822877d0f061c8c2128f370fe6320c64e81f30e361db4082853112ea114a197c4f7065e22321b8c2cb1a4e200c8de87ee85bf0dc4165910d05be50ac1e0c02f03650ef68358b42876f1d1444c43af84c22dca1d3c1790c3606441d343a98c361ada1d3c83b02850e8623f85ba87371e742ce862f10250906310824112e10e5e2c8834e872b1ba41c9c1110b0508a611e8228872300a435143758caa1dd20bec02f02f90dce3ce8e6e81031b24040406b8b3e01aa1b7c99713790d8e047864686bf1f0c858435d88161d920b6c16d20b50d463e18718869f1014218432f8fae222a189c13b0ddd0bc650c90cc85df074c0eb812323b9081616593b31ec107968fe865f09f20792029c2cb133e0814029801b003e1b9c16f878d1ca6443216fc075100613fa16ac79d0e4a464a169c47b00410b36a039178858b459c17e82958872099471c40af815e45b2149c14b124d0a2e51c86b88507166c30b881684bf16344b1420d931e1a04106425792da45d48c584650aa909563318c1884a3202c53042478cbe2722119c19304660622121c3fd00661e3c2548606847f061c2c2418f82f2063c9df80511fe508e635d82de825f1d2409742278d16460a0c5c18b006508765ab80150859084e494844c81eb23bc07a4205933e015c0cf420183e603c20facc53013a2d4a0f3c1490471073e16482048383195c845416d809a1e7c833415b8d5a1db421c87d882af185c8b0415580421d6c85a81ed0041054676b8dff0c010536029916a8293318464a84e51951050e3a383a6825f0bf4438412d9206302a072c2d70f66168c34587d906521d342ad855727a1038637a8bfa81bb037439a80e081c72d549438c1481c3013411040c38186317206ec04d0ded035664f8adb03fe3092061c60b18ad01ce21781b080d303ac076874c809b01343d8806906e240b499a884f2332266c8b480310d8a1cfc408821280d301347ae804d00d222ac0394069809a01cc3db879f0186168c906868b00d205440a187bd125e2402034c00b009a01cc061868b0e6a48342d1844310a2102440f80dd164638ac034873f09e608ac471893105aa073406a40dd809a01cc061844310a2207c0058409241a168c3db85bd0c120e5c12a82d5004208ac47183d308fa161a061c073009a002c06191991e4250141b1815b103e1cd416a825b0381030e07080c302aa04d406e8a410f2e0d7206ec00b009a01cc0708735018605540a88135039e1edc071878f0ef612a43de866901ba096c12140e3809a0544039879f0ee60bc2070c0c302a201cc026800b0f3e27d407d873f267e1dcc4bc82f08187002c0e780fd009a110c061873501c2207c3e3888304be056c12d812e81c3110c005804d00e6030c39a81cf043a166c30b812f0b920e5c3ca8477045624c406ac8f7071d030e2218073009a002c39a90a5209a50340fa81f903e203541ba80c309521bb433382a881ab01343cf8395047e091c34c83fc80e701347ae80e106de01cc06a80e5009a09a43d8837b025a002c49f84090f3e3db409a90ab047e1cfc47180e30b250396026859d08ba095a070c0e500e6035432c941d00d203840a6802f0b520cfc0bf862703190396070804d01aa01cc00581cf01ca4cfc221837306ea04d439a899b0e7e238c071814900650396026873501c905261d7831481cb03840ad88e30016073c40f82d507a6207c49888c3004211f479e83c081c3035432a859d02aa110c37380e101ca0cfc2c2937b02fe0622070c0d502aa1b9c8ba845d01c2277c0f3412f95b632ac5ad8475193e30945f78bd103fe0cbc10040e181aa052402640d581fa01cc00580d5127e3e0420480e1103e04bc498892b026a230c7ab831305062db40b6412f9eda0352070c93d01ab03f4026800b0e6a035407094050e7e38ac204881f045624c43e382d511ee220c097876a81c30354005807301c2110c09a82c4825f008423e838e81c30354039800b02b60f4c0e7812e81ab055422180d501ca4664331899b06ea1a2482840d582aa110c005804d0e6a089c047808d01aa0384a06895d02ae27fa113c15502b60084221800b0812013439a919713c6248c37e829482b71cfc0264073809a01cc0ad8f810373363c50a873f022d056e02681b90e6a056a0dcc04d00e609a41b78df90f720ef400589e70e7e1f7c7c0893f16822b1c61289ff17b6306c61482d3032e089c1d08c0082b701cc49f804d0f720dbc3cf82691bf20ef400589e706f61cfc12887df025a3e040dc815b044e03544ae899313da2a2452f8a8f2186065c15c832f1cb1089e32e81f50eda1ae40c1839282b709a44bc853d120616b423692f880e7056c039865d009a1ec40059199029a0dd4113415b80e60134177800b0f62056c14588770b024ca46c7867b075e) (ReplayFast.packedGroup 6 0x9a43a580f100fe055407782a680bf188432d92d50f1e20ec35987df0d0a280c0784007a6c6001c56280fc800f03f439e800702f2298c30b819105f9001e031800701fa017c010925b009a2ab43ca823b099d03f602f89848163092c6528a2b18a10196112839c80bf04b4032806301fa09a402f806b25fa0d2405840658e6a01940038063025a054c0a289030262013455680fd04d21e5439f88e31232239c010815902e211ec1c7822b055a01fc0584159828a05d40d88257257a060c3eb83ba82631ee43ce837704521d02096c12d158a018c096816d02b2001c39482c5009a3e3c55680210f2a1cc409886e7099d05c662b8c5d159e2f8462c866b072d04c655680210f2a4dec26786550b3a1cec49a412d9f1e018c09886610ada028c004805f80be1ed4134837b025904c67c7800902e23e3c003804d155a00843da879504d24f340ba837b11c606c448c817d11ce04c40ab818f08f60e3c11582ad00fe16520b8cf8f10bd05b61a587290f7209a41bd82a92822094c03f856d1d1504c6032800704d2018c3ce847720d60e3c11582ad00fa438c24680c720a6118c8df82bf1bee0bfa031c063158a3e3c0318131001207ec48e81530f6a1e740b6817106d107ee0a9879d090a16fc34e81fa82633e3c00480630cc2028c2b687b504d20dec09889031d5904c6031891d026107ee1b5842a80cb188c8274063800e3e3c026806302a60194004873d03f60de453186930e760bf4127834311fd07ee0268a951f1e00840328795099e01347c7802100ca002403187b50f3a1954074873b096607ec24981870b820ac484d895883f71ed439d8377086613641df834303020ac2032c06301fa1cd413481531f1e1ed40268a950f3a0194274816d08cd03f61bc85530952174a032c14500c9018e0108f8f009a2a543ca8063001203f40ac84ce81fb1ed43ce86e720d603f41bb8fb709461c3a07ec6e726f6167432a873105561792031c7351f1e4f3413487b506f605d40d8817d01fa00840268a950f2a2464498892b10ae3d3c7e480630dfa0a8439f8ae117520314136418f98ae319c62e8c5904960a420bec6e70e7e0dd20acc3790b36185c0ab817d031d019632a87b90f3a16743b1872d0d861e441bb87110bc9001e032844500ca110c003823d048a031c5ff8499001202c6134844c800f01940a78f210cc61e743da8499004215fc236800706ee10cc10483bf016212b40c2895881633edc149848c800f01943da846f0162053c331815926f6075c00381d10f7e07cc3824159829e198c581878f0b42106475840b18886053c27380f10d1a155c0f74065a6c6053c790804d182e43143da81fb00ca008437a80b101d20564243891d0f86322433582188163053c2b68c17016212d434e800908321c9c48d41fb809a305c8628f21097211cc0fd84e98f2a008448e84cf8dea133a25cc4b9009a305c8628f210f2a008437a84e9099f133c25b44e9829e198c13481710c7d133e64b8c631912158c148417184d21cd40b844b9982e053c3ce91750dce167483584ab001209a40b8c2a9055a05c403f90c280cb305c7908065096d0866115814f0ada305c790879512324d1449588e711d63d5c989806d09be086458184ad123a1824004849f8e4e127a10cc22b009a11dc2ac8b431d5a0864851863c896f253c62344b59e420192243cc171e42310c37a8065192d07ee0a783bd275d05c625a82ac82b31e74098816c8267053c2b680b10d3a1f7c20c87b50cc61e74373859d03f6056438781330a6a03c4366807f0e2502c60a7807d090e02c2099c171026512d60c283ba89570cfc3da873d0e6a1cec078834300fe062415383b11f6e1e44251c7310d9911ce0a783bd0dcd10ae1348df8875f10ac27d883b07ae114a1bcc379075d085e310869506f220ec3ef876d042d119e15482ad030201fc86183ba842f188425a4065829e15b43dc8269123a3ab41bd86c700c9055632d8621077a46442e6859f0ba6085c2518181019246442cf8155114a4e6a20bc091011a0c0a135c65d0f7218840358679181609ac34a415b84ca0cec157414b90761ed40ad405f848a017a0a0c62100d6197441d86b30d0a02cc3ef846f048a1a72015c0b50282052c01541418cca18c40a081d680571cac790802b05fa119c4b38417170d11be13289f088cf3fbc247846722cd04063da8100888b1e74a0144398e4a2eda162c7630889017e03e805e848700a400c824c82d31eec30d81791dba1a04300405586961cac02a82db06621cc43fb8445015a20944f9414784d205e46fc83790f061e143dd837b1c723b740ba8439028e27cc16284ab01e1051e12287d7048504060808169028d11b61348443089b05d42ca44438cc6053c5a6443b8f062e3a138c26902ea1d243a580b38eda03c449980ad0ff9017e0598153090e017a0bac43b02e900ae332808f005609c498b43238e463c5c85180ab002d06960d283fa84e34c7c24741a7830e46920acc79d0e46167413884f702b24dac53f81a710c61f4419142e58e8a244a0fdc59d03f5076e88e801503b507ee346933283b71c8c332911d208a114422a8f431df20c6c21781fb088600b40a081db09e222220fdcf490285048e332872b244626ac788878305ca3bec05a91a503a6048c22181fb08a5110e8ee87d714fd0b9621282e50ba2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0448f88c711e2072c30791c3108631e424c8ada81df1cc400140a1800e000c92d8c8700c61ca464f9363184a2e841a5810115b62b1463c91430141017e0ba8ea716cd000e031816d02f61ebc4a08003000e321c63c858d189614cc1198c6117423094203921a800705ec031816d0f3a196c310883b00be1acc0a2868501de24cca08883b0d0a24cc3da91b1055e056c158881b01e2000c1d8819082f704dc0bd816d062905ee031817b182e11b4004418f8f8617620bdc00702da305c7829363189632ac6438c9f02f6183c0c7416d80c605b43d78271001105b603182090e56199405a8171041a00243dc82690de20dec362816c841b082410680628413001c9b181371e0a312c64f8c870c1e32ac2b4818f831e4f3439f846b040f2b6c7048c24831f04dc00440e9821e50ca031c0e900c64d8c00387af0cdd018e07480630c3605e40c8881d02d305a41044063800e063c074806304ae081c5d08007190e31e4114826518f2312c30687a3093620ec39e873b0da20f140788669015607347a94229800e321c625860d0b1a2d6c612800904664f3439f8bef045232a2119c7c30f8a08ca12bc0e9019a018e003806324b62e846438adb1896095c63c825d04cb1cd4653425d8c1a04ec2c685b9117e232c7e4925b1efa19a486a90d70e62104c5f7847520e9095e06480e880c7001c0c789cb01d2018c1038ba1190e2b6c6258c790b1a04ec306806f10921f0c119cbef0e3a3252103c7af01d1018e074820704d6018a103c0e904ba00220f3cc4d191231ec8e18c62831f0ebc07441338f8619ac02340e9804204dc0038c9f026603a20bec79d0caa063a099c137000e2e841e69363184903a609b80071742079c09b8007161a08cc39d80e90b461a2c198873522ce435c8c284af24962864a0540e9846603a439d8735096604dc3138b6d0f32001c5ad8c87194e31e4206849b0f46360c398817d195103a6074868b14c503a62ce879d0f6a1e6409b800716b603a4643840d0c1e081c44a8ca90f8209940a78b03026641ac255423384ae04dc0038caa83cf04dc0038ba1026e001c0f38b0c84530d9c206879908be0e2411441e784ae04dc3cc800716b63254655840d0466183c33f8c8706f20bac4aa87350e62079a119c00716b61cf43e1840d04da31e42c7829115b60a94198873b01e201fc2ff8232854b163c39a8c87194e19ac3d1926109363dc446688cf1ea6318446a88ed08ee127a148c58f0f8620d2136c00716b64d8c3e1840d0f32099444e8f2117de1cd46438ca70cd616447be8251119909960038c2515b62b140ff906f18c1095e3818256831f063c507425784ae04dc0038c9e84af095c09b80071619098656d8f2118f1095e9b18569026e001c7828c2516b6092c9e68bef0f8a47e2125c74f001105f6360817c848b15cc3bc423d8fe214da11dc7db044108a615c87c51dca11048424007800e04dc3ed8137000e0882112cc7b02762b720b7c19502dd086696c8bb2842f04ec582421596a604ec54f419f85720d9c2068795210a445c0cf420d8f36500a0c7c59b09961b8a0bac3ff08022dd2070c1970bc1031e839848d0b91001e90e804d01c21ebc00380c71282270409640c782ea001c07087af009a031a0bac00701c21ebc026817512822aac0964175800e03843d7804d218a2ab40ba872906961d7421d85750afa10ac4478739215105d602680e10f5e001c9e6818f16ea0ffc5b340fd8c1a05d2003c0e1000e03f441d80210e7a1cec1e2834301e2043403f83a9282212cc1f9848912b103f607087af01fa0022104c3a7041903f6070816900421ebc00393e30dfa008423e87af01fa32342c6860d0f5e2ce45618c67142a326a070d36301c107ee3ff8b67081e2aea0c7c401054104b60968b2508062d9a096c40d08022cd2093c58d10690386026812d24b6049c39a80c7818e2efc20380e0824f04b492d818f03f61cd401082eb009a1bd423e8ca1174a2fc430887c5024d015639a805483f7063c096925b000e30ec39e873b06620d0c078807f28221c5a0c7c18f063207ea0c7c007025a496c5b6804d031e1cd401086f5174a1cc465687c1024d07ee003812d031f496c61d87350e2d05f62c6838500dd04b692d812d000e05f418c93e082db094c0b6417d8c7631fa0bac58d0f4615020b8cf1f097e14e20b6c2a9055a01f44818c0b0de200d4231842682ab1b24358412da4b601340968155004505665cd8407184105560268c6b080e3bc2098c5870ede1dc458a86d2825b04b400393e123e201343ca8131123224c447388c302823a3c77841418c220082098c6fd10f504b60048ca518a2001c63f8611009a2ea407e81278f2a0a1c1c4858681fb1f149e68bf4818f309c2038ba4804730ac2038ba8800f001c1d780070192001c0118141000e196c3da86210d661a1441d80230f3a017c0a980fd04c209942e980c701e246440c884690762122a07ec0070cb618843598685004603bc41d8933055d03be1c986b880bf20ec32d86210d661a1496a878f0b42167c3ef8253120e03c2011c007042e001c02f81530c42196c026883b0c261acc3428063004246c401180ef04c2099412788ff01e103be0268467055e0ef41c98126804700848d880ef08ce008c151821481df01341de82a51035018e32d86210d661a1441d879d009a) (q (ReplayFast.packedGroup 6 0xb0c0568307048a006c121425d84ba195c324878121150976197856f0181095e3938303060e1de416388d084a7000c06e8b6283cb1e1c0f2425180060eb20f3c47103cd090e2118b6a833f31d41218c73033e1bcc63742438486301c7c4825100062ef2128cb0104a2090c0058c0684a30f245c4424380062ef41e383cb1712013458042418be64e1a119c67b06521f62112cba908022fd20f3c6050bf9077e17380f483bb090c21e41d58ae64a2a0cfcf5d18e105b66ca8ba8816b02d400190b90df6013458740b582da32bc4f080b482db4b0c65340b582da002405a8ac518c502d60ee8ca703aa067c65092e50169075600487c10e6232b205ac79903ce2d7405a89c515b905b60ee8c7b016a2b740cf800317a60d940b68c89136211641c18b5f194d05b665380b5044a000c5e98365070631ec3cb8add16ba10445af816d071a318c43781d5195a1f1c3e182d7192d07565ae8797016a2b74208896e833f2d7405a8add0822000c5e9800b174a1e641b28ca716be067c65687c103be07520f3c47b1899077e5408518833f002c6538b5f16ba000c5e98ba506ca02d456e8411033e077c631816d03ce090464b41e7816a2d7456e841100162e940018bd306ca329c5af81df18c605b432d819f17e21e644c083df191219a41cb41df83ce313446f81de83cf067c5f887c50016329c5af8b5d00062f4c5d283650f3202d456e841103ab0894434419f816a2a040cf83d118c5067e0058ca716be2d740018bd3174a0d9405a8add08222a0428c816d8a1231ec11292c7071a3a1443686d3118e1662098c2e309d502d65ae80b5081a077205ac1dd0262197c5408383033e329c5af80b510ce3f240ea816d21d202ac22887f5028507565ae8cad046607545f840b580062f4c1b2865f150202d41c68b0f026a114422a87f50682072c3b68d2c833f04c40f383ab0c42067a0f3c1310756079c644825118f60e0c6538b5f18c6000c5e983650262197c3049059119221bc1c681350dfd09464fd813083cf1e640f38bf10f8a24c20f3c1310f32243c3678c96833f230c1d5861b03cd04c6653825118f62d740058ba5081a1e640cf8ca116be4b1c889813084a3067c0018960833f067c00181da833f2d7465682dd17e207743e0819f194d07760058ba4816b0f2405a41d586ce0ae42018fdd07c505b6091816c816b000c05a416d908e329c5af813502da077427a8c7b0cbe411462681d508fa351412483b903bd05b64238ba516ba10346538b5f09ea31ec001816d17a6325c1b2838d10da231c97f847d189908ce20f8ca684631e64128422f800644da114cab502762f0a10cc67b0cba1e043be864b0fb207c41948892842b0f245ca420d80062e548dd8bc48413153c2b5420793322e820f1c94300621b620e5c7d708a1064610a8b2482ff4e8c0bf822f168e2c920bfcb0d045e2d6a0bec21925b22aba0bdc625075505e60018bb515fa0f245c04147800626b2083c00302fd030e0618c52820b000c85c40b58cca02d4082872313560faa082c3fd016b02d40ed89cf020a02ac3b44105820a02d433281d303e6051c53040b5820a1a0c33289cf0e5602d40e9810703e629841b88320820f078c1f5410582f21cac0828fe1020d05e65e88175083e19ec083417582ea1cc45eb417597a21bf45da4075a21a1e3403a416d8cb21c8c27b840b278e26243c0878b0d560c8a0b4c78307f5059678f9325163a14c20adc23504622d8c0268aee828f107c5e8410787fa10244254101846a0d9c20082b923a623d447e8fc910b617dc1f140ef8b3629ac0358e4f06d2327c09a847701de01345cd810102b62b54083825300062d645e5836510d647c40a384b682b7166c8a641078cc203bc0268b9b1c9e04d464f879d081e041c47e886f02b63c445ac415b846a000c1c683651795041e2cd80ef009a2e6c1b48477193e041c5ac823523e212dc8e981478e5e328a083c6610b361874077810100d629ac0198c9f23e212dc1a58263055104060a28e4e81df198458584a117360f240018bca81933c8472790f88167147c29040a1a2f24332032c7991f59000e90e800300c704dc06e40558cd2011a003c5692499000e09b800700064d8c337402b84360192001c02b00aa000c30d81790322207202ac0a1037600ac92d800300c6001c64f8f0517423e246128261080e01547018c4b18c2158c0598ca90f8245fc1e18f7f192a137c4be40b38e6200aa050d25b000e327c56d9363184a07fc5d08f05155a000c62580c918c202cc63c867f039a0282059d25b000e312c630856301650326015806300aa000a015c00302d200aa050c5fb108500ae0019363005602840038ba1184a101c0bc8cab193e31842b38f0500c60b641cc8c4b0afe032413085af1c060c942448d771c820a1c4df81651eed03260038c4b174230942038c611e0a07fc0598c79039a12246bb8672816705f45318c950cd21f0c496402b8006018c05982eb052a051c16d802a8167001c9b180a100060de44aa8c7917423c146558adb0276309464f8adb03fe312c33f85690d5223ac46085b90ee2081a050cf650007000c92d80630142001c625834b01de309441d873d0e76032439a87f7096602cc2be807f0912041a077c94100c50286001925b000e2e846438c9f1e0a018c9b18c25080e028463080ef1952) (ReplayFast.packedGroup 6 0x1a4473f882324ad015e0278617011a00b434a805727f6495c027808d005a015c013806a80af023400f80570505009e30b802f004e0a0a035c08d0c2e013c0168695017204340108233006601ac23181ec80d7185c0278095011a00b411986950c26127470a8063155a02e4086806b00421ecc001859b0bfa033c79785c3149501ae0318f050c26166c3ce927d0b8a02c423b89bf035900b630b859b003a00b4018837d018e287404b86551421013e30b86130f66018c2cd879d11c607ec0278153019201ac00e821b0056410c330908b01de0cac0108f0500d21f9c2b491f680d7000c30b80c900d602343d980630b361e7411986950316055c40b820f06720d6a0c5c08d0c2e08cc3d980630f3a4ddc02b85d3031503263d9859b0f3a17c2035c61702a61ecc03180030f3a0c14181806b02ae393c06441538e5609aa035c14502a6185c30987b300c6000c2cd879d04363c340358021049a0d2c2bf822303d9013e30b87b300c6000c2cd879d12d217c413587cf009e0c140848347041605140ee420b8f3a1ecc031815701930174111404f8c2e25a4135804f069a082c064815684d71ecc03180030b361e743e6861d04461712027c7b300c6166c3ce83011282013a134c85d07820fe2130cff1060d02460188260805300a4048426582e637fc01987f100ea010a130c7250d960b241304263806616c49e5406b8b361984395806b14263e149a684168123023404887cd02120ecc1a3824c84c31b7438f4257808a150a092c1210d62049207ecd7b01f9094e294857e804f009c9bd424f8c1a4362122c579122d079602681e48483100c6cb4027805a009c34a90408467023434a90e2843b000c5e24219826e2c4a109c003156903061e680c084130e0c0bc41558d8605520f8c2d506e107960018818839f000c5ce41b9800638820d8c02d072106ae0fb82408347000c980416b8e4a073a02cc5a500b1052e0018da281e703cc10e41178d8217ba088c00305c103ae09b8b9a81671e645c64079a80e01e2050ce8d277101ce00183c917ad01a66158251070601340608b12804b04dc5f5400f804a01cc3a5867b04fa363c007936903e2224a007c02500e61d2c6c78653001e1364449400f8f02003c03480250cf601cc13e87b10ca606e49948279016627ba012c00f014219ec039827d0e961cfc3a487b100d2363c3298a37022e07c4078827921e20094867844702224ca2012c0730e9219ec39f8a3704fa1ec4007811700d207c413c8d8f0e9603c407591af073618bc2c080a1004a03742808c5f276a00c400f93290f9204340e683031a063594674824f04fe0642007c0a100e61ec46c79259137621dc034867b02d6068c0a58523001d068e03980a10e9619ec39f827d0e92363c51b81f1122905ae05080730f62496433d8af700d2194c0d1864c8143000c329867b2762009406e80730e961cfc13e88770e921ec439a80691b1e188499480a10c9a19240f891af0f0203c413c8005021a06a496e82ff14dd028603993290e7e000c3d8816b0f021e3c05980a082d7009406e80730e9619ec39f827d10ee1ec40348d8f26d207c413c876d05d205aa0d1c003124903ae089932880e7009499485510cf60794075807327121d3420481b080e7194c0f293290aa21cc403981ab03461df48aa41e5a652363c1048008822304440c4416b82d643320d1c67b0fb208cc0f883630e9905ae31086d680e719ec39883db146d01a60d1932902d60f3c33d865300d2036428a80730e7e091451b407380d24ca42be88770c4a0022034c06902d601cc10941b18cf616241ed874c80d3068c994816b0cf6363c3ac8113000a23cc03485890b05068e994867b0346114c3ec831d022607920d1d32902d601cc99e892882d7154499440738cf60f3c329825302d601cc32481a30a964ca20d1c6530cf60f3c129816b00e619246c782190362440c3be8233074a1c6c1a69329021a3f1a0b5c2530cf6363c69681a30aa205aa10cc65304323c420d8c6530cf60f3c12980730c92140401781b101b219f4479833480e71e1c2d580730fb1094e33d865326d219343c085a91dc2155c881850082b7056c597424585e2432a0fac1f5013a4f72121c479004108a61b280fc841315f43fb41d584522d8a0d6c003178d03061e58252815b195c39381d50e6202b489480c109e612947ad40ad83aa487432b80ad048615ec07581ad04ae08243264243815a15cc0ea87310486195c393912912ca09742108146815b07543988727015a091432b876684bb1f3c3c183f48487075405687270cae090c122873d09b209742b9801908ba201a12ec72706ae1d7212bc1ad15ae261a122c1a902d22e5a0adc15b17a101ae03586e083ab075427b82438cae1c9c12186370f9e1e0c3eb83f6848719143e7879f0181075639386570f9e024439386570f021e0c4c381d504864a2a0eac7810cae261c3c1809103aa090e641857283ab1e045cc80ad0cae1c9c3a8810b0eb902b6393865704ba090c4c487cf008a07541838301015a005a0eac2430e4e195c3e7856f282e262412e824505860bdc0ea4245808a1e0ca0b872706060fd405683868487097439386570c8a13bc12187cf0f06011493f83f707f61494056857b04ad090e12e84f309de191404986570e4e00b400d837f112249fc1fd8525092e))) (q (ReplayFast.packedGroup 6 0x21c206dc7a304bd033e61d80b501931bd463c40198032289a063c0191001030600c87e0817331945a882b917c1029e1ef8621122e153c1ca40a58276047c1c6409780c609dc09b8179012e1c045d0409784ee04dc0bc800307921c045e84083884a020a048c5690041022e6438837192902263d48063025a3a6c0be4087842e2bb2042c7b10495020e031813708a2051a03cc6f9004101de1a8802080e7000c5d58b6707922bc2035cba900e6086202cc21d042a2c1a02bc01d08fa08ba027c3550209010e2a782008067010c5fa8d2d23fa197c019813503a2068402b404393f6013c0214057800a495a027c41d1a5a47f432f8c7f006604d487481d1021a065430d8c8d0042013c4d58fdd0bc221f446191c3067a319a027c0950abe14b48af8c6680671144019842517e900ce019804380162ea2019c41d0066188463f403387061074304800f1936165c464807310de2c4c19b8941172632aa016c00f193d00ae12088b32231006609b8033003204dc4fe802b13660134060896a8057006409b83c713f900a616583f9086e050a00cc019234229d40218029150e0064893890b00564e6c51f40298052018c4d94029870602940168991009e00a44ad8019010e022c04287cf0c5a196c52e8a3f2202234c275404f810a02243cf87c90f3a26cc51f8a75005621648bb402d8052256c00c808501120b543928a3f0056220401689eb03e20b2c027862d0f3e05a467289b3035e0af409d8cfc809f28b44ad80870116021452e910111ba20c427589b305be053435d822b14ea11fc4e3402d8052256c00c8087010a02241ec84050f5a0f9c1f489b308260db43cf89cd0c5a42ac7b681b7089e3ef41798dde805700a44ad8019010e022c042882f11b613ac88089b3128a2972014c0190106021c04484510052002c4d9802d150e26d43bf802b1006013a029c7f501e1013e39282cb07a500b600589b308a229d4893890d11061eb421289ea8053264422880190cbe020c042808914ea00a44b5804d000626cc4e6840d22ee08d41b2885510a63d3c7e4838d0f5a04d44f583451052186c0e580770fde34b42b8823e805329d43808a1e803300a4027805300ae022c0438029009e014c52e8019147e440446e88830f5a00b200cc029009e014c52e80870116021409f89b3014a2edc4ad840f0032071c2a388270b223d5c7e48a4f0c661eb43d98669193a27aa00cc04f0052014c52e813f014a2edc3ce80870116022402c86351d9e18cc2c58a4f0cd21a6c30b87b30032460c3ec883d2722398a02cc029009e014c09f89b311ba220c3d68057a23a27aa029c00b1e1e3d943118053134e290c5048a330b1a44744ec87ad10fa230c5958a5480a73c3c3118f6500b23d94787862300a6237444187ad223a015a02cc05311ae230c4d2899d1346164459589a880af014c46b88c313ae274c2c78b2b13b9014e043808b22023b3c518404f805229a45298f65148a1644043808b001618d407588dd11061eb488e80248087002c052403380062732016c00b136500ae69489ea8053021c0428063005204dc4d9802b13d61eb4440882f005a256c27580a50ec628fa016c063136600ac4f587ad10fe23e44588857010a022453a9177224e264454381230e6228b48978a8c8057018c2128483044e293c015895b03522e6453d833f07f2005c38d9340805726cc0438085014a1d8c51f813b1eb213aa014c063010e021453480eb005225340528763033e3d9409d84eb148a283441588c3049d00a63cd8063014a4952013c451001e10bc123401d83722e8200dc01b087200b200dc79d0b361ecc016801d009e009c2fc80430036000c014861700560494019404384361b2c0b540338052018c1c0826502aa3d1a015c61700361e74001802d009e00a42cd80c6804f1cfc016401d805a1cfc001802d009e1e74014801d06e6006c39287b300c6166c30b830b02ae00ac0928380803b1b0c36586170506010c358401b8c2a00b4001804f00c6007400d8381063e219200cc79d005a1c9403187cf09ea1d8c048801905ca0d3401380a7012d009e3ce8003005a013c013802980c601e2013c02d00c61e7439287cf003213d43b18091004e00ca00cc0190051013e01684f51e42185c3ce87b30b3600b4029821b009e19549b2815d1169013e01687b30e8a081421b87d702a2079c03a402d8c2a3c840318003009e01ac8fd8063009e01ac30b802d0d2a127402b80590692051a02cc6170f66166c02c81770a7e0bf44ed80f080b3185c3d9859b0c0214fc17e40578c2e013c0168695093a015c3d9859b012e016406486010d2602e417e40c98f6605dc0b9803301720bf407884a70bf902e621a82c304d1016602b861300b202e406487cd0e52094c0518181022903263d9859b0c2e015c027802d012e01640b980330172118c2fe879d00c6000c18387cf049a170c03f8a4a8173185c027802d0d2a015c02c806301b6025c30980030b36055c2e281810f9a0454183857f049a1cd4139405980ae013c01680970c2e1a543d9859b0c063fd42cd86170f6618043348603009e00b434a849d01b6015c04b8e1500d6184c3ce85c5102e1f34084805909520c1c1f680b5274e018c55680211e0a093439b81150abe1bd464f80d51259025e30b859b003e187414187cd1c3d01ae8c184250d26) (q (ReplayFast.packedGroup 6 0x1843bf877d0f3a1e7c16c8009127209247868b6b053e302c258805080130b6403080310112012c004804f1dfa4adc992801f00f632cc663921d004201843cd879d09a2333c313911b0bba02b203dc061009e3bf400f92b704ee008401d84d50f3a01843cd802109ba00f431386ad022633a469a8d7d016e446c0f081bb015a10fc7f6403d89aa35e201dc03d00763512027c0090042013c7b5805180a24a34664405189761324663404f99d6132465940098efe1df43cd82a3001a1bc43ac8008801b487403093250bba0032025c08900620b6403087cb0f92014405d807b0546012c0848d550efe1df43cd879f1afe1bc436d804f001101ee05d803100a20b64010807b199a13246bf40bb8062022402882d9004203a493b807b821601843e587c91e3e50bc29880bb00f6007c83c802100c21e6c3ce8d2d0c4e07b2074c0610f961f2402580e902133c7c082d42f0a6103a6151807780421dfc3be879b0f3e1bc4004835500ee0412028c02100c21f2c3ce87c919e2039c674848902e214dc67584650986123c0288cb281cf1334010408980620b6404480e380421e6c3cf817f19c2352c38a8b1a81131e6c3ac822080630b64074803100c21dfc3be879b04421bdc3978d231e7e0a62018c0e9012a0b6401080610f961e743e481090062038c0b8848901ce047c0448cc6823f13542668ccc81cf1e743e580610f92025416c80e9021200c4071817109123c7c010879b039a0b643e5879b0f3a1e7c6ba8d7309ae14346bc823f030e2b3c0fa8d0281c700843e5879d0f9235fc26684db1ae2047c6644031804201843bf877d0f361e7401880e31ae213542688cc91b020a8c31386f10012039c1444031862e487403087cb0f9205c477e8921264a00c49c4872f05a1042601084c9012a00843e5879d0f9212ec26081091aea333408fc4892082508c028823c8213008426284bb092a02543e5877f0efa1e7c0718cc71a8a35e415181870de2354c68181d71a6a1b6c0e1884081c7044c90e879d284648e4071800d0fde1142074c095004201843e5877f0efa1e6c3ce87c9021212248208171023e1324a11812501d20a8c02886f10fe200243ac8536824b33041718cbe8213025401080610f961f24084812502e212ec08f41258f361e740e6411f9a8e0b8c6ad41099a8a0b8c6ac40fd82fe3532071c0ed0009023e1cf8bb080c3047c071879b011e0184110408f82120c6c08f80e3011e0d4c07e411f8006038c3c192a3281e4fc2084c45101c503f63be812e81c7023c39a80a881b71e6c3cf8e82819f0074064c6fd04a102b60fc8a21000902a63cf879b04a21e6c3cf825b0039023e3cd80090f36023c1aa86f6811f1e6c3cf801d065a0412044c4db1ae9016e02d8fee810b04dc01086fd196201d639a86f5016900a604487f90692021403a80930051021604487f90692023c0424089811a02a401480858342050a039c65d1065001e0038731112d001e44b800700e61f441ed40738f6a008409287a90f6202d40a88007001e38543d98073039a1bd45e88229190d01de37a801c80e71ea40674007800e1ea404240078f521ec405a80c9000e01dc05681270f521df406d8cb10f8201cc443808881b7001c03b877d038102b609387a90f6202d43be86c1038232c2039c12501b60d940038077024e04243d487b30f4201cc64587ed063232a2039c12501b6001c03b80730f521ec405a810900c6389c3d9877d06ca270c3e3858d110632340568be501fa500c7c480e281fb0d9444380fd0b1a4c9c46385b9004204ec37a8ada81fb2d545698021027603f44358c8681fb11f464340db800e04943d4810900c6389c3da8bc302461ea43d880b50d821f043d987b5178a16343d0811f1d3640f45d54077824a01cc3d487b500ee2f0c5e58bbb17a21ecc3d487b5178a1ec405a86bd08fe2dbc37988c5117e2f5c47380db0da62eac115815b03620d2c39e827480ef1ea40398125000e053407e8077019f1ec406740c9819230ea07ec7a90efa018c203840f01121ca41a5925503f6495c56340778f5201dc09283650f6202d408487b302a61af431384890042073407e41538f5201dc092814d06ca1ec40318e270e62163405a89c3195105363d487b3062901de3d987a90f6202d41968c86800f1ea43d981250f6202d408487b50f4201dc0038c9f0dea311a03bcab118d2053401040078f521ec405a800702a201dc3da8bd10dea2ed20a8c6bd0d8232a203bc12506ca1ea40038e150f662ac43d880b500c6389c99388c700420d446368e511929001e00387a90f6604943d880b500c6389c3da8731194a2f5c6468cab00ee326a0a6cbc51902321c1b287c30e1901de1b286bd00ed001e3d487b3024a1ec405a80631c4e1ed4003819f18d22f0c636836518f21af41a88c3a800f1ea43d987b1016a001c3798c86800f1ea412d8c9f0f52096c64a87a90f6202d4084866b000e0082093c7870fa229fa092c7a900c61ec45e0407380c61ea40398d108107018c0418146824705d45ea411f978a049c55a40738f5201cc08ac097161901ce3d487b1016a04243d987a100c61af408a8365012e051c041805900e62c143e2858d0a8211f410441158f521ed404b8aee821b018c08841098f661ea45b640ef8e7e1d82055cf49015610c2075c7490e961ec42bc876d0d0e) (ReplayFast.packedGroup 6 0x33e468281030892019c5d88b75158e0d9401b86090c360614285820d19ee08dc116816324f220e4060403780421314684403580221e6c3cf879d001211541178019001a051c03f8021003e1f2c6b28d35089216d4681818703021acc1c3802e80331e743e4807323fa1b7c14b40118042003400487cb0efe1e0c3cd879d0f921e7c3c08011030e115400e86fd04a2006498892a31c9220cca0a8e2312f100663ce879b0022189c006818500324a743cf800908aa007401086fd04a2051c03f8387130500c622084491a6500be00180090f36359469a8d131ade112404740198f360024006801108aa008400f81850006156c00c80411aa6359469a8d1308920e8c5d8401180121e6c3ce879f002211540a5401180420044017801f006235e47b5942f1b0e13046c0403180421e6c3ce879f003e00746bc86fd09120944295825680230024006803100fa00843bf877d0f361e743e4879f19e600d41838011005e007c00e8d790dea3fbc37880b4806b00246b58003006a3534173845501b500d6010879d0f3e24e42478d79005e007a018c097001a00243cd879d0f921e7c38a93ed060e419407e4019801a1e749d6400d8042003426e800d007a1e6c3ce879f008a00642bb802f02950066010879b0f3a12241448cc6801b00840188ccf006a01440188ccf001a1e748208019196e07dc2f48106803300c43ce87c90f9612244198ccf006a332403380091986003401e874f0eba1474295857b199632cc1c3854501f233140f48018806300243ce8031006e00d46b58d79091250bc231850919e62dac14d81df1a9900d6006803d001200d43568542806f135401040358f361e742f38626806300843ce8035091200c201ac03f0a1200243ce879f009e359c022852b19d600d407a82d905ce0ed46a340358012359c13b828d0076351a006c02f0f3a012c0068035006e12240048d651afa1f2c3cd879d0f3e34d40f084490072340c0c186b3029635e201cc79f0f36025c3ce80391fda06ec2da4037807a0114006803500121f2c3cd879d0f3e1e042bb814b006e35b46b28d6b0306410428e852b0c4e19246b481d702ee068c0d9862b1a4100de3ce879b0f3e011401e85770296012c0068035012e00dc09081831af2362469d852b033607842248cf303763e6a01bc0450096003401e80350aee1e743cd802100064f6c0c986270bda05dc2b98057007200dc2958d0280af0c243a780ff099234da006c0090042003422a801f8f361e743cf8056801b0114025800d253a007c2a6800900b635940018d1303d627e40208d5280b700f4022800d253a1cd4783401f804200243ce8d6d012e007c28484d51afa50bc2318b6b19ea077c6a7401f80121e74244801f1af900360258045007a003402d8d8900ba36143cd879d0042189c25e8577091235f202ec79b0f3a4adc01086271afa15dc144405b801a012c02280711b0a4adc02e8d7c801b012c022805b001a018468a8071898e0082030d2b71a2601762698020801b016c0258045007a1e6c3ce8d17001a008431384bd0aee1224689405b8096011401e800903d6016c2ea85db000600346b58d8113f2078c6ab400d8f361e7431380090f3a15dc2ba8455091200346b887350965016e3cd879f005e0832025c7cb0efa1e6c3ce87810096016c66786010d662db202dc04500b600f4004879b0f3a189c2bb8489003e331a02dc04b253a32f4010800919861e6c3ce879f089211540c48bb9003a11f402d8cc68097334402287cb0f361e7c0258ccf005e32f4359869b0221012e004818308aa1e7c3cd801d0f3a08bc0048fe9196a1f2c010847d0b6a331c9f381d6808b00f4004854280831bb41998942807f00c4010403d80421e6c3cf802f019d00ee02e80090f3a1f243cf824907aa43b4248852b04c100d6017879b0f3a1e7c00e8319045d00be0048454803f1154006c79b0f3a1e7c00e822f08fe06b2004c7cb0f921e7c0308021243a007c18e802f001200d42ad8c0921020034663811f12421d649c48171055a0bec49c400d805e00d401d800d068e1d64054403b806a01842ad90811e3e125400f87cb0f361e743e48531007607349ec403b80c200d40878f0d0ab64204004921d00421f2c3cd879d09ae13346bc8d531a8a189c0c381850d6a340c6898387023235ba01ac00900ee00ba004c02f003e002490e802100c21e743cf820305460a7c6648051197e13042449041199a14242958005006a32cc0ec8697197a010452b803f0376066c65a402f801200843cd8221008a10a200fc02109aa012c03087c91e3e1f2c0388171285e14c477e802f0f0201ec5c3921d0a9a00f4499878305ea50ac14282fb00761e7400f879f02be115c0b286d504ee35646818d250dda046c1088d5280f7012c03087c91e3e1f2c0388171285e14c477e8095007a1e7c49c807a80e31e74244804b00e20084044874309b6047c6ba408980c2012c39a91d8807b012c04481130a9a00f43ac8582807b012c03080890f363c7c3ce8021256e137401e86270ac20882044c06100963c7c3e587c9011204140b84089811200243cd8221008a1eaa044c79b0112011411040898f3a1e6c28484890f3e0924071809502fe1442027c4c90041012e04b802100621e7424485090012008426d84c91afe14ac07a8cea806301c402840098042)))) (q (q (ReplayFast.packedGroup 6 0xae32f81cb061a000c09a90e90cbe072c35a802b007e14b4188410387be1a1c09a80031972196c310845b0319037e35f80df04b62e4a080cca51d9e323207fc057019a171a07ec2d3001903e641080f281eb1cfc10340f38fb20f7c00340098f6201143a4800881e3032c04a80188043183c01040e98c5206d200cc64b00310396326801881c7193c00c40db8ca2006206ac68d0031034e0d4801881a316a400c40cf8cb20062066c6550031032e2d1801881932504079408f811e089202dd2eb00b503060ff8a668177003400b8f4c816f081c39f82d9174e01cc5b3840313ee0032059c33b010502be09d8383045d02b60ca835c81573d3c1c680a9846a0032052c3c70425005e09b8016814702d4196800c802f005c00640a184b21f6204ac68b0031023e02f89e10259022e7d28ac681130dfc0d24085878e2eaa03ec97b003101de3f286e5015d01d620f800c801300242804073810a0032038c195032e20fc00c4067a3e61152032caf70031015e2ce801880a30b3c00c404f8dce0062022c649003100f695e8018805725040bd80450441003e007802b006f2784453402b8706197c007803d04a2009e12d800c801f0e0c001865f001a47f401385b7001e44740668019009e08bc0d6802b11361acc35c828b072900ae23f8ba3113d009e00680270706008437a80b50e6a0322013d1fd0cbe1154228800f005601d4013402d8c1a008200ec60910860082006c06700c62e8453b807700fa44745f7801d001a2b6c02b866500a211d40158c9f00e22a9c694402b8cca01441fe86850d0e4cb405580f0801b00740158c9f0cba00344c08c86801b44745f7802b005a00640cb806317420d9c03e8b5b081a003463c813b0042183412780a5117e23247e488310262397a006c02b005a00642c8911d17de065c64f81bb003a01f40318a77001a0f7c01b86691d2d00ae00e911d17de1f140318ba100fa2d6c206807719563c1403880b307c2198441788db1e9e00842b4802b190e296c30780191efe16743348a7f257a32a40ca80d0805706ec20680a30c2e190c09a8019066e065c6ee8d28803b44745f7807d16b601dc655843f00c62e847828c6101de32a400e8adb013a019463c813b00e61a5c120802b01a2231c26f8149032a37bc3844073887e01f4077801d15b6018c5d0806518f204ec5ad8077223a2fbc206802d0111019603e843f01de007456d807700c6000c88e8bef1e0a01cc03280f3193d0226630809d195600640cb81c9105a00844588a2880cb01dc0318f0500e6029c64f40578cb202240328057193e01f40388bb70b3a09542978b0281131a5c016406580ca01f64a0811480eb042c177406580ce29dc21f800317a200740318ba107920edc586401d984a29dc00e803f0e5a0bb403a806517dd01d6147925680cb309400e803f0e5a0bb40078063174232a45ad83d9048e0d6422980538826019200ecc9f003a11d403a8c8700a601dc396407ba6c6258203bcf890229014e6308ca900a6006433580a080eb327c6548c6100ea2edc0298c79003245fc010407594ee19c43964073995631843e283d903761014039807509be07bc4b686690c12011a03ac7c5080a247c459851716b6025c0338941161901ce65587c518c2101448f88db0f8e20c42b380190116065c52d8073138a01d2039c47700e6027403ac01b16b501ce0e4813509024582038c07115b600745f7806317422d6c001806708a2076c2098065195101c65ad80631742103463c8697103e06ec09d807101aa44745f787c514920904981892b0032231c47c8fc90e120b5c34580e5195211d415d407198f2018c5d0813b16b6103434b881f00e224c43e388c310621c240e2819500ce44745f78a490fc60062038c7c517de0076031911d0039019e031801c80c304dc0f2820c80bb003c00c400980120b3202dc00903b9015e004908a80a7002492a405180124112027c0090195012e0048ede808b0024959404380120c3a020c0091e2100fe0048b8e807b002493e403b80121f3a01cc0090f2100de6548ba115b62fbc4a98b5a806b2ad43d38ad28063195c00c402f8012500a00fc565004100660108137192a1bf409b8c9b026e325409b801780ea0082008c04d012e0862006c6210cba1ddc1228142801300343cf879b0012004422a814700fe01f43ce822f0042007c00187cb0efa1e0400c8031002e061c0c086b90d660e1c0178fef023a180c0e9820d00861834193821e802f0044018879b0f3e1e740048455045e0064006814700fe008400f87cb21d200d40c280170d6a154408e802f0652014a00bc00d006a061400880310f960744874879b0f3e1e740048455045e00640a3807f003a008400f80030efe1f242ae86ad070e07cc01780f1002e12240ce832704ba069c1918d0f1756036c5ea8b6302022ec201ac01100621f2c0e8879b0f3e1e740048455045e0064006814700fe000c3e486b3031a0e1c0f991b50252005c33b825d01a500c63ce800d0f3e1e6c004801108aa051c117801900fe000c3e580350b6a075469883c7155e00dc35983870062358a01bc79b0f3e1e74004801108aa08bc010801f0f26182430d820d24ba230c00781a30f86106a01ac79d001a1e7c3cd8009002211540a3807d006a123c22b904103363fbc001822f003a008400f869719fe) (q (ReplayFast.packedGroup 6 0x27a005c01700c6009c1288017004e329401f90a508261a04633805d00c62ea400283d9011e002c01b803316c22b840708639114500fe00b802718ce329402e800500c62ea41b38c8d007e2d840228ae1149a01a2022c017004e3294031800f801e2ea201fc017004e018c01b82508053009c022401f928201aa00ec91f11e204d400e400580fa01545f0806316ce27b400b8bf50106000c5d583c717b60014012800b085a2f94053801f0b222f8c12185bb118a22c497783b700e50016014806316ce1e64002812d17c2005c01f8bf480d303bc039405580c62d9c3cc8be1000a04b400b8bf500520174012803f9232159c3f4800317560f1c0338bda8053018c0148b67010a00a44f687c100e60edc0414029a23a011400687c1005201ca00ec055011100164308005002e009c5fa4005a23a01cc01f801d0006006c0318045000a0832022c01700d1001603180bb000a38cc3cc87c10116246447c8045078e2eec04d806300ba04441ae80c1032a19a401e404580c602ec0028e330f321f04600807f00ba015c0668111011a137c02286690042011a046c7c101fa26da03fc00500c602ec71987990f82246447c809a803b00fc03981350036001403180bb1c661e643e08017123e236c47880a500fe0074046820c803b006c5708ca51856007407f84e5020102360028063017638cc3e08799123e029403f88db002e023402a84e50b223b3c64981bd15a9015648f88b3026a015c06680ff0b96182423b80b1137e144c0e184df15aa0154022408d800a018c05d8e330f821e6448f88f1014a01fc09a81110113159c725818f011901fe09a800500ba13940068daf0566196c31092d50eee1e3c2eb403f8006001403180bb1c661e6403987c10166017448f88c7000e005c052810d0112137c81f807f226a466c045803f17ae2ec45e283dd01960254541403f8f32005c1e3803f185501fe002806300fe02ea044c7c1000a01740868063017638cc3cc87c710de247c463882f011202bc01a4089800e001403180bb1c6644d48cd8089158e2ec40308365019602541c6804501b608ac3ec87cd032a0fc489884ea81130f1c55a8bc51292032c04a80888167001403180bb1c6601cc00688ad014b018c0d6409b89ca25cc006408597b6000c042408381062052009c0b10025024e0188040811b015c06682c08113065406d407f80fe0752043c25b04a101f600b807c80ff0f1c2da407d804e01341c1911d04a101d63e187c1012a0144039404d80c602ea00dc6170c2a003412d859b00ea013400d847705a60da46338f890359006e30a80a3003601de39f80728037185400687c1003601d4026806f002e037a03ac615047501be096801902f901b60318a8f04a20edc03540658d8202d202fc0a301d6245a02dcb2507b202da024c05f000a431201fc243136d00e655d813b17c500d60528ac6805f090c01c4023809a205200cc0050032218416e4019807e00640028861004500a6379873f0169008e00b872d007d0066002872300e9004e0108a6c800b000c017801920a200647908005084a008c00680290d7e018c05d879501a6004c0304019800a10940118019086e10d401480630176005c02480d3019e03540e9808d1401008e031807e8033018c05d800f000a109401480630176005c011804901a6033c00c803500ca0344049826304de01da024c00d035a1f043ca84e5009230ac6108bb90b1e11fc48489b7115e23dc46192db07160e82024c1cf09ca094420387c10f2a0b4c4db4023800a109400680290d7e018c05d87951e4201f410680138f82164400984e50046101c498806d0a4e19ac5e540238b222ec461083650f4e19ac1af4013977630043d3926a800b447401780050566003401486bf00c602ec385890b11b6008c0ca80d30026101c4fb4013976230049bf801280470034014800500c602ec1fb87890fb219a401180cf00760be48ff40238d7e0acc385890b11b61e5401184070a91008e5d88c0126fe0fbc0374013a28201ba002c00d00521afc03180bb07f20fd40ca81a101a61e3c3c48005132a1f649d28669191e3004203804918a63c842259296800b0fd43c483f901a6065400680290d7e018c05d80050e561f643348c8f2209001600b803f06560fd43c4878f07f2034c0d080891cfe00340148063017602cc02d8933069216542ab8005016a004c01186f318cd016e00b806306c24b4402d8a23031100a60398029010501fe00780ba80df2ee479080608073050456140238f321f0408b88f9120a246448880232432056201ac0d3019e0392016c02d00dd00ae18c800c80174684005804d0056040c09a8e27128202f4064805d000e44742c780e90276257455d8ad3075e036401681d5006a021c334868507ae114c494807f031205840d5812b0bbe00e411c88cc810f002c02681030056032405e80e9027625741d7803515a600b488e8abb06ce255c09e813900ba1f0c00b816d1282064404380f3159e104c00f824325361fb446288bf11623f24289851b0bc241d427084610136066415a82b7018d03a6005804d017502f6005845506a600ac0818ad11482250409a80c900ba447406c80e907ae1a142ad8749010e0a0405e8de481b303b406c868701f1021e003865d0d6a14543ec85711251002e081802b0016468404b80871525) (ReplayFast.packedGroup 5 0x3c2002c09500a1000600580130b9e000434b8029000a0f6400b800926c6005400e80c3012e2bfc1db857f0162189c40280b91d55007601480050f8a002c000801d00c6389c1ec8009025a24643f4856700cd007e0b787d8803b00dc039800500c6005c5d48367005201ac4a08b61057200ca009c017003a018c014801f0025007600980ef009a00040068097003a00a40178a41160a1bcc49b80b4805f01cc0058567000a000420080631c4e00ba00ec02912822bfa009c0630002389c00287c507b2005c096801d00262e145c88b25123224ac47c8fc9007a03d4039403d80c6000471380050f8a247c46d8267057202d415d866907de025201bc01700d900ce014800507b2018c0968001000e072c1b780650141004e0148005006e004c5178b51012e2bfc1db803308a100de0028001000e00a400b8a8f16c2025c10c81cb076e1f64019c05300e5004e014800b0ace004c002401d800a018c0058029002e2e5462b8c8d0ace004e118891100cd000600287c5002e018c00d8001172a32343cc8401260624c449588571e9e3f240098ad3003a2d5400686f3018a01dc05a401d8002006c03180590052000400d801315a600140318b9508021e643e2892b1f922944414911f1042104c03885e08027006c00080290026025c4a08b06802701ec01440018052000412a8013029e013c3318bb7052646ac22a40138002002c00b8663029e07440ca8697002500060008591001619ac026879900c600143ff8017069e2b840198ace80030004004c00b0d2e005c2bf80291282059a000c04d0f32018c00287ff005210fc00586970f8a005c00089311e9e00245a88a9f16c2035c4c6801d066e025c04c823112221e643e28021262a011c0fe81bf0cda34a47cb8752801300143e280630ffe01343cc801700161a5c00089311e9e08c44758009159e00dc19b8135038603fc30480b10d5100de3cc80050f8a24ac7e4823111d6002c34b801705c6397c0ca81bf007a19a405886a48013018c00287ff009a1e643e2801700161a5c00089311e9e0274570801d01520cda000c057019a013403180050ffe002c34b83d9002e08c4475800118ce2b3c01b813501fe182405880790d4202d400186690e7e0022000c7c50f324c0c4588057019a02fc34b83d900022b8401b8135009e11dc058851a806f1f143cc87c710621a5c0e48195007a19a405880211efd000602b80cd0d2e007488c800109be051414280e2806700840318f05026500be3e2892b1f9224c44618919116200bc0a08243262a011c1439357136e146c92e8c7703c203dc334813d09be138c33a858b11c2036c3fd8195053a))) (q (ReplayFast.packedGroup 4 0x3740b6800d17521f143cb8b931179001e5fa80010006199400680dd000e01045d48b6100860d9c03986bf0572072c0504005800200445d4865d18fe00340078ae1009601043918b9300e60c642834003802600640268e3317722b1c1c185b5000a2d043cc800317620d9400480ab07c100263e1800900ba0184610860b01521162002c00b000a1c943e1801500010016026801300062ec41b28383003216d45dc8e330f32002c3e3891f10de231c1c6822b000202040024013809a002c3838003078e048a005c0630176018c117801f0032018c713800100e61f04005858d0b1e01740188013006a08340e780ad01e1004e00c801c8017006400e806300e61f0400c8aad08be008c00580128047018c106806300e61f0400c8aad0059007e039807d00c6389c3e08019155a247c46385b517720016002802b0b7500160318b75177200642c6858f000a018200cc0030032005c013827a8033007c00c802316cd007e0318b7516c610540248e271fb2065400f83e50001007e59283d9002e02da00ec13b00690056018803a8027018c0a5400980ea0002002c79900c607ec00580070002005c01880950196001407888e3032a4374300860900261fac004401380722fd455d802517b6024429d4009800200c4004400b81f60002004c095003e) (q (ReplayFast.packedGroup 2 0x96c02f805b06ce32945b08c8d1726008400382b911ea214c43388e9014245dc8e983370e4219a40738ae103861a9a003c8e510c2383c0394005827e000e006825b002e000c0028011223a023a002c003223a001c5708bf5000a32940008c7f000603745d480090126065c1898fdd0bc1002663f8bf5000e) (ReplayFast.packedGroup 1 0x13700c6005c0068087223a005c00080030cc201044308073000a01bc05187b10036003435f921d0542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39444 : (runProg 6 (evenMask 217) (s39444,get4 s39444 0) p39444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h28 h46 h52 h54 h60 h64 h76 h80 h94 h100 h114 h119 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3384,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z779 u12 12),(R Z4469 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u62 Z1507 62),(R Z5606 u60 60),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2238,Z6976,Z2238,Z2238⟩⟩,⟨⟨(R Z190 u100 100),Z3595,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z975 28),(R Z4704 u60 60),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1732,(R Z5794 u60 60),Z1732,Z1732⟩,⟨(R u127 Z2433 127),Z7504,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 Z341 7),Z3795,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5150,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1920,Z6133,Z1920,Z1920⟩,(R u52 Z2682 52)⟩,⟨⟨(R u76 Z574 76),Z4223,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1282,(R (R Z5361 u60 60) u100 100),Z1282,Z1282⟩,⟨(R Z2078 u100 100),Z6638,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2952 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R Z4508 u60 60) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1581,(R Z5636 u60 60),Z1581,Z1581⟩,⟨(R u76 Z2281 76),(R Z7079 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩,⟨⟨Z269,Z3647,Z269,Z269⟩,⟨Z999,Z4939,Z999,Z999⟩,⟨Z1789,(R Z5845 u60 60),Z1789,Z1789⟩,⟨(R (R Z2475 u46 46) u64 64),Z7661,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3841,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z5203,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1953,Z6250,Z1953,Z1953⟩,(R u126 Z2800 126)⟩,⟨⟨Z628,Z4274,Z628,Z628⟩,⟨(R u28 Z1348 28),(R (R Z5406 u60 60) u114 114),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u121 Z2119 121),Z6800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,(R Z4584 u60 60),Z895,Z895⟩,⟨(R u28 Z1611 28),(R (R Z5678 u60 60) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2332,Z7267,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z302 7),Z3708,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1050,Z4984,Z1050,Z1050⟩,⟨(R u52 Z1824 52),Z5982,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2518 57),Z7799,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z3966 u60 60),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1213,(R Z5245 u60 60),Z1213,Z1213⟩,⟨(R u7 Z1984 7),Z6354,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2863 119)⟩,⟨⟨Z657,Z4330,Z657,Z657⟩,⟨(R Z1391 u92 92),Z5469,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2177,Z6885,Z2177,Z2177⟩,(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3548,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,(R Z4651 u114 114),Z945,Z945⟩,⟨(R u1 Z1678 1),(R (R Z5741 u60 60) u114 114),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2391 126),Z7338,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z325 71),Z3752,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1081,(R Z5054 u60 60),Z1081,Z1081⟩,⟨Z1873,Z6046,Z1873,Z1873⟩,(R Z2639 u55 55)⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,⟨Z1233,(R Z5310 u60 60),Z1233,Z1233⟩,⟨Z2035,Z6478,Z2035,Z2035⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z714 7),Z4403,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R Z5540 u60 60),Z1464,Z1464⟩,⟨Z2213,Z6923,Z2213,Z2213⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z811,(R Z4483 u100 100),Z811,Z811⟩,⟨(R u62 Z1515 62),(R Z5611 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2242,Z7003,Z2242,Z2242⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3610,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z4716 u60 60),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5809 u60 60),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2438,Z7516,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z361 71),Z3806,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R Z5170 u60 60),Z1129,Z1129⟩,⟨Z1924,Z6154,Z1924,Z1924⟩,(R (R Z2740 u54 54) u55 55)⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4239,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u28 Z1302 28),Z5375,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2082 u100 100),Z6690,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2957 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4543,Z859,Z859⟩,⟨Z1585,(R Z5648 u60 60),Z1585,Z1585⟩,⟨Z2295,Z7090,Z2295,Z2295⟩⟩,⟨⟨Z287,Z3663,Z287,Z287⟩,⟨(R (R Z1018 u92 92) u116 116),Z4947,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1805,(R (R Z5858 u60 60) u114 114),Z1805,Z1805⟩,⟨(R (R Z2480 u46 46) u64 64),Z7675,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5212,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1962,Z6271,Z1962,Z1962⟩,(R u126 Z2813 126)⟩,⟨⟨Z635,(R Z4291 u114 114),Z635,Z635⟩,⟨Z1359,(R Z5415 u60 60),Z1359,Z1359⟩,⟨(R u121 Z2126 121),Z6823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3505,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z912 u114 114),Z4603,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u28 Z1623 28),(R (R Z5694 u100 100) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2342 u125 125),(R Z7296 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z3715,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1056,(R Z4992 u100 100),Z1056,Z1056⟩,⟨(R u52 Z1828 52),Z6002,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2550 121),Z7823,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z476,Z4070,Z476,Z476⟩,⟨Z1220,(R (R Z5252 u100 100) u114 114),Z1220,Z1220⟩,⟨(R u7 Z1995 7),Z6378,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R Z677 u46 46),Z4344,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1396 28),(R Z5486 u60 60),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2186,Z6889,Z2186,Z2186⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3566,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,(R Z4667 u60 60),Z952,Z952⟩,⟨(R u65 Z1695 65),(R Z5759 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z7399 u80 80),Z2401,Z2401⟩⟩,⟨⟨(R u71 Z329 71),Z3758,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1093,Z5078,Z1093,Z1093⟩,⟨Z1894,Z6070,Z1894,Z1894⟩,(R u119 Z2656 119)⟩,⟨⟨(R Z517 u12 12),(R Z4182 u60 60),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1244 57),(R Z5340 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2047,Z6510,Z2047,Z2047⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z722 7),(R Z4414 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1472,(R Z5564 u60 60),Z1472,Z1472⟩,⟨Z2222,Z6927,Z2222,Z2222⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4494 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u62 Z1520 62),(R Z5619 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2253,Z7059,Z2253,Z2253⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3615,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z984 28),Z4905,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1763 u114 114),(R Z5821 u60 60),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u127 Z2444 127),Z7598,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z367 71),Z3827,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5188 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6198,Z1937,Z1937⟩,(R u119 Z2748 119)⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4247 u60 60),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5380 u60 60),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u57 Z2095 57),Z6755,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3458,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,Z4555,Z877,Z877⟩,⟨Z1591,(R (R Z5657 u100 100) u114 114),Z1591,Z1591⟩,⟨(R Z2318 u46 46),Z7158,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z291,Z3675,Z291,Z291⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z4960 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z1815 u100 100),(R Z5869 u60 60),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2501 u128 128),Z7707,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z3876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1200,Z5222,Z1200,Z1200⟩,⟨Z1971,(R Z6306 u80 80),Z1971,Z1971⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨Z646,(R Z4306 u60 60),Z646,Z646⟩,⟨Z1381,(R Z5441 u60 60),Z1381,Z1381⟩,⟨Z2140,Z6834,Z2140,Z2140⟩,(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z916 u114 114),(R Z4616 u60 60),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5705 u60 60) u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2347 u125 125),Z7308,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z3722,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,(R Z5019 u60 60),Z1072,Z1072⟩,⟨(R u52 Z1832 52),Z6018,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u52 Z2576 52)⟩,⟨⟨(R u76 Z480 76),Z4103,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1224,(R Z5266 u60 60),Z1224,Z1224⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6414,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u52 Z2897 52)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4371,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R Z5497 u60 60) u114 114),(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,⟨Z2191,Z6894,Z2191,Z2191⟩,(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨⟨Z141,Z3575,Z141,Z141⟩,⟨Z967,(R Z4683 u114 114),Z967,Z967⟩,⟨(R u65 Z1703 65),Z5769,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),(R Z7440 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z3762,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1102 u54 54),(R Z5113 u60 60),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1900,Z6082,Z1900,Z1900⟩,(R Z2663 u116 116)⟩,⟨⟨(R u76 Z522 76),Z4196,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1268 121),Z5348,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z6602,Z2058,Z2058⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z745 71),Z4439,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1487,(R Z5579 u60 60),Z1487,Z1487⟩,⟨Z2226,(R Z6938 u80 80),Z2226,Z2226⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z843 65),(R Z4503 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1576 u63 63),Z5628,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2274,(R Z7071 u80 80),Z2274,Z2274⟩⟩,⟨⟨Z262,Z3635,Z262,Z262⟩,⟨(R u52 (R u28 Z988 28) 52),Z4924,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨Z1771,(R Z5833 u60 60),Z1771,Z1771⟩,⟨Z2459,Z7608,Z2459,Z2459⟩⟩,⟨⟨(R u1 Z389 1),Z3833,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5197,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6234 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u119 Z2758 119)⟩,⟨⟨Z615,Z4262,Z615,Z615⟩,⟨Z1341,(R Z5395 u60 60),Z1341,Z1341⟩,⟨(R u57 Z2102 57),(R Z6785 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3472,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z885,Z4571,Z885,Z885⟩,⟨(R u127 Z1597 127),(R Z5668 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2323,Z7233,Z2323,Z2323⟩⟩,⟨⟨Z295,Z3691,Z295,Z295⟩,⟨Z1032,(R Z4967 u100 100),Z1032,Z1032⟩,⟨Z1820,Z5965,Z1820,Z1820⟩,⟨(R (R Z2506 u80 80) u128 128),Z7719,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z450,Z3881,Z450,Z450⟩,⟨Z1208,Z5237,Z1208,Z1208⟩,⟨Z1975,(R Z6330 u80 80),Z1975,Z1975⟩,(R u119 Z2858 119)⟩,⟨⟨Z651,Z4319,Z651,Z651⟩,⟨Z1387,Z5460,Z1387,Z1387⟩,⟨(R Z2159 u46 46),Z6864,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3059 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3533,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z4635,Z940,Z940⟩,⟨(R u1 Z1663 1),(R Z5730 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z7332,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z320 71),Z3738,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5043 u114 114),Z1076,Z1076⟩,⟨Z1836,Z6037,Z1836,Z1836⟩,(R u52 Z2621 52)⟩,⟨⟨Z484,(R Z4114 u60 60),Z484,Z484⟩,⟨Z1228,(R Z5296 u60 60),Z1228,Z1228⟩,⟨(R u71 Z2021 71),Z6462,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u119 Z2914 119)⟩,⟨⟨Z705,Z4391,Z705,Z705⟩,⟨Z1447,(R Z5509 u100 100),Z1447,Z1447⟩,⟨Z2206,Z6898,Z2206,Z2206⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3586,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z971,Z4695,Z971,Z971⟩,⟨Z1723,(R (R Z5777 u60 60) u114 114),Z1723,Z1723⟩,⟨Z2429,(R Z7464 u80 80),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z337 7),Z3780,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1112,(R Z5127 u100 100),Z1112,Z1112⟩,⟨Z1908,(R Z6110 u80 80),Z1908,Z1908⟩,(R u52 Z2672 52)⟩,⟨⟨(R u76 Z529 76),(R Z4208 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1276 121),(R Z5354 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2071,Z6614,Z2071,Z2071⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z751 71),Z4455,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5592 u100 100) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2233,Z6953,Z2233,Z2233⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3385,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u12 12),(R Z4471 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u62 Z1509 62),Z5608,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2239,Z6977,Z2239,Z2239⟩⟩,⟨⟨Z194,Z3596,Z194,Z194⟩,⟨Z976,Z4711,Z976,Z976⟩,⟨Z1735,(R Z5800 u60 60),Z1735,Z1735⟩,⟨Z2434,Z7506,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z342 7),Z3801,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),Z5153,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1921,Z6138,Z1921,Z1921⟩,(R u52 Z2685 52)⟩,⟨⟨(R u76 Z576 76),Z4227,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1288,(R Z5367 u114 114),Z1288,Z1288⟩,⟨(R Z2079 u100 100),Z6639,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2953 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4531 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1582,(R Z5639 u114 114),Z1582,Z1582⟩,⟨(R u76 Z2284 76),Z7087,(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩,⟨⟨Z270,Z3649,Z270,Z270⟩,⟨Z1002,(R Z4940 u100 100),Z1002,Z1002⟩,⟨Z1790,(R Z5848 u60 60),Z1790,Z1790⟩,⟨(R (R Z2477 u46 46) u64 64),Z7662,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3854,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5205,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1954,Z6257,Z1954,Z1954⟩,(R u126 Z2806 126)⟩,⟨⟨Z629,Z4275,Z629,Z629⟩,⟨(R u28 Z1349 28),Z5408,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2121 121),Z6807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3032 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z901,Z4591,Z901,Z901⟩,⟨(R u28 Z1612 28),(R (R Z5685 u60 60) u100 100),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2334,Z7268,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z305 7),Z3710,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1051,(R Z4985 u114 114),Z1051,Z1051⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R u121 Z2544 121),Z7808,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u76 Z469 76),Z4055,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1215,(R Z5247 u100 100),Z1215,Z1215⟩,⟨(R u7 Z1986 7),Z6366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u119 Z2864 119)⟩,⟨⟨Z663,Z4332,Z663,Z663⟩,⟨(R Z1392 u92 92),(R Z5471 u60 60),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2180,(R Z6886 u80 80),Z2180,Z2180⟩,(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3550,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,Z4655,Z947,Z947⟩,⟨(R u65 Z1689 65),(R Z5745 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),Z7339,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z326 71),Z3754,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,Z5066,Z1082,Z1082⟩,⟨Z1874,Z6050,Z1874,Z1874⟩,(R u119 Z2651 119)⟩,⟨⟨Z509,Z4159,Z509,Z509⟩,⟨Z1235,(R Z5325 u60 60),Z1235,Z1235⟩,⟨Z2041,Z6498,Z2041,Z2041⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z716 7),Z4407,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1469,(R Z5549 u60 60),Z1469,Z1469⟩,⟨Z2217,Z6924,Z2217,Z2217⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3408,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4484 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u62 Z1516 62),Z5613,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2243,Z7011,Z2243,Z2243⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3611,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z980 52),(R Z4722 u60 60),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z1760 u100 100),(R Z5812 u60 60),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u127 Z2439 127),Z7533,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3808,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5176 u60 60),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,(R Z6174 u80 80),Z1925,Z1925⟩,(R (R Z2741 u54 54) u55 55)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4243,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1305,(R Z5376 u114 114),Z1305,Z1305⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,(R u121 Z2961 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3454,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z4546 u60 60),Z864,Z864⟩,⟨(R u127 Z1586 127),(R Z5650 u60 60),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2310,Z7092,Z2310,Z2310⟩⟩,⟨⟨Z288,Z3670,Z288,Z288⟩,⟨(R Z1019 u116 116),Z4948,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1808,(R (R Z5860 u60 60) u114 114),Z1808,Z1808⟩,⟨Z2482,Z7678,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z427 65),Z3873,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R Z5216 u114 114),Z1182,Z1182⟩,⟨Z1963,Z6275,Z1963,Z1963⟩,(R u126 Z2818 126)⟩,⟨⟨Z638,Z4295,Z638,Z638⟩,⟨Z1367,(R Z5429 u60 60),Z1367,Z1367⟩,⟨(R u121 Z2128 121),Z6831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3046 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z913 u114 114),Z4607,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1630 u64 64),(R (R (R Z5696 u60 60) u100 100) u114 114),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2344 u125 125),(R Z7298 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z3716,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1058,(R (R Z4996 u100 100) u114 114),Z1058,Z1058⟩,⟨Z1829,Z6006,Z1829,Z1829⟩,(R u121 Z2551 121)⟩,⟨⟨(R u76 Z477 76),(R Z4076 u100 100),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1221,(R (R Z5256 u60 60) u100 100),Z1221,Z1221⟩,⟨(R u71 Z2007 71),Z6382,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R Z678 u46 46),(R Z4362 u60 60),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1399 28),(R Z5492 u60 60),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2187,Z6890,Z2187,Z2187⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3568,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z4668 u60 60),Z958,Z958⟩,⟨(R u65 Z1698 65),Z5764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,(R Z7405 u80 80),Z2402,Z2402⟩⟩,⟨⟨(R u71 Z330 71),Z3759,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1098 u54 54),Z5084,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1897,Z6074,Z1897,Z1897⟩,(R u119 Z2657 119)⟩,⟨⟨(R Z518 u12 12),(R Z4183 u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u57 Z1245 57),Z5342,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2052,Z6518,Z2052,Z2052⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z723 7),(R Z4415 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1473,(R Z5570 u60 60),Z1473,Z1473⟩,⟨Z2223,(R Z6934 u80 80),Z2223,Z2223⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z4495 u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1553,Z5621,Z1553,Z1553⟩,⟨Z2269,Z7061,Z2269,Z2269⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3619,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z4919 u60 60),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5824 u114 114),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u127 Z2446 127),Z7599,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z370 71),Z3829,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5190 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6202,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u119 Z2749 119)⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4248 u60 60),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5382,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u57 Z2097 57),(R Z6764 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3469,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z879,Z4559,Z879,Z879⟩,⟨(R u127 Z1592 127),(R Z5660 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2319 u46 46),Z7164,(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z292,Z3677,Z292,Z292⟩,⟨Z1023,Z4962,Z1023,Z1023⟩,⟨(R Z1816 u100 100),Z5954,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z7708,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z436,Z3877,Z436,Z436⟩,⟨Z1203,(R Z5223 u100 100),Z1203,Z1203⟩,⟨Z1972,(R Z6314 u80 80),Z1972,Z1972⟩,(R u119 Z2854 119)⟩,⟨⟨Z647,(R Z4307 u60 60),Z647,Z647⟩,⟨Z1384,(R (R Z5448 u100 100) u114 114),Z1384,Z1384⟩,⟨Z2145,Z6856,Z2145,Z2145⟩,(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4623,Z917,Z917⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5715 u60 60),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2377 126),Z7314,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3733,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1073,(R Z5027 u60 60),Z1073,Z1073⟩,⟨Z1833,Z6029,Z1833,Z1833⟩,(R Z2585 u54 54)⟩,⟨⟨(R u76 Z481 76),Z4107,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1225,(R Z5275 u60 60),Z1225,Z1225⟩,⟨(R u71 Z2016 71),Z6418,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4375 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),(R Z5501 u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2194,Z6895,Z2194,Z2194⟩,(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3582,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z968,(R (R Z4686 u60 60) u114 114),Z968,Z968⟩,⟨(R u65 Z1704 65),Z5771,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2426 u63 63),(R Z7457 u80 80),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z334,Z3763,Z334,Z334⟩,⟨Z1103,(R Z5115 u100 100),Z1103,Z1103⟩,⟨Z1902,Z6086,Z1902,Z1902⟩,(R u52 Z2667 52)⟩,⟨⟨(R u76 Z523 76),Z4199,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1270 121),Z5349,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2059,Z6606,Z2059,Z2059⟩,(R u57 Z2944 57)⟩,⟨⟨(R u71 Z746 71),Z4443,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1490,(R Z5582 u60 60),Z1490,Z1490⟩,⟨Z2228,(R Z6939 u80 80),Z2228,Z2228⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z845 65),(R (R Z4505 u60 60) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1578 u63 63),(R Z5630 u60 60),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u76 Z2275 76),(R Z7073 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨Z263,Z3642,Z263,Z263⟩,⟨(R u52 Z989 52),(R Z4925 u100 100),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1773,(R Z5835 u60 60),Z1773,Z1773⟩,⟨Z2461,Z7614,Z2461,Z2461⟩⟩,⟨⟨(R u1 Z392 1),Z3835,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5198,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6238,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u119 Z2761 119)⟩,⟨⟨Z620,(R Z4266 u100 100),Z620,Z620⟩,⟨(R u28 Z1342 28),(R Z5401 u60 60),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R u121 Z2112 121),(R Z6786 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3473,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,Z4575,Z887,Z887⟩,⟨(R u127 Z1598 127),(R (R Z5670 u60 60) u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2325,Z7244,Z2325,Z2325⟩⟩,⟨⟨Z296,Z3694,Z296,Z296⟩,⟨Z1044,(R Z4977 u60 60),Z1044,Z1044⟩,⟨(R u52 Z1821 52),Z5966,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2507,Z7723,Z2507,Z2507⟩⟩,⟨⟨Z459,Z3914,Z459,Z459⟩,⟨Z1209,(R Z5241 u114 114),Z1209,Z1209⟩,⟨Z1976,(R Z6334 u80 80),Z1976,Z1976⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨Z652,(R Z4322 u100 100),Z652,Z652⟩,⟨(R Z1388 u92 92),(R Z5462 u60 60),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2161 u46 46),Z6865,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z3060 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3534,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R Z4642 u60 60),Z941,Z941⟩,⟨(R u1 Z1666 1),(R Z5732 u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),Z7335,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z321 71),Z3739,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z5045 u60 60) u114 114),Z1077,Z1077⟩,⟨(R u52 Z1837 52),Z6038,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 Z2623 52)⟩,⟨⟨Z485,(R Z4115 u60 60),Z485,Z485⟩,⟨Z1229,(R (R Z5301 u60 60) u114 114),Z1229,Z1229⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6466,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z2920⟩,⟨⟨(R u7 Z707 7),Z4395,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1455,(R Z5519 u60 60),Z1455,Z1455⟩,⟨Z2207,Z6901,Z2207,Z2207⟩,Z3317⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3589,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z972 28),Z4699,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1724,(R Z5781 u60 60),Z1724,Z1724⟩,⟨(R u127 Z2430 127),(R Z7465 u80 80),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 Z338 7),Z3782,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1114,(R (R Z5132 u100 100) u114 114),Z1114,Z1114⟩,⟨Z1911,Z6114,Z1911,Z1911⟩,(R u52 Z2676 52)⟩,⟨⟨Z531,Z4211,Z531,Z531⟩,⟨(R u121 Z1277 121),(R Z5355 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,Z6615,Z2072,Z2072⟩,(R u57 Z2948 57)⟩,⟨⟨Z761,(R Z4462 u60 60),Z761,Z761⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5596 u60 60) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2235,Z6965,Z2235,Z2235⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R Z4472 u100 100),Z782,Z782⟩,⟨(R u62 Z1510 62),Z5609,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2240,Z6979,Z2240,Z2240⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3606,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u52 Z977 52),(R Z4714 u60 60),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1743,(R Z5803 u114 114),Z1743,Z1743⟩,⟨(R u127 Z2435 127),Z7507,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z343 7),Z3803,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R Z5155 u60 60),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1922,Z6142,Z1922,Z1922⟩,(R (R u52 Z2692 52) u60 60)⟩,⟨⟨(R u76 Z581 76),(R Z4231 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1291 28),(R Z5371 u60 60),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2080,Z6642,Z2080,Z2080⟩,(R u121 Z2955 121)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3449,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4535,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1583 127),(R (R Z5641 u60 60) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u76 Z2287 76),Z7088,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z284,Z3651,Z284,Z284⟩,⟨Z1008,Z4942,Z1008,Z1008⟩,⟨Z1791,(R Z5850 u60 60),Z1791,Z1791⟩,⟨(R (R Z2478 u46 46) u64 64),Z7663,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R Z5206 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1956,Z6262,Z1956,Z1956⟩,(R u126 Z2807 126)⟩,⟨⟨Z631,Z4279,Z631,Z631⟩,⟨Z1352,(R Z5410 u60 60),Z1352,Z1352⟩,⟨(R u121 Z2123 121),Z6809,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3033 57)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z902,Z4595,Z902,Z902⟩,⟨Z1614,(R (R Z5687 u100 100) u114 114),Z1614,Z1614⟩,⟨Z2336,Z7275,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z306 7),Z3712,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,Z4987,Z1053,Z1053⟩,⟨(R u52 Z1826 52),Z5994,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2547 121),Z7809,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4058,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1217,(R Z5248 u100 100),Z1217,Z1217⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨(R Z675 u46 46),Z4336,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1393,(R Z5479 u60 60),Z1393,Z1393⟩,⟨Z2183,Z6887,Z2183,Z2183⟩,(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3551,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z4659,Z948,Z948⟩,⟨(R u65 Z1692 65),(R Z5748 u60 60),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z7349,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z327 71),Z3756,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1084,(R Z5071 u60 60),Z1084,Z1084⟩,⟨Z1879,Z6054,Z1879,Z1879⟩,(R u119 Z2652 119)⟩,⟨⟨(R Z514 u12 12),Z4163,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1239 57),(R Z5328 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,Z6502,Z2042,Z2042⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z719 7),Z4408,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1470,(R Z5557 u60 60),Z1470,Z1470⟩,⟨Z2219,Z6925,Z2219,Z2219⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3412,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R Z4487 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u62 Z1518 62),(R Z5615 u60 60),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2244,Z7012,Z2244,Z2244⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3613,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z4723 u60 60),Z982,Z982⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5814 u60 60),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u127 Z2441 127),Z7541,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3809,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R Z5181 u60 60) u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1928,Z6178,Z1928,Z1928⟩,(R (R Z2743 u54 54) u55 55)⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4245 u60 60),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1313,Z5377,Z1313,Z1313⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3455,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z4547 u60 60),Z873,Z873⟩,⟨(R u127 Z1588 127),(R Z5655 u100 100),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2313,Z7101,Z2313,Z2313⟩⟩,⟨⟨Z289,Z3671,Z289,Z289⟩,⟨(R (R Z1020 u92 92) u116 116),Z4949,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z1813 u100 100),(R Z5864 u60 60),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2485,Z7701,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1193,Z5218,Z1193,Z1193⟩,⟨Z1966,Z6281,Z1966,Z1966⟩,(R Z2821 u114 114)⟩,⟨⟨Z641,Z4299,Z641,Z641⟩,⟨Z1378,(R Z5431 u100 100),Z1378,Z1378⟩,⟨Z2131,Z6832,Z2131,Z2131⟩,(R u121 Z3047 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z914 u114 114),(R Z4614 u60 60),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5700 u60 60) u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R Z2345 u125 125),(R Z7299 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z3718,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1060,(R (R Z5000 u60 60) u100 100),Z1060,Z1060⟩,⟨(R u52 Z1830 52),Z6010,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R Z2556 u114 114)⟩,⟨⟨(R u76 Z478 76),Z4095,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1222,(R Z5262 u114 114),Z1222,Z1222⟩,⟨(R u71 Z2010 71),Z6386,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u119 Z2874 119)⟩,⟨⟨Z683,(R Z4363 u60 60),Z683,Z683⟩,⟨(R u28 Z1405 28),(R Z5494 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2188,Z6892,Z2188,Z2188⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3569,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z964,(R Z4675 u114 114),Z964,Z964⟩,⟨(R u65 Z1700 65),(R Z5766 u60 60),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,(R Z7417 u80 80),Z2406,Z2406⟩⟩,⟨⟨(R u71 Z331 71),Z3760,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1100 u54 54),(R Z5086 u60 60),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1898,Z6078,Z1898,Z1898⟩,(R u119 Z2658 119)⟩,⟨⟨Z519,(R Z4184 u60 60),Z519,Z519⟩,⟨(R u57 Z1248 57),Z5344,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2053,Z6522,Z2053,Z2053⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z725 7),(R Z4416 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,(R Z5573 u114 114),Z1484,Z1484⟩,⟨Z2224,(R Z6935 u80 80),Z2224,Z2224⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3427,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z4499 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1554,(R Z5623 u60 60),Z1554,Z1554⟩,⟨Z2271,(R Z7068 u80 80),Z2271,Z2271⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨(R u52 Z986 52),Z4921,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1765,(R (R Z5826 u60 60) u114 114),Z1765,Z1765⟩,⟨Z2449,Z7601,Z2449,Z2449⟩⟩,⟨⟨(R Z386 u80 80),Z3830,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1146 7),Z5195,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1946 u46 46),Z6206,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2755⟩,⟨⟨Z599,Z4256,Z599,Z599⟩,⟨(R Z1339 u94 94),(R Z5388 u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u57 Z2099 57),Z6767,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z882,Z4563,Z882,Z882⟩,⟨(R u127 Z1594 127),(R (R Z5661 u60 60) u100 100),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2320 u46 46),Z7223,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z293,Z3679,Z293,Z293⟩,⟨Z1025,(R Z4964 u60 60),Z1025,Z1025⟩,⟨Z1817,Z5958,Z1817,Z1817⟩,⟨(R (R Z2504 u80 80) u128 128),Z7713,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z440,Z3878,Z440,Z440⟩,⟨Z1205,(R Z5233 u60 60),Z1205,Z1205⟩,⟨Z1973,(R Z6318 u80 80),Z1973,Z1973⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨Z649,(R Z4308 u60 60),Z649,Z649⟩,⟨Z1385,(R (R Z5452 u60 60) u100 100),Z1385,Z1385⟩,⟨Z2151,Z6858,Z2151,Z2151⟩,(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3530,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R Z4627 u114 114),Z926,Z926⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5717,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2380 126),Z7320,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3735,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1074,(R Z5040 u60 60),Z1074,Z1074⟩,⟨(R u52 Z1834 52),Z6030,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2613⟩,⟨⟨(R u76 Z482 76),Z4111,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1226,(R Z5283 u60 60),Z1226,Z1226⟩,⟨(R u71 Z2018 71),Z6430,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u119 Z2907 119)⟩,⟨⟨(R Z703 u94 94),(R Z4376 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),(R Z5504 u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨Z2196,Z6896,Z2196,Z2196⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3583,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z969,(R (R Z4687 u60 60) u114 114),Z969,Z969⟩,⟨Z1706,(R Z5772 u60 60),Z1706,Z1706⟩,⟨(R Z2427 u63 63),(R Z7461 u80 80),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z3775,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z5122,Z1105,Z1105⟩,⟨Z1903,Z6090,Z1903,Z1903⟩,(R u52 Z2669 52)⟩,⟨⟨(R u76 Z525 76),Z4203,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1271 121),(R Z5350 u60 60),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2064,Z6610,Z2064,Z2064⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z748 71),(R Z4447 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5584 u60 60),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2230,(R Z6940 u80 80),Z2230,Z2230⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z847 65),(R (R Z4506 u60 60) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1579 u63 63),(R Z5632 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u76 Z2278 76),(R Z7075 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨Z267,Z3644,Z267,Z267⟩,⟨(R u52 (R u28 Z990 28) 52),Z4932,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1787,(R Z5839 u114 114),Z1787,Z1787⟩,⟨Z2463,Z7615,Z2463,Z2463⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5200,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1951,Z6245,Z1951,Z1951⟩,Z2764⟩,⟨⟨Z621,(R Z4267 u100 100),Z621,Z621⟩,⟨(R u28 Z1346 28),(R Z5403 u114 114),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u121 Z2115 121),(R Z6788 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3475,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z891,(R Z4582 u60 60),Z891,Z891⟩,⟨Z1600,(R Z5673 u100 100),Z1600,Z1600⟩,⟨Z2326,Z7258,Z2326,Z2326⟩⟩,⟨⟨Z297,Z3696,Z297,Z297⟩,⟨Z1046,(R Z4979 u100 100),Z1046,Z1046⟩,⟨Z1822,(R Z5970 u80 80),Z1822,Z1822⟩,⟨(R u57 Z2509 57),Z7727,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z460,(R Z3927 u100 100),Z460,Z460⟩,⟨Z1210,Z5242,Z1210,Z1210⟩,⟨Z1977,(R Z6338 u80 80),Z1977,Z1977⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨Z653,(R Z4324 u100 100),Z653,Z653⟩,⟨(R Z1389 u92 92),Z5466,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2162 u46 46),Z6874,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3545,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z942,(R Z4643 u60 60),Z942,Z942⟩,⟨(R u1 Z1669 1),(R Z5736 u60 60),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2388 126),Z7336,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z322 71),Z3741,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,(R Z5049 u60 60),Z1078,Z1078⟩,⟨(R u52 Z1838 52),Z6039,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z2629⟩,⟨⟨Z486,(R Z4116 u60 60),Z486,Z486⟩,⟨Z1231,(R Z5305 u60 60),Z1231,Z1231⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6469,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u7 Z710 7),(R Z4399 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1458,(R Z5522 u100 100),Z1458,Z1458⟩,⟨Z2210,Z6919,Z2210,Z2210⟩,Z3318⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3593,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z973,(R Z4702 u60 60),Z973,Z973⟩,⟨Z1726,(R Z5784 u60 60),Z1726,Z1726⟩,⟨Z2431,(R Z7469 u80 80),Z2431,Z2431⟩⟩,⟨⟨(R u7 Z339 7),Z3783,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1118,(R (R Z5136 u60 60) u100 100),Z1118,Z1118⟩,⟨Z1914,Z6122,Z1914,Z1914⟩,(R u52 Z2678 52)⟩,⟨⟨Z535,Z4215,Z535,Z535⟩,⟨(R u121 Z1279 121),(R (R Z5357 u100 100) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2076,Z6618,Z2076,Z2076⟩,(R u121 Z2949 121)⟩,⟨⟨Z762,(R Z4463 u60 60),Z762,Z762⟩,⟨(R Z1499 u125 125),(R Z5602 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2236,Z6974,Z2236,Z2236⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3388,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z783 u12 12),(R Z4475 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u62 Z1513 62),Z5610,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2241,Z6986,Z2241,Z2241⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z978 28),(R Z4715 u60 60),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1756,(R (R Z5805 u60 60) u114 114),Z1756,Z1756⟩,⟨(R u127 Z2437 127),Z7509,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3805,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R Z5163 u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1923,Z6150,Z1923,Z1923⟩,Z2719⟩,⟨⟨(R u76 Z587 76),Z4235,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1299 28),Z5374,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2081 u100 100),Z6674,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2956 121)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3451,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4539,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1584,(R Z5645 u60 60),Z1584,Z1584⟩,⟨(R Z2289 u100 100),Z7089,(R Z2289 u100 100),(R Z2289 u100 100)⟩⟩,⟨⟨Z285,Z3661,Z285,Z285⟩,⟨(R Z1017 u92 92),(R Z4946 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1802,(R (R Z5855 u60 60) u114 114),Z1802,Z1802⟩,⟨(R Z2479 u64 64),Z7673,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z3866,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5210 u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1957,Z6269,Z1957,Z1957⟩,(R u126 Z2812 126)⟩,⟨⟨Z632,Z4283,Z632,Z632⟩,⟨Z1358,(R Z5413 u60 60),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z6812,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3503,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z904,(R Z4599 u114 114),Z904,Z904⟩,⟨(R u28 Z1618 28),(R (R Z5691 u60 60) u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2339,(R Z7295 u80 80),Z2339,Z2339⟩⟩,⟨⟨(R u7 Z308 7),Z3713,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,(R Z4989 u60 60),Z1054,Z1054⟩,⟨Z1827,Z5998,Z1827,Z1827⟩,⟨(R u121 Z2548 121),Z7812,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,⟨Z1219,(R Z5249 u100 100),Z1219,Z1219⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨(R Z676 u46 46),Z4340,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1395 28),Z5484,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2185,Z6888,Z2185,Z2185⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3563,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z950,(R Z4666 u60 60),Z950,Z950⟩,⟨(R u65 Z1694 65),(R Z5750 u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2396,Z7383,Z2396,Z2396⟩⟩,⟨⟨(R u71 Z328 71),Z3757,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5075,Z1088,Z1088⟩,⟨Z1893,Z6065,Z1893,Z1893⟩,Z2655⟩,⟨⟨(R Z515 u12 12),(R Z4167 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5338 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,Z6506,Z2044,Z2044⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z720 7),Z4412,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1471,Z5562,Z1471,Z1471⟩,⟨Z2220,Z6926,Z2220,Z2220⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R (R Z4491 u100 100) u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u62 Z1519 62),Z5617,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2247,Z7056,Z2247,Z2247⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3614,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z983 52),(R Z4724 u60 60),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5819,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u127 Z2443 127),Z7582,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z366 71),Z3823,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5185 u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1931,Z6182,Z1931,Z1931⟩,(R Z2744 u54 54)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4246 u60 60),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1322,Z5378,Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z6732,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,(R Z4548 u60 60),Z875,Z875⟩,⟨(R u127 Z1589 127),(R Z5656 u100 100),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2316 u46 46),Z7112,(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨Z290,Z3674,Z290,Z290⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4950 u60 60),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1814 u100 100),(R Z5866 u60 60),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2491,Z7705,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z430 65),Z3875,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1197,(R Z5220 u60 60),Z1197,Z1197⟩,⟨Z1969,(R Z6294 u80 80),Z1969,Z1969⟩,(R u119 Z2852 119)⟩,⟨⟨Z644,Z4303,Z644,Z644⟩,⟨Z1379,(R Z5437 u114 114),Z1379,Z1379⟩,⟨Z2136,Z6833,Z2136,Z2136⟩,(R u121 Z3048 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3519,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z915 u114 114),(R Z4615 u60 60),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5703 u60 60) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2346 u125 125),(R Z7300 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z3719,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1070,(R Z5010 u60 60),Z1070,Z1070⟩,⟨Z1831,Z6014,Z1831,Z1831⟩,(R u52 Z2563 52)⟩,⟨⟨(R u76 Z479 76),(R Z4099 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1223,Z5263,Z1223,Z1223⟩,⟨(R u71 Z2012 71),Z6390,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2878⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4364 u60 60),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5495 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3570,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z966,(R Z4679 u114 114),Z966,Z966⟩,⟨(R u65 Z1701 65),(R Z5768 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z7428 u80 80),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z332 71),Z3761,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1101 u54 54),(R Z5100 u60 60),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1899,Z6079,Z1899,Z1899⟩,Z2659⟩,⟨⟨(R u76 Z520 76),Z4190,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z1265 121),(R Z5346 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,Z6570,Z2055,Z2055⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z742 71),Z4430,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1485,(R (R Z5575 u60 60) u114 114),Z1485,Z1485⟩,⟨Z2225,(R Z6937 u80 80),Z2225,Z2225⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),(R Z4500 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1574,(R Z5626 u114 114),Z1574,Z1574⟩,⟨(R u76 Z2272 76),(R Z7070 u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩⟩,⟨⟨Z261,Z3633,Z261,Z261⟩,⟨(R u28 Z987 28),Z4923,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1770,(R Z5830 u60 60),Z1770,Z1770⟩,⟨Z2454,Z7607,Z2454,Z2454⟩⟩,⟨⟨Z387,Z3831,Z387,Z387⟩,⟨(R u71 Z1158 71),(R Z5196 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6218,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u119 Z2757 119)⟩,⟨⟨Z609,Z4260,Z609,Z609⟩,⟨(R (R Z1340 u92 92) u94 94),Z5393,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u57 Z2100 57),Z6773,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3471,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z884,(R Z4567 u114 114),Z884,Z884⟩,⟨(R u127 Z1595 127),(R (R Z5666 u100 100) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2321,Z7232,Z2321,Z2321⟩⟩,⟨⟨Z294,Z3689,Z294,Z294⟩,⟨Z1028,Z4966,Z1028,Z1028⟩,⟨Z1819,Z5962,Z1819,Z1819⟩,⟨(R (R Z2505 u80 80) u128 128),Z7714,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z447,Z3879,Z447,Z447⟩,⟨Z1207,(R Z5235 u100 100),Z1207,Z1207⟩,⟨Z1974,(R Z6322 u80 80),Z1974,Z1974⟩,(R u119 Z2857 119)⟩,⟨⟨Z650,Z4316,Z650,Z650⟩,⟨Z1386,(R Z5458 u114 114),Z1386,Z1386⟩,⟨(R Z2157 u46 46),Z6859,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3058 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,Z4631,Z938,Z938⟩,⟨Z1659,(R Z5723 u60 60),Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z7326,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z319 71),Z3737,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1075,(R Z5042 u114 114),Z1075,Z1075⟩,⟨(R u52 Z1835 52),Z6031,(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u52 Z2616 52)⟩,⟨⟨Z483,(R Z4113 u60 60),Z483,Z483⟩,⟨Z1227,(R Z5290 u60 60),Z1227,Z1227⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6434,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z2908 119)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4383,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),(R Z5506 u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨Z2200,Z6897,Z2200,Z2200⟩,(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨⟨Z164,Z3585,Z164,Z164⟩,⟨Z970,(R (R Z4688 u60 60) u114 114),Z970,Z970⟩,⟨Z1712,(R Z5774 u114 114),Z1712,Z1712⟩,⟨Z2428,(R Z7463 u80 80),Z2428,Z2428⟩⟩,⟨⟨(R u7 Z336 7),Z3778,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1108,(R Z5125 u60 60),Z1108,Z1108⟩,⟨Z1905,Z6102,Z1905,Z1905⟩,(R u52 Z2670 52)⟩,⟨⟨(R u76 Z526 76),(R Z4207 u100 100),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1274 121),(R Z5353 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2070,Z6611,Z2070,Z2070⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z749 71),Z4451,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5589 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2232,Z6947,Z2232,Z2232⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z4507 u60 60) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1580,Z5634,Z1580,Z1580⟩,⟨Z2280,(R Z7077 u80 80),Z2280,Z2280⟩⟩,⟨⟨Z268,Z3645,Z268,Z268⟩,⟨Z997,(R Z4935 u60 60),Z997,Z997⟩,⟨Z1788,(R (R Z5841 u60 60) u114 114),Z1788,Z1788⟩,⟨Z2472,Z7660,Z2472,Z2472⟩⟩,⟨⟨Z410,Z3840,Z410,Z410⟩,⟨(R u71 Z1167 71),(R Z5202 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1952,Z6247,Z1952,Z1952⟩,(R Z2770 u125 125)⟩,⟨⟨Z625,Z4271,Z625,Z625⟩,⟨(R u28 Z1347 28),(R Z5404 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2117 121),Z6793,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z892,(R Z4583 u60 60),Z892,Z892⟩,⟨Z1606,(R (R Z5674 u100 100) u114 114),Z1606,Z1606⟩,⟨Z2330,Z7261,Z2330,Z2330⟩⟩,⟨⟨Z298,Z3707,Z298,Z298⟩,⟨Z1049,Z4981,Z1049,Z1049⟩,⟨Z1823,Z5974,Z1823,Z1823⟩,⟨(R u57 Z2512 57),Z7798,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z461 u12 12),Z3955,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1212,Z5243,Z1212,Z1212⟩,⟨(R u7 Z1981 7),Z6350,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨Z654,Z4328,Z654,Z654⟩,⟨(R Z1390 u92 92),(R Z5467 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2171,Z6884,Z2171,Z2171⟩,(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,⟨Z943,(R Z4644 u60 60),Z943,Z943⟩,⟨(R u1 Z1672 1),(R Z5738 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z7337,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z324 71),Z3750,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5052 u60 60),Z1079,Z1079⟩,⟨Z1871,(R Z6042 u80 80),Z1871,Z1871⟩,Z2633⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,⟨Z1232,(R Z5308 u60 60),Z1232,Z1232⟩,⟨Z2030,Z6471,Z2030,Z2030⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z713 7),(R Z4400 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R Z5530 u60 60) u100 100),Z1461,Z1461⟩,⟨Z2212,Z6920,Z2212,Z2212⟩,Z3319⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3594,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u52 Z974 52),(R Z4703 u60 60),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1729,(R Z5786 u60 60),Z1729,Z1729⟩,⟨Z2432,Z7495,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z340 7),Z3786,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z5146 u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,(R u52 Z2679 52)⟩,⟨⟨Z545,Z4219,Z545,Z545⟩,⟨(R u121 Z1280 121),(R Z5359 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2077 u100 100),Z6634,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2951 121)⟩,⟨⟨Z774,(R Z4464 u60 60),Z774,Z774⟩,⟨(R u62 Z1504 62),Z5604,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2237,Z6975,Z2237,Z2237⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39444 ok39444)
