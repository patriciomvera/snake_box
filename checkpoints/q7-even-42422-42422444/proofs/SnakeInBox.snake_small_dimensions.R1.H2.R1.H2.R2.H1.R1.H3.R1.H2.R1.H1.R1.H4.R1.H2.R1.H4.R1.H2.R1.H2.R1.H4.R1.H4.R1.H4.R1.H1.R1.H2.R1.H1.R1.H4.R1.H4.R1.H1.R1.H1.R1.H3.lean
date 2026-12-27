import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s35598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 8560289157077627813956) (lf 90117)) (node (lf 15235080355) (lf 6641602578033813061672) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 125351037239368) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 7674638249566820237332) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 385035) (lf 837769590141796363) (lf 385035) (lf 385035)) (node (lf 89464347790445215167578120) (lf 6715425585324827770924) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 16040714443) (lf 6051162634893771505672) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 8191102050933888303130) (lf 811059) (lf 811059))) (node (node (lf 117108525670547) (lf 1035953265466703883) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1035922479812231212) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568621101254) (lf 8560172030501967134728) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3326231) (lf 8191246169420499304480) (lf 3326231) (lf 3326231))) (node (node (lf 981886983952621714) (lf 1053925882802536472) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 434217) (lf 8486340043499488362550) (lf 434217) (lf 434217)) (node (lf 7181492323) (lf 7010528436916257636364) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 7969849217236121141290) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 1053925882802143243) (lf 8781623070961850581072) (lf 1409359877)) (node (lf 125905692598437) (lf 7896017203845363302440) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852041) (lf 1035940071998275660) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411962027) (lf 855771894291628054) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695919) (lf 1026922976333217803) (lf 1695919) (lf 1695919)) (node (lf 1044931881915941000) (lf 8043600165833586163756) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14027440272) (lf 1044909887320145928) (lf 14027440272) (lf 14027440272)) (node (lf 2023639) (lf 8191210137324945391642) (lf 2023639) (lf 2023639))) (node (node (lf 84023517546408279848181766) (lf 6641584554839210524696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 837768494254080052) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384921) (lf 5682263784414951669772) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 7010528450110397169700) (lf 3195173) (lf 3195173))) (node (node (lf 87971467575444) (lf 1026904284635856920) (lf 87971467575444) (lf 87971467575444)) (node (lf 102816283967642) (lf 8043735279319965663286) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134550210374361710628) (lf 7674701295563557027852) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342681) (lf 8191210149419573297200) (lf 3342681) (lf 3342681)))) (node (node (node (lf 40134926016521) (lf 810740295393411083) (lf 40134926016521) (lf 40134926016521)) (node (lf 100617059377319) (lf 8633895973994342301736) (lf 100617059377319) (lf 100617059377319)) (node (lf 128657491853515) (lf 1035944470044786772) (lf 128657491853515) (lf 128657491853515)) (node (lf 827437) (lf 891809487940616214) (lf 827437) (lf 827437))) (node (node (lf 14026940557) (lf 7516782603) (lf 14026940557) (lf 14026940557)) (node (lf 1053944579064430763) (lf 7822338316140471222316) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 46734814781461) (lf 6272631650169745866760) (lf 46734814781461) (lf 46734814781461)) (node (lf 3162371) (lf 7969732118148251156512) (lf 3162371) (lf 3162371))) (node (node (lf 5972893717) (lf 7822194189957278826520) (lf 5972893717) (lf 5972893717)) (node (lf 12282388643) (lf 8412670159695316156468) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 792710503452557324) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211569) (lf 8781623046772594769956) (lf 3211569) (lf 3211569))) (node (node (lf 12819112095) (lf 6641602571436743295004) (lf 12819112095) (lf 12819112095)) (node (lf 516129) (lf 1026920777310273590) (lf 516129) (lf 516129)) (node (lf 65427854647335) (lf 8781587004781436207116) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391845) (lf 7969876249829001691198) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155085) (lf 963864884028997643) (lf 1155085) (lf 1155085)) (node (lf 3288670247) (lf 954855487496159272) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 1026940568519573594) (lf 5436465227) (lf 5436465227)) (node (lf 131407076245678) (lf 1071965570347876374) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013756563) (lf 1026938369496236043) (lf 12013756563) (lf 12013756563)) (node (lf 95119165653132) (lf 8412679162496524402732) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232641470535) (lf 7010555456314998652936) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7231979448788838760480) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 810731503327019032) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691405335) (lf 1035926877187604532) (lf 3691405335) (lf 3691405335)) (node (lf 1004422578034032798) (lf 6272613637970259607564) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3350935) (lf 8560181054193896308774) (lf 3350935) (lf 3350935))) (node (node (lf 725166411895472272) (lf 85768350007324) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15302557893) (lf 1053944574903140410) (lf 15302557893) (lf 15302557893)) (node (lf 135805726941383) (lf 7010483405318030360596) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375473) (lf 8781695118660283990078) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 126452897726475) (lf 8191327255104513048646) (lf 155659)) (node (lf 1351717) (lf 7822194198753371848744) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 125351842578504) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960348811304) (lf 7305793440084505690132) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 647199) (lf 963870381587218443) (lf 647199) (lf 647199)) (node (lf 97318121824393) (lf 7896017206044386557996) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 666607513118081032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 7674611231267590848538) (lf 2023635) (lf 2023635))) (node (node (lf 117110136316053) (lf 126452897808486) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 7527091336166825705524) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 8560181037701221892104) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277083) (lf 8191291205416773091360) (lf 3277083) (lf 3277083))) (node (node (lf 15944730714125) (lf 7896161310237346398232) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 963870381587365942) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 8191120057635816423436) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 7969885246033140170794) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483134469) (lf 810733698323546123) (lf 8781650096957661364312) (lf 2483134469)) (node (lf 1026915284316102818) (lf 8486313014205142695976) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1663051) (lf 8412679184486756958292) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 972865486348091414) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 2214731789) (lf 112155286896651) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 819749697698054188) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 7969687068957837836296) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 7969876230037792391194) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 7527028270378879615000) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 981883680853655604) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 8634103130781108699160) (lf 1302559) (lf 1302559)) (node (lf 516155) (lf 8634031089679745056822) (lf 516155) (lf 516155)) (node (lf 128108474179749) (lf 8781505939988143390732) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 7969876242132420296752) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605864921497911300) (lf 92368037019688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 837761897184313384) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448843) (lf 8634058128869695373398) (lf 5436448843) (lf 5436448843)) (node (lf 7584211047) (lf 891817184522125334) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879587985) (lf 1026932871938015243) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 7969732104954111623176) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260675) (lf 7969741125347505913888) (lf 3260675) (lf 3260675))) (node (node (lf 88520954912905) (lf 774702706307989528) (lf 88520954912905) (lf 88520954912905)) (node (lf 6863008549520194945170) (lf 8043744285419708792884) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510338139) (lf 972854491231731724) (lf 6510338139) (lf 6510338139)) (node (lf 3375413) (lf 8560081975002093977638) (lf 3375413) (lf 3375413))) (node (node (lf 14966841503) (lf 6715425576528734748700) (lf 14966841503) (lf 14966841503)) (node (lf 4765294659) (lf 8634103147273783115830) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 8781650055176219508748) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424615) (lf 8191246185913173721150) (lf 3424615) (lf 3424615)))) (node (node (node (lf 95118293082253) (lf 1035922479140667403) (lf 95118293082253) (lf 95118293082253)) (node (lf 7046766631) (lf 963862686750916648) (lf 7046766631) (lf 7046766631)) (node (lf 5302214727) (lf 1053962167089184858) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 999917870841004054) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801122323) (lf 117655261069323) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 8412697176895033917484) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 8560081958509419560968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 7969849211738563002400) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 7896026202248525037592) (lf 102815008792731) (lf 102815008792731)) (node (lf 7986405399) (lf 8634103146174271488052) (lf 7986405399) (lf 7986405399)) (node (lf 1004422578034032798) (lf 7453205258689818394636) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178821) (lf 8560262118987189125158) (lf 3178821) (lf 3178821))) (node (node (lf 88521156264080) (lf 8412670146501176623132) (lf 88521156264080) (lf 88521156264080)) (node (lf 56630687883331) (lf 963886874261880904) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 7969714097152671875092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391859) (lf 8560181070686570725444) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 819738704125280280) (lf 8781650087062056714310) (lf 548883)) (node (lf 88255274378863047984037892) (lf 8412490009113151242280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 954875278705459276) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 8191291198819703324692) (lf 15638241449) (lf 15638241449))) (node (node (lf 1302673) (lf 1026920779659116598) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 8486313016404165951532) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843418185) (lf 720650709317632008) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 8781415875692177211418) (lf 1728691) (lf 1728691))) (node (node (lf 954862087250813074) (lf 6346382606463792283672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288703017) (lf 819754094670823476) (lf 3288703017) (lf 3288703017)) (node (lf 48934106505241) (lf 7969930263337716285448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391773) (lf 8560262115688654241824) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305635340) (lf 954846691403137048) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414164371814563866) (lf 100063074910262) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 7969930282029413957674) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 963856087935844363) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 819747495990444072) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 981901274516242516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 925803) (lf 855775192826560534) (lf 925803) (lf 925803))) (node (node (lf 3288473609) (lf 125351037042695) (lf 3288473609) (lf 3288473609)) (node (lf 129204227498147) (lf 918828887084433452) (lf 129204227498147) (lf 129204227498147)) (node (lf 14430150867) (lf 7231844327605877866504) (lf 14430150867) (lf 14430150867)) (node (lf 1908953) (lf 7674755346455666966554) (lf 1908953) (lf 1908953))) (node (node (lf 48930482233367) (lf 756688306724732952) (lf 48930482233367) (lf 48930482233367)) (node (lf 1466419) (lf 98963563282484) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 7305577262904345001996) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326247) (lf 7969876235535350530084) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 6346436651858344083484) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309471) (lf 8412679167994082541622) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909249589412) (lf 8191246158425383026700) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342687) (lf 7969903263730184568880) (lf 3342687) (lf 3342687)))) (node (node (node (lf 756688309946753158) (lf 1026913083077722152) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8486322021408760414342) (lf 92366493515816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1053959967663194198) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960527) (lf 1071961172301299734) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 112157702848523) (lf 1204243) (lf 1204243)) (node (lf 26941055082509) (lf 7896161321232462676012) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708356) (lf 7305658325498614562824) (lf 118761551708356) (lf 118761551708356)) (node (lf 3178761) (lf 7010555469509138186272) (lf 3178761) (lf 3178761))) (node (node (lf 87971199090824) (lf 7527082313574408159256) (lf 87971199090824) (lf 87971199090824)) (node (lf 3557072917) (lf 8634040095779488186420) (lf 3557072917) (lf 3557072917)) (node (lf 6510338079) (lf 6493947545257412608012) (lf 6510338079) (lf 6510338079)) (node (lf 3178809) (lf 7969849215037097885734) (lf 3178809) (lf 3178809))) (node (node (lf 53328528777241) (lf 810733702350274588) (lf 53328528777241) (lf 53328528777241)) (node (lf 46734412161093) (lf 1053942375879884854) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 855765297221779476) (lf 135805726957799) (lf 135805726957799)) (node (lf 3309929) (lf 7969930293024530235454) (lf 3309929) (lf 3309929)))) (node (node (node (lf 94568470151309) (lf 837768490630152203) (lf 94568470151309) (lf 94568470151309)) (node (lf 57727649128485) (lf 1053934678895755304) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 1053968763756265568) (lf 7449731143) (lf 7449731143)) (node (lf 7584161841) (lf 6272613645666841002010) (lf 7584161841) (lf 7584161841))) (node (node (lf 46732801187861) (lf 1053962166686400523) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 1026915279752134700) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 7674701293364533772296) (lf 122610110881991) (lf 122610110881991)) (node (lf 3522835) (lf 7305793446681575456800) (lf 3522835) (lf 3522835))) (node (node (lf 120409073885339) (lf 8486322012608304431128) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465887019174) (lf 1053941276368257076) (lf 104465887019174) (lf 104465887019174)) (node (lf 53332287299617) (lf 7010501415318493364236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 7010555475006696325162) (lf 3227975) (lf 3227975))) (node (node (lf 6644080675) (lf 963856088607408156) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 1053958868151468104) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266164902) (lf 7969732111551181389844) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3449251) (lf 8560199085085080240196) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 963853892201398296) (lf 8781587038866296668234) (lf 1335431)) (node (lf 99517413499043) (lf 6715425583125804515368) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745221) (lf 1026932871938179148) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801067) (lf 855768595756695574) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1433735) (lf 100063074762763) (lf 1433735) (lf 1433735)) (node (lf 1044931881915957412) (lf 819749695013699628) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 101553901350691461298454544) (lf 891787497707847688) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974935) (lf 8191147086930162090010) (lf 974935) (lf 974935))) (node (node (lf 47832447000599) (lf 8412417942723020161048) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672337) (lf 819754095744565300) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287234073) (lf 8560262102494514708488) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 6494001601647080685604) (lf 3522845) (lf 3522845))) (node (node (lf 88521223397517) (lf 963853890657894424) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816351084699) (lf 918834385984782390) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778806341) (lf 8560081960708442816524) (lf 6778806341) (lf 6778806341)) (node (lf 3408215) (lf 7305766433879904206896) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1368199) (lf 1035913683047514123) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 8043600163634562908200) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 116555749523540) (lf 129207314784459) (lf 129207314784459)) (node (lf 925797) (lf 792726996127137814) (lf 925797) (lf 925797))) (node (node (lf 5436219409) (lf 126450682888203) (lf 5436219409) (lf 5436219409)) (node (lf 129205167055019) (lf 1026915279751938092) (lf 129205167055019) (lf 129205167055019)) (node (lf 14430134419) (lf 7969714090555602108424) (lf 14430134419) (lf 14430134419)) (node (lf 210014640652382) (lf 8781587012478017601562) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143619751945) (lf 756688307798474776) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 918833287546896436) (lf 12550840499) (lf 12550840499)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244331) (lf 7969930278730879074340) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 756690505747988508) (lf 4228112407) (lf 4228112407)) (node (lf 105015844126878) (lf 981884780768084022) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029942616103) (lf 8191264172823892541452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3490145) (lf 8560262124484747264048) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 810742494416699403) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 7896161319033439420456) (lf 26940786663461) (lf 26940786663461)) (node (lf 114362968260748) (lf 1026938370301657174) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407344877774) (lf 936857579513495574) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 82814444134824463330082835) (lf 116555749425163) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 8634031084182186917932) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 8560036922513145774088) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 7969786161343779700768) (lf 3293449) (lf 3293449))) (node (node (lf 118757994471560) (lf 810731502253277208) (lf 118757994471560) (lf 118757994471560)) (node (lf 12148162708) (lf 8486484157588052852788) (lf 12148162708) (lf 12148162708)) (node (lf 105784551419033653416149022) (lf 7674539165976971395084) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 7969876236634862157862) (lf 3440955) (lf 3440955))) (node (node (lf 87046200935750735069642768) (lf 8486322014807327686684) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 963872582355566650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 7305604288900155785236) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244399) (lf 8191327250706466537534) (lf 3244399) (lf 3244399)))) (node (node (node (lf 253969) (lf 98965106982964) (lf 253969) (lf 253969)) (node (lf 3288670217) (lf 1026913081534218280) (lf 3288670217) (lf 3288670217)) (node (lf 14966989007) (lf 1035953266137808996) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7674566195271317061658) (lf 974947) (lf 974947))) (node (node (lf 86321931657363) (lf 126450683084811) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 8486529189186280128556) (lf 7449600047) (lf 7449600047)) (node (lf 9076798002144061571270) (lf 7453367386077380771848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 8781532972581023940640) (lf 3211543) (lf 3211543))) (node (node (lf 837756402579759250) (lf 954846689523990552) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135252682399910) (lf 7896044233139708969014) (lf 135252682399910) (lf 135252682399910)) (node (lf 12986944728738332016672) (lf 7453232280287582666764) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375433) (lf 7969786166841337839658) (lf 3375433) (lf 3375433))) (node (node (lf 12013838499) (lf 85769423945756) (lf 12013838499) (lf 12013838499)) (node (lf 126457663250566) (lf 1026938369496236104) (lf 126457663250566) (lf 126457663250566)) (node (lf 57731273498697) (lf 8781415872393642328084) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359103) (lf 8781587035567761784900) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 7969930297422576746566) (lf 155653)) (node (lf 12013887651) (lf 6715389554328785485864) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 128649974775880) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 7969786154746709934100) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 647179) (lf 100064618414134) (lf 647179) (lf 647179)) (node (lf 97318121824421) (lf 810742495758942252) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 6272523563778688778248) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 6494019610548032061466) (lf 679987) (lf 679987))) (node (node (lf 117110136283283) (lf 1053967664244621323) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1053936878321745964) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568553951430) (lf 7674737322161552801800) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162395) (lf 8560181050895361425440) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 83570400493592) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 837769593765707830) (lf 434201) (lf 434201)) (node (lf 6913024067) (lf 7305676342096147333132) (lf 6913024067) (lf 6913024067)) (node (lf 3178833) (lf 8191210146121038413866) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 83571944325144) (lf 8560289163674697580624) (lf 2483101701)) (node (lf 125906229469349) (lf 8043591156435308150824) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 1053954470507790412) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411765419) (lf 882793492458504214) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 927837191354318982) (lf 1035930175722176523) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 819749696624312364) (lf 1400875) (lf 1400875)) (node (lf 14027423888) (lf 5903651732698609958920) (lf 14027423888) (lf 14027423888)) (node (lf 2023607) (lf 8560145018799807512602) (lf 2023607) (lf 2023607))) (node (node (lf 84023517546408279781031942) (lf 6715371531134182948888) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318390276241) (lf 918833285130944564) (lf 97318390276241) (lf 97318390276241)) (node (lf 14564368537) (lf 5903624713299868942348) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 7305676355290286866468) (lf 3227941) (lf 3227941))) (node (node (lf 87971467575436) (lf 1035911484024815640) (lf 87971467575436) (lf 87971467575436)) (node (lf 855786745484361882) (lf 954863183003811894) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474425541) (lf 7969849200743446724620) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 8560145030894435418160) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 819747500218302504) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 819747498674798632) (lf 127005338443943) (lf 127005338443943)) (node (lf 128657491869899) (lf 1053958868554301524) (lf 128657491869899) (lf 128657491869899)) (node (lf 630829) (lf 936845484885409814) (lf 630829) (lf 630829))) (node (node (lf 10805715081) (lf 963882476215304203) (lf 10805715081) (lf 10805715081)) (node (lf 1053944578930204834) (lf 7896125292435443646508) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1531272257522516036) (lf 6493992579054663139336) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3187075) (lf 7010510433512864399392) (lf 3187075) (lf 3187075))) (node (node (lf 2214797321) (lf 774702705234247704) (lf 2214797321) (lf 2214797321)) (node (lf 12282388627) (lf 8486457135990288580660) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 855760899175268364) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 8781695104366632828964) (lf 3244337) (lf 3244337))) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 4228259873) (lf 1035927976699232310) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798918) (lf 8191327223218675843084) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457381) (lf 7453376422963449479230) (lf 3457381) (lf 3457381)))) (node (node (node (lf 80999653353768227677749252) (lf 981879282806915083) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26940786663433) (lf 963862685677174824) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 1035947767908532314) (lf 5436465223) (lf 5436465223)) (node (lf 1076488969238724782) (lf 972891874627551254) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14161240211) (lf 1035945568885194763) (lf 14161240211) (lf 14161240211)) (node (lf 96768634421388) (lf 8634040091381441675308) (lf 96768634421388) (lf 96768634421388)) (node (lf 47834326425623) (lf 7305703361494888349704) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 7305766425083811184672) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 6863008534118911098904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309031) (lf 1053941275965521972) (lf 4228309031) (lf 4228309031)) (node (lf 122610177982622) (lf 6493974566855176880140) (lf 122610177982622) (lf 122610177982622)) (node (lf 3375425) (lf 7969930279830390702118) (lf 3375425) (lf 3375425))) (node (node (lf 88521290514584) (lf 1026906483658915868) (lf 88521290514584) (lf 88521290514584)) (node (lf 125358554316997) (lf 1026932871938015304) (lf 125358554316997) (lf 125358554316997)) (node (lf 135805726941351) (lf 7231844334202947633172) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 7674737355146901635140) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286731) (lf 702645106632753163) (lf 8560262136579375169606) (lf 286731)) (node (lf 55528894275619) (lf 7895981175048344272936) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 126451354222664) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257893) (lf 7969885233938512265236) (lf 15638257893) (lf 15638257893))) (node (node (lf 647215) (lf 981884780365135883) (lf 647215) (lf 647215)) (node (lf 128104984289447) (lf 8043591158634331406380) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 5903624711100845686792) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7969759136447480545306) (lf 2023603) (lf 2023603))) (node (node (lf 117110136348821) (lf 126451354222603) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 7822239241346715402292) (lf 16040452263) (lf 16040452263)) (node (lf 48934106603545) (lf 8781541966586139164680) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293467) (lf 8560226086891635212320) (lf 3293467) (lf 3293467))) (node (node (lf 18143888187405) (lf 954846690329395224) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 100062001168438) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772459235) (lf 8781415867995595816972) (lf 15772459235) (lf 15772459235)) (node (lf 3375445) (lf 8781541985277836836906) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 819740897712504843) (lf 8781695132953935151192) (lf 4630618117)) (node (lf 1026919682362613922) (lf 8633886966795087544360) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 58829979623499) (lf 8486466160781729382484) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 999887084514967574) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3288473613) (lf 116557292929096) (lf 3288473613) (lf 3288473613)) (node (lf 102816082665643) (lf 8412553061706957799468) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933443) (lf 8559982879317617229832) (lf 5704933443) (lf 5704933443)) (node (lf 2023657) (lf 8560172040397571784730) (lf 2023657) (lf 2023657))) (node (node (lf 48929945346069) (lf 7822176175558769311768) (lf 48929945346069) (lf 48929945346069)) (node (lf 97318457409680) (lf 98962489540660) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558297154224275530) (lf 6493920523659648335884) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227943) (lf 7969786163542802956324) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 1026904285441196056) (lf 2214846491) (lf 2214846491)) (node (lf 516151) (lf 954863184077553718) (lf 516151) (lf 516151)) (node (lf 127558718603460) (lf 7969876222341210996748) (lf 127558718603460) (lf 127558718603460)) (node (lf 3539291) (lf 7969885249331675054128) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869319544422404) (lf 981877083783626763) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 963862685005971496) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 981902374027870294) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 972881979022753814) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 1035940071326973963) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 8486421102795223040044) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 8560027915313891016712) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 6494019613846566944800) (lf 3318163) (lf 3318163))) (node (node (lf 119307817394325) (lf 6715425574329711493144) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 963869282746941492) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 1071933684510277644) (lf 6510338135) (lf 6510338135)) (node (lf 3391797) (lf 8781442903887011250214) (lf 3391797) (lf 3391797))) (node (node (lf 999903581619609754) (lf 8043591149838238384156) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5033746499) (lf 1026920778115612726) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 720657306387398676) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457383) (lf 8560181067388035842110) (lf 3457383) (lf 3457383)))) (node (node (node (lf 112710479126669) (lf 94565516541963) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727112241161) (lf 8412697174696010661928) (lf 57727112241161) (lf 57727112241161)) (node (lf 6375989323) (lf 1035953265466703968) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 1044953867785797654) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 119853210615819) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 8486484153190006341676) (lf 4228259887) (lf 4228259887)) (node (lf 103367511405016791359471638) (lf 8781442887394336833544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260687) (lf 8191210140623480274976) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 8043600154838469885976) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638307581975) (lf 1026919678603984948) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018385) (lf 7674566187574735667212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 8781623047872106397734) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 8486457122796149047324) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 116554675683400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 8560009907512451268628) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506547) (lf 8781541999571487998020) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548899) (lf 819738698689216523) (lf 8781695123058330501190) (lf 548899)) (node (lf 95119098552483) (lf 8486276985408123666472) (lf 95119098552483) (lf 95119098552483)) (node (lf 48933703852101) (lf 8412679180088710447180) (lf 48933703852101) (lf 48933703852101)) (node (lf 128108541542568) (lf 8781587009179482718228) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 128104447385737) (lf 8633886968994110799916) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192781) (lf 747672307484508168) (lf 62128917192781) (lf 62128917192781)) (node (lf 135255098540210) (lf 7010555466210603302938) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 954862087519248530) (lf 6641530511643681980440) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 26941055115281) (lf 8412535051706494795828) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287332425) (lf 8191291192222633558024) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440925) (lf 8781623044573571514400) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 8043744270026546003992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 7822338321638029361206) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 7674638245168773726220) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 8191327239711350259754) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 981870486713761803) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 7527091329569755938856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 1026937269984690260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 876645) (lf 891803990382395414) (lf 876645) (lf 876645))) (node (node (lf 5435957257) (lf 125353386082376) (lf 5435957257) (lf 5435957257)) (node (lf 129205167038635) (lf 954857684640268332) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698586323) (lf 7305631303900850290696) (lf 14698586323) (lf 14698586323)) (node (lf 16510681304) (lf 7969930273233320935450) (lf 16510681304) (lf 16510681304))) (node (node (lf 1677910025) (lf 8412471985918548705304) (lf 1677910025) (lf 1677910025)) (node (lf 3959857203) (lf 7896125296833490157620) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066955) (lf 7453151215494289850380) (lf 122610245066955) (lf 122610245066955)) (node (lf 3506473) (lf 7674737337554715590692) (lf 3506473) (lf 3506473))) (node (node (lf 2080595991) (lf 6715371533333206204444) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 8486466144289054965814) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 127558718357668) (lf 8781541968785162420236) (lf 127558718357668) (lf 127558718357668)) (node (lf 3375457) (lf 7969930285327948841008) (lf 3375457) (lf 3375457)))) (node (node (node (lf 83572548509830) (lf 1035920282332479528) (lf 83572548509830) (lf 83572548509830)) (node (lf 8486322024707362447494) (lf 918826689403387944) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713566560397) (lf 117655261151318) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 891820483057057814) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1543675923) (lf 116557293027412) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 954857685445673004) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761551708308) (lf 7674593206973476683784) (lf 118761551708308) (lf 118761551708308)) (node (lf 3211529) (lf 7231916398394055458848) (lf 3211529) (lf 3211529))) (node (node (lf 972865490711117960) (lf 7822230218754297856024) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1387137825643986964) (lf 963869283820683316) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6376087639) (lf 7010456379322219577356) (lf 6376087639) (lf 6376087639)) (node (lf 3277113) (lf 8191210143922015158310) (lf 3277113) (lf 3277113))) (node (node (lf 6509830173) (lf 6863008536317934354460) (lf 6509830173) (lf 6509830173)) (node (lf 55530505183301) (lf 102262098165818) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777095) (lf 891794094777614356) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342697) (lf 8191291221909447508030) (lf 3342697) (lf 3342697)))) (node (node (node (lf 112160656195725) (lf 98965106786356) (lf 112160656195725) (lf 112160656195725)) (node (lf 2751766537) (lf 92366493712424) (lf 2751766537) (lf 2751766537)) (node (lf 7449862223) (lf 126451354222688) (lf 7449862223) (lf 7449862223)) (node (lf 7583965233) (lf 6493974574551758274586) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801122309) (lf 119854284357643) (lf 46732801122309) (lf 46732801122309)) (node (lf 7449468971) (lf 1035922479141093420) (lf 7449468971) (lf 7449468971)) (node (lf 135804250415303) (lf 7969849198544423469064) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 7969876233336327274528) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 8633895965198249279512) (lf 120407194820755) (lf 120407194820755)) (node (lf 1107989974220161190) (lf 837769591081353270) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315920) (lf 7305649320498383061004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260743) (lf 7231916403891613597738) (lf 3260743) (lf 3260743))) (node (node (lf 2886000675) (lf 8412679153700431380508) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 116555749425224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 7010510426915794632724) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 7969930296323065118788) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 83571944194072) (lf 8191327257303536304202) (lf 1335443)) (node (lf 125905692565667) (lf 810740296735686696) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 112157703012428) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 999883785980035094) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695879) (lf 918836583665713163) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 7527091331768779194412) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14027440332) (lf 936823494652641288) (lf 14027440332) (lf 14027440332)) (node (lf 974903) (lf 7305766421785276301338) (lf 974903) (lf 974903))) (node (node (lf 84022336846697872777953286) (lf 8633778871607937433624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 8043618184630142189620) (lf 7583703081) (lf 7583703081)) (node (lf 12691792317210438467608) (lf 8781623031379431981064) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178785) (lf 7305658340891777351716) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 981868288093667352) (lf 86322065875085) (lf 86322065875085)) (node (lf 104466155454634) (lf 8412634131997808754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 7047258181) (lf 8781442889593360089100) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 7453340386469849055280) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1630343) (lf 1053928081825431563) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 819747497601056808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 8486529211176512684116) (lf 129207314800843) (lf 129207314800843)) (node (lf 925773) (lf 1071950177184858134) (lf 925773) (lf 925773))) (node (node (lf 9731940489) (lf 128649974579211) (lf 9731940489) (lf 9731940489)) (node (lf 129205167022243) (lf 1035922479140896812) (lf 129205167022243) (lf 129205167022243)) (node (lf 14698569875) (lf 8191075019440519381000) (lf 14698569875) (lf 14698569875)) (node (lf 210014640652350) (lf 8191327230915257237530) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214797333) (lf 6641602569237720039448) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244874) (lf 8559955859918876213260) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309867) (lf 8191291207615796346916) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 8412471988117571960860) (lf 6375596055) (lf 6375596055)) (node (lf 105015575691422) (lf 8412697182392592056374) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273252903) (lf 8781559983183671934988) (lf 57731273252903) (lf 57731273252903)) (node (lf 3514795) (lf 8781623053369664536624) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 819749693805658123) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 954855486422417448) (lf 2751782949) (lf 2751782949)) (node (lf 112713499443340) (lf 8634112172065223917654) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407344877742) (lf 972886377069330454) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10403094675) (lf 981902372551442443) (lf 10403094675) (lf 10403094675)) (node (lf 792728653582860428) (lf 954857686519414828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232775721031) (lf 8781397851398063046664) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 8191147090228696973344) (lf 3326217) (lf 3326217))) (node (node (lf 972865490711117960) (lf 8412526029114077249560) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12148048020) (lf 8634058110177997701172) (lf 12148048020) (lf 12148048020)) (node (lf 122610245099727) (lf 7969687071156861091852) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473723) (lf 7674737338654227218470) (lf 3473723) (lf 3473723))) (node (node (lf 88521357631641) (lf 819740901605031964) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377247941) (lf 1026922976333529146) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 7674539170375017906196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3285391) (lf 8560262132181328658494) (lf 3285391) (lf 3285391)))) (node (node (node (lf 385041) (lf 1035926877187244043) (lf 385041) (lf 385041)) (node (lf 7046832169) (lf 8634112146776456478760) (lf 7046832169) (lf 7046832169)) (node (lf 16040730831) (lf 1053967664647323748) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 7969714100451206758426) (lf 974931) (lf 974931))) (node (node (lf 99516071190675) (lf 128649974775819) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 8634103141776224976940) (lf 11879702699) (lf 11879702699)) (node (lf 999917878962176198) (lf 7674728314962298044424) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3227927) (lf 7453376406470775062560) (lf 3227927) (lf 3227927))) (node (node (lf 981871590655615122) (lf 963853888912949272) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 450613) (lf 8043618185729653817398) (lf 450613) (lf 450613)) (node (lf 1585320401054597152) (lf 7969741114352389636108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3408201) (lf 7305766430581369323562) (lf 3408201) (lf 3408201))) (node (node (lf 15235063971) (lf 8486529180390187106332) (lf 15235063971) (lf 15235063971)) (node (lf 126458200121478) (lf 1053959967663112264) (lf 126458200121478) (lf 126458200121478)) (node (lf 62129454243913) (lf 7010555462912068419604) (lf 62129454243913) (lf 62129454243913)) (node (lf 3383707) (lf 8191327254005001420868) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 8191291226307494019142) (lf 286725)) (node (lf 15235113123) (lf 774711499716657192) (lf 15235113123) (lf 15235113123)) (node (lf 40136939708425) (lf 7516979272) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 8781442893991406600212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 385031) (lf 954863185621057590) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 7527082324569524437036) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714439) (lf 6493884492663606050824) (lf 16040714439) (lf 16040714439)) (node (lf 1666396739890462770) (lf 7010528444612839030810) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516339658901) (lf 125351842578443) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 6863008549512073887796) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 7969885227341442498568) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8781541979780278698016) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236565) (lf 8412634115505134338072) (lf 18143888236565) (lf 18143888236565)) (node (lf 335897) (lf 918834384642572342) (lf 335897) (lf 335897)) (node (lf 6913024035) (lf 7453250294686092181516) (lf 6913024035) (lf 6913024035)) (node (lf 3244369) (lf 8560145027595900534826) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 83570400100363) (lf 8781695128555888640080) (lf 4630585349)) (node (lf 125906229502117) (lf 810740298346299432) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 8043744303011894837332) (lf 57730333745161) (lf 57730333745161)) (node (lf 129207851638955) (lf 891800691847462934) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187857) (lf 1053944574500093963) (lf 1187857) (lf 1187857)) (node (lf 90067113590792198824411146) (lf 8486322023603420708908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 7231817306008113594376) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8781505947684724785178) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 6862945483724127797272) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 954862082686779444) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311374647448) (lf 6051198665889813790732) (lf 119311374647448) (lf 119311374647448)) (node (lf 3309861) (lf 7969759141945038684196) (lf 3309861) (lf 3309861))) (node (node (lf 86321998758028) (lf 83570400690200) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 8412670160794827784246) (lf 1564735) (lf 1564735)) (node (lf 128108474425509) (lf 8191210129628363997196) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391835) (lf 7305793455477668479024) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 819747494782369803) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 837761896110571560) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 8412697199984778100822) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 972874282441244694) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 981896874993221643) (lf 11879456905) (lf 11879456905)) (node (lf 1053944579064422562) (lf 8043699245025388494892) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1531272257522515988) (lf 7305649318299359805448) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 7305658338692754096160) (lf 3227907) (lf 3227907))) (node (node (lf 5972959257) (lf 8412490000317058220056) (lf 5972959257) (lf 5972959257)) (node (lf 12550824099) (lf 8634031088580233429044) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 891789696731103244) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7305703377987562766374) (lf 3309873) (lf 3309873))) (node (node (lf 12819095707) (lf 774704904257503260) (lf 12819095707) (lf 12819095707)) (node (lf 401441) (lf 100063075106870) (lf 401441) (lf 401441)) (node (lf 108203214782563847118798886) (lf 8781623033578455236620) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506533) (lf 7674737351848366751806) (lf 3506533) (lf 3506533)))) (node (node (node (lf 81000833945388945089052676) (lf 94564442800139) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727649128487) (lf 8412679160297501147176) (lf 57727649128487) (lf 57727649128487)) (node (lf 6376005711) (lf 119854284406874) (lf 6376005711) (lf 6376005711)) (node (lf 7584211049) (lf 999913472794427414) (lf 7584211049) (lf 7584211049))) (node (node (lf 945853788618653843) (lf 1053959967663112203) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1433647) (lf 963864885774172204) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 7674638242969750470664) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 7453340377673756033056) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 819738699897421848) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228309015) (lf 98963563479092) (lf 4228309015) (lf 4228309015)) (node (lf 122610177917086) (lf 7010483400919983849484) (lf 122610177917086) (lf 122610177917086)) (node (lf 3408193) (lf 8560226090190170095654) (lf 3408193) (lf 3408193))) (node (node (lf 88521290514576) (lf 918820092333621276) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 1053954470104891464) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 7305631310497920057364) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506545) (lf 7969885260326791331908) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548875) (lf 756688302966505483) (lf 8781623065464292442182) (lf 548875)) (node (lf 55528894275589) (lf 8043555127638289121320) (lf 55528894275589) (lf 55528894275589)) (node (lf 57730333745223) (lf 128650377510984) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608659625) (lf 8781541973183208931348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 81605370723245044590002182) (lf 100064618610742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104447402121) (lf 810742497369554988) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523156041) (lf 7010429355525432049672) (lf 44535523156041) (lf 44535523156041)) (node (lf 1859795) (lf 8191120065332397817882) (lf 1859795) (lf 1859795))) (node (node (lf 810733705035423890) (lf 128650377510923) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040583343) (lf 7896026217641687826484) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348809) (lf 7674755336560062316552) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326235) (lf 8781587015776552484896) (lf 3326235) (lf 3326235))) (node (node (lf 10477894764999764770828) (lf 8412670144302153367576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1414164371814629418) (lf 1026920777310076982) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 7010555458514021908492) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7674755355251759988778) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630683653) (lf 837755296490422283) (lf 8781695136252470034526) (lf 4630683653)) (node (lf 1026919682631049378) (lf 810740299420041256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 58829979639883) (lf 8634040113371674230868) (lf 58829979639883) (lf 58829979639883)) (node (lf 129207784521898) (lf 1044923081459761174) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5435957261) (lf 117656804573256) (lf 5435957261) (lf 5435957261)) (node (lf 129204361732267) (lf 8633913990591875072044) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933395) (lf 6125039683181291503624) (lf 5704933395) (lf 5704933395)) (node (lf 2023641) (lf 7969885237237047148570) (lf 2023641) (lf 2023641))) (node (node (lf 18143619768329) (lf 7895963151853741735960) (lf 18143619768329) (lf 18143619768329)) (node (lf 97318457376912) (lf 1026919677798449204) (lf 97318457376912) (lf 97318457376912)) (node (lf 1558297154224275482) (lf 7010429357724455305228) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260711) (lf 8560081973902582349860) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 1035911484695953432) (lf 2214846487) (lf 2214846487)) (node (lf 4228341815) (lf 8043744286519220420662) (lf 4228341815) (lf 4228341815)) (node (lf 127558718603428) (lf 7453376395475658784780) (lf 127558718603428) (lf 127558718603428)) (node (lf 3277151) (lf 8560181059691454447664) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79791760605869320014209030) (lf 92368037216296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6715398561535624495238) (lf 1026913080728682536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 1026938369496318038) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 999903577189629974) (lf 7449960551) (lf 7449960551))) (node (node (lf 14027202705) (lf 1053954470104891403) (lf 14027202705) (lf 14027202705)) (node (lf 24741897609229) (lf 8633995055385167888428) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3350935) (lf 7010528447911373914144) (lf 3350935) (lf 3350935))) (node (node (lf 119307280490633) (lf 6862999526919656341528) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187621) (lf 8412679166894570913844) (lf 3557187621) (lf 3557187621)) (node (lf 53332690001951) (lf 5903651734897633214476) (lf 53332690001951) (lf 53332690001951)) (node (lf 3506485) (lf 7231979452087373643814) (lf 3506485) (lf 3506485))) (node (node (lf 1318945) (lf 810733701276532764) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8634112154473037873206) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 738671705165316116) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178857) (lf 8781541996272953114686) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112711552868493) (lf 819754097288069172) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670245) (lf 981877085260431400) (lf 3288670245) (lf 3288670245)) (node (lf 7449731147) (lf 1053967664244621408) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 1071975465952673814) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 1026940568519524363) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 8634058105779951190060) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 7231979435594699227144) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293455) (lf 8560145022098342395936) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 819738701508034584) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015642841255) (lf 8634112153373526245428) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690018337) (lf 7969714092754625363980) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 8560289140584953397286) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 8634031075386093895708) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1026937269984591944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8781695141208057757862) (lf 8781370836397368541204) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539315) (lf 7674755369545411149892) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571943997464) (lf 7969930299621600002122) (lf 77978150488493595035746308)) (node (lf 99517145063587) (lf 8633850937998068514856) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874309) (lf 963882477960216652) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925227) (lf 8191327227616722354196) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 1053942375476805643) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 810742498443296812) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192777) (lf 855758700152012808) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 7674638252865355120666) (lf 2023543) (lf 2023543))) (node (node (lf 954862087519273109) (lf 6715317487938654404632) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 62125695672361) (lf 8486322028001467220020) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332377) (lf 8560226073697495678984) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473693) (lf 8560289137286418513952) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305586188) (lf 963853889584152600) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 7896125297933001785398) (lf 105015911276699) (lf 105015911276699)) (node (lf 1053968771944571042) (lf 7969786150348663422988) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3539285) (lf 8781623050071129653290) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 85768349646859) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 7822239234749645635624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 1035944469373648980) (lf 120410416455883) (lf 120410416455883)) (node (lf 876621) (lf 972868784883023894) (lf 876621) (lf 876621))) (node (node (lf 3288604689) (lf 125351037042699) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 963864884029227052) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916691) (lf 7453205256490795139080) (lf 14295916691) (lf 14295916691)) (node (lf 7986864191) (lf 8191291202118238208026) (lf 7986864191) (lf 7986864191))) (node (node (lf 48929945346057) (lf 8486258962213521129496) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959873587) (lf 8412634130898297126964) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 7822176177757792567324) (lf 4228112411) (lf 4228112411)) (node (lf 105015844192430) (lf 8634040096878999814198) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 7674755338759085572108) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 8781587024572645507120) (lf 3408225) (lf 3408225)))) (node (node (node (lf 92368641532038) (lf 1035920280117379083) (lf 92368641532038) (lf 92368641532038)) (node (lf 8486322024707295297670) (lf 8412634124301227360296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724033677) (lf 8486529212276024311894) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994831) (lf 936856480001851414) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1812111379) (lf 1035944469373550603) (lf 1812111379) (lf 1812111379)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112082825364) (lf 7969741112153366380552) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227913) (lf 7305703374689027883040) (lf 3227913) (lf 3227913))) (node (node (lf 118757994471572) (lf 7896017195049270280216) (lf 118757994471572) (lf 118757994471572)) (node (lf 99517816152213) (lf 981883681256456244) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376087631) (lf 7305604284502109274124) (lf 6376087631) (lf 6376087631)) (node (lf 3359035) (lf 8560145025396877279270) (lf 3359035) (lf 3359035))) (node (node (lf 2214797329) (lf 8043600157037493141532) (lf 2214797329) (lf 2214797329)) (node (lf 55531042054213) (lf 8412670162993851039802) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 972858889278242836) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457387) (lf 8560226103384309628990) (lf 3457387) (lf 3457387)))) (node (node (node (lf 112161729937549) (lf 963869285364187188) (lf 112161729937549) (lf 112161729937549)) (node (lf 7046766629) (lf 8486529186987256873000) (lf 7046766629) (lf 7046766629)) (node (lf 14027448523) (lf 128650377511008) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 7010483408616565243930) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 125351037239307) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 1053936877919010860) (lf 4228243495) (lf 4228243495)) (node (lf 122609976631495) (lf 8560145008904202862600) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227925) (lf 8191237162221244547104) (lf 3227925) (lf 3227925))) (node (node (lf 120409073901723) (lf 819738702581776408) (lf 120409073901723) (lf 120409073901723)) (node (lf 135252682399922) (lf 7527109351664846848054) (lf 135252682399922) (lf 135252682399922)) (node (lf 1585320401457315872) (lf 7969732107153134878732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 7305703380186586021930) (lf 3293511) (lf 3293511))) (node (node (lf 11208532131) (lf 963856089681149980) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 981902372551442504) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 7969741118750436147220) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 8191291225207982391364) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 10872832134) (lf 83569326358539) (lf 8191327260602071187536) (lf 10872832134)) (node (lf 125906229436579) (lf 7527082322370501181480) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 8634103159368411021388) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164155175485482) (lf 747685501624123414) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433759) (lf 963872580610506763) (lf 1433759) (lf 1433759)) (node (lf 1044928033423917192) (lf 7822239236948668891180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912791199888) (lf 972852292208476168) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 7674701303260138422298) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 702645112269930520) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695639569) (lf 837768493180338228) (lf 62125695639569) (lf 62125695639569)) (node (lf 14564384981) (lf 8560289124092278980616) (lf 14564384981) (lf 14564384981)) (node (lf 3211553) (lf 7969741127546529169444) (lf 3211553) (lf 3211553))) (node (node (lf 88521223348365) (lf 8412697165899917639704) (lf 88521223348365) (lf 88521223348365)) (node (lf 104466155454618) (lf 918834387058524214) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731139018789) (lf 7305766414088694906892) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 7674701315354766327856) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122313) (lf 85769423388683) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 8412535045109425029160) (lf 100616656707747) (lf 100616656707747)) (node (lf 119860593524939) (lf 1026937270790029396) (lf 119860593524939) (lf 119860593524939)) (node (lf 925741) (lf 855780690384781334) (lf 925741) (lf 925741))) (node (node (lf 10805715085) (lf 7516782599) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 1053936877918814252) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 981902380739747986) (lf 8560009900915381501960) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 210014640521278) (lf 8781650062872800903194) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 48930482233365) (lf 6715389545532692463640) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170899) (lf 8043735278220454035508) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244826) (lf 8781316788803793485836) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326251) (lf 8191327236412815376420) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 8633832917002489233436) (lf 6375858207) (lf 6375858207)) (node (lf 860289795624386718) (lf 8634058111277509328950) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 56631493189671) (lf 7969930265536739541004) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539297) (lf 7305793463174249873470) (lf 3539297) (lf 3539297)))) (node (node (node (lf 352267) (lf 837764092583575563) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 8412670153098246389800) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968211596) (lf 1035945569556414550) (lf 114362968211596) (lf 114362968211596)) (node (lf 1076488969238724782) (lf 999907975236206614) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12013707411) (lf 117656804655190) (lf 12013707411) (lf 12013707411)) (node (lf 96768634470564) (lf 8043744281021662281772) (lf 96768634470564) (lf 96768634470564)) (node (lf 52232775720983) (lf 6494019600652427411464) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 8560081971703559094304) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 981883682330198068) (lf 1499191) (lf 1499191)) (node (lf 122610245099679) (lf 8191048000041778364428) (lf 122610245099679) (lf 122610245099679)) (node (lf 3506491) (lf 7969885243834116915238) (lf 3506491) (lf 3506491))) (node (node (lf 88521223381137) (lf 837755297430192156) (lf 88521223381137) (lf 88521223381137)) (node (lf 14228750533) (lf 8486529196882861523002) (lf 14228750533) (lf 14228750533)) (node (lf 131407143526567) (lf 7969687075554907602964) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309935) (lf 8781623061066245931070) (lf 3309935) (lf 3309935)))) (node (node (node (lf 647185) (lf 1053941277911760948) (lf 647185) (lf 647185)) (node (lf 57727649128457) (lf 1035920280788975656) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893198023) (lf 1053968764158951526) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7010510430214329516058) (lf 974899) (lf 974899))) (node (node (lf 117108257235091) (lf 7516979211) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 1026915280557473836) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568621101266) (lf 7969876220142187741192) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3277079) (lf 7674737335355692335136) (lf 3277079) (lf 3277079))) (node (node (lf 981886983952629915) (lf 83569326751768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 450601) (lf 837769592691966006) (lf 450601) (lf 450601)) (node (lf 1859683) (lf 8191102043237306908684) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7453340383171314171946) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 1026906484464451612) (lf 11476983971) (lf 11476983971)) (node (lf 1035945575865442438) (lf 117655261069384) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 57731273269289) (lf 7231916391796985692180) (lf 57731273269289) (lf 57731273269289)) (node (lf 3408255) (lf 8560262135479863541828) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548869) (lf 9060286475) (lf 8560226107782356140102) (lf 548869)) (node (lf 8338730055520019054755) (lf 7527046293573482151976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 1035953265466703944) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807456308923179341512744) (lf 8560145015501272629268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 385055) (lf 963870384875814966) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 7822230229749414133804) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 7969624018563054534664) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 7453250302382673575962) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 1053968763756265483) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 819754093060210740) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 8191246156226359771144) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 7969930276531855818784) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236557) (lf 918817894384107544) (lf 18143888236557) (lf 18143888236557)) (node (lf 1405152774043533336) (lf 954863182198407222) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 106993846205060452603936802) (lf 7969759128750899150860) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3293521) (lf 7969876238833885413418) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1409392645) (lf 756690501989793803) (lf 8560289168072744091736) (lf 1409392645)) (node (lf 810742502202319010) (lf 8412526037910170271784) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99135754527527676485877828) (lf 963886874932985940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 130857656139978) (lf 936836688792256534) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1140957193) (lf 102262098051083) (lf 1140957193) (lf 1140957193)) (node (lf 90068884478223274941366282) (lf 8633895976193365557292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 7674539163777948139528) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 7674728324857902694426) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 756688305114120216) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318457409704) (lf 963869282075738164) (lf 97318457409704) (lf 97318457409704)) (node (lf 1794139) (lf 6124985642184786214924) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 87971467526284) (lf 8486529178191163850776) (lf 87971467526284) (lf 87971467526284)) (node (lf 4228341815) (lf 8486457137089800208438) (lf 4228341815) (lf 4228341815)) (node (lf 125909316706469) (lf 8560145011103226118156) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 7674728336952530599984) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 837761893560287243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 8412553059507934543912) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 8486484176279750525014) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211051) (lf 1071953475719790614) (lf 7584211051) (lf 7584211051))) (node (node (lf 14026940553) (lf 112156629106699) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 918828888426643500) (lf 1417261) (lf 1417261)) (node (lf 1531272257522401300) (lf 7674584199774221926408) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 7674593220167616217120) (lf 3252619) (lf 3252619))) (node (node (lf 5972893705) (lf 8633850929201975492632) (lf 5972893705) (lf 5972893705)) (node (lf 12550824083) (lf 954862084565925940) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034775) (lf 909804095509020684) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326257) (lf 7969786164642314584102) (lf 3326257) (lf 3326257))) (node (node (lf 14966579355) (lf 774704905331245084) (lf 14966579355) (lf 14966579355)) (node (lf 175926021586976) (lf 8486529194683838267446) (lf 175926021586976) (lf 175926021586976)) (node (lf 108203214782563847118569510) (lf 8560289126291302236172) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359079) (lf 7969885257028256448574) (lf 3359079) (lf 3359079)))) (node (node (node (lf 81000834017446539126980612) (lf 1026915279751708683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 2751782921) (lf 8486466136592473571368) (lf 2751782921) (lf 2751782921)) (node (lf 7449747535) (lf 1026940569324912730) (lf 7449747535) (lf 7449747535)) (node (lf 7584210993) (lf 1044949469739221014) (lf 7584210993) (lf 7584210993))) (node (node (lf 1220629) (lf 117656804786262) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 981879283209945132) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 7969786148149640167432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 7674701306558673305632) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769747) (lf 7822239225953552613400) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691307031) (lf 8486529193584326639668) (lf 3691307031) (lf 3691307031)) (node (lf 122609909481630) (lf 7305631306099873546252) (lf 122609909481630) (lf 122609909481630)) (node (lf 3547567) (lf 8191327237512327004198) (lf 3547567) (lf 3547567))) (node (node (lf 88521290481808) (lf 918820093407363100) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687899719) (lf 112157702848584) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 7674566191972782178324) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359091) (lf 8191246189211708604484) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 774702701744422923) (lf 8560289158177139441734) (lf 286739)) (node (lf 88253503491431971867082756) (lf 774711501327269928) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933166964745) (lf 8634031101774372962380) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 7969930269934786052116) (lf 15638257833) (lf 15638257833))) (node (node (lf 1187975) (lf 100062001020939) (lf 1187975) (lf 1187975)) (node (lf 97318121808009) (lf 8412526040109193527340) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750395977) (lf 7969660047360073564168) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 8560054946807259938842) (lf 1859763) (lf 1859763))) (node (node (lf 954848893111279762) (lf 6198808653873847435288) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450033) (lf 8043600170231632674868) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 8560199052099731406856) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375389) (lf 8191327234213792120864) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635348) (lf 8634031073187070640152) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814629402) (lf 1035927976699035702) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 7231916387398939181068) (lf 15772475619) (lf 15772475619)) (node (lf 3424597) (lf 7969903260431649685546) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 73735) (lf 73735)) (node (lf 1026919682631073957) (lf 6863008542915004121128) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 99739700883462732043010058) (lf 963886876006727764) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071985919098699946) (lf 1071944679626637334) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 9060483144) (lf 2214731785) (lf 2214731785)) (node (lf 102815948431523) (lf 837764096207568940) (lf 102815948431523) (lf 102815948431523)) (node (lf 6107619411) (lf 7010483398720960593928) (lf 6107619411) (lf 6107619411)) (node (lf 16577798361) (lf 8191246166121964421146) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214797335) (lf 8043537104443686584344) (lf 2214797335) (lf 2214797335)) (node (lf 97318323159184) (lf 1053941275965325364) (lf 97318323159184) (lf 97318323159184)) (node (lf 1558297154224209946) (lf 7231790286609372577804) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309863) (lf 7969849213937586257956) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 1053925883205468184) (lf 4228128799) (lf 4228128799)) (node (lf 105015911309487) (lf 963870382258569270) (lf 105015911309487) (lf 105015911309487)) (node (lf 1044961022799544484) (lf 7969885229540465754124) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3318163) (lf 8781541988576371720240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001391241) (lf 92365419511819) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486285992611741450374) (lf 1035920280117641256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 1035945568885276758) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833839) (lf 1044939574134423574) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7674638256168252833928) (lf 112157702848519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3020251173) (lf 918828889500385324) (lf 3020251173) (lf 3020251173)) (node (lf 119311307415701) (lf 7010510420318724866056) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 8781415878990712094752) (lf 3383707) (lf 3383707))) (node (node (lf 119307817394313) (lf 810731500642664472) (lf 119307817394313) (lf 119307817394313)) (node (lf 3557187605) (lf 8486466143189543338036) (lf 3557187605) (lf 3557187605)) (node (lf 6510338127) (lf 6272586616372495335436) (lf 6510338127) (lf 6510338127)) (node (lf 3522869) (lf 7305766428382346068006) (lf 3522869) (lf 3522869))) (node (node (lf 2214830105) (lf 8412526031313100505116) (lf 2214830105) (lf 2214830105)) (node (lf 46734143692867) (lf 1035927977370370102) (lf 46734143692867) (lf 46734143692867)) (node (lf 128108608643239) (lf 792714901499068436) (lf 128108608643239) (lf 128108608643239)) (node (lf 3228009) (lf 8560199081786545356862) (lf 3228009) (lf 3228009)))) (node (node (node (lf 112711552966797) (lf 819754091852234763) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786647049) (lf 1026913080728879144) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 125351842578528) (lf 6375989319) (lf 6375989319)) (node (lf 7584161873) (lf 1071984262045827094) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801155093) (lf 1035947767908483083) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 981879284283686956) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748167) (lf 7305766411889671651336) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326223) (lf 8781505950983259668512) (lf 3326223) (lf 3326223))) (node (node (lf 120407060603027) (lf 8412535036313332006936) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802505322663) (lf 1035926877858742324) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332689952801) (lf 8781370831999322030092) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 8781650069469870669862) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 954848890426392604) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1035944469373550664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 7305649324896429572116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3252619) (lf 7969903274725300846660) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 954846692946640920) (lf 8560226109981379395658) (lf 1204359)) (node (lf 125905424130211) (lf 774711502401011752) (lf 125905424130211) (lf 125905424130211)) (node (lf 44535120437257) (lf 8634058123372137234508) (lf 44535120437257) (lf 44535120437257)) (node (lf 7181459499) (lf 8781695095570539806740) (lf 7181459499) (lf 7181459499))) (node (node (lf 1302663) (lf 100064618741814) (lf 1302663) (lf 1302663)) (node (lf 792726454291169416) (lf 6863008545114027376684) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553901283135817486237712) (lf 882780298318888968) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974951) (lf 7969786158045244817434) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 7895909108658213191704) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583703085) (lf 8633895980591412068404) (lf 7583703085) (lf 7583703085)) (node (lf 48933972287513) (lf 8191327221019652587528) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490077) (lf 8781695102167609573408) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397525) (lf 8412679151501408124952) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911211163) (lf 8043699250522946633782) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8191147079233580695564) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 7231979457584931782704) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 1026906483658555403) (lf 1122439) (lf 1122439)) (node (lf 88859811120682653817520134) (lf 7896026211044618059816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129206509478091) (lf 1053958868151566420) (lf 129206509478091) (lf 129206509478091)) (node (lf 876589) (lf 1044926379994693654) (lf 876589) (lf 876589))) (node (node (lf 5436088337) (lf 126452897726536) (lf 5436088337) (lf 5436088337)) (node (lf 129204361715875) (lf 94564443029548) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698602707) (lf 7674566185375712411656) (lf 14698602707) (lf 14698602707)) (node (lf 7449862207) (lf 8560226083593100328986) (lf 7449862207) (lf 7449862207))) (node (node (lf 5972893719) (lf 8633832914803465977880) (lf 5972893719) (lf 5972893719)) (node (lf 12282405043) (lf 8633995059783214399540) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195179) (lf 8191246171619522560036) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 7895963154052764991516) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192414) (lf 963870383332311094) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029942616135) (lf 7969903243938975268876) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440993) (lf 8191327243009885143088) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92369178402950) (lf 92368037347368) (lf 92369178402950) (lf 92369178402950)) (node (lf 1384489) (lf 918826690477129768) (lf 1384489) (lf 1384489)) (node (lf 114362968260804) (lf 8634103164865969160278) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411994799) (lf 972885277557686294) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1812127763) (lf 1053958868151468043) (lf 1812127763) (lf 1812127763)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551593620) (lf 8191102041038283653128) (lf 118761551593620) (lf 118761551593620)) (node (lf 3260681) (lf 7674638256163890004000) (lf 3260681) (lf 3260681))) (node (node (lf 118757524668552) (lf 8043591147639215128600) (lf 118757524668552) (lf 118757524668552)) (node (lf 12148162724) (lf 8412697181293080428596) (lf 12148162724) (lf 12148162724)) (node (lf 6376054863) (lf 7453178237092054122508) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 8781505954281794551846) (lf 3391803) (lf 3391803))) (node (node (lf 6509830169) (lf 8412535038512355262492) (lf 6509830169) (lf 6509830169)) (node (lf 55531042086981) (lf 954865383100809274) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805324288199) (lf 7010456383720266088468) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162479) (lf 8781587032269226901566) (lf 3162479) (lf 3162479)))) (node (node (node (lf 139275) (lf 981883680853491723) (lf 139275) (lf 139275)) (node (lf 57727112224777) (lf 8634103139577201721384) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448519) (lf 8634112179761805312100) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488242360368) (lf 7305631313796454940698) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980732527781374738436) (lf 126452897726560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 94565516967980) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068487) (lf 7305793433487435923464) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162391) (lf 8560172043696106668064) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868947) (lf 837753101091291160) (lf 120409073868947) (lf 120409073868947)) (node (lf 135252212596902) (lf 7822257256844736544822) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401457250336) (lf 7010510422517748121612) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342663) (lf 7674638261661448142890) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 1026906483659112476) (lf 11476967587) (lf 11476967587)) (node (lf 117661570228358) (lf 117654187327560) (lf 117661570228358) (lf 117661570228358)) (node (lf 62129454243941) (lf 6494019607249497178132) (lf 62129454243941) (lf 62129454243941)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 872488965) (lf 1035911484024225803) (lf 8560262142076933308496) (lf 872488965)) (node (lf 99517413531813) (lf 7822230227550390878248) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 1026932872743518284) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411962059) (lf 792721498568917014) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1695903) (lf 981886979388424203) (lf 1695903) (lf 1695903)) (node (lf 1044931881915957384) (lf 7896026213243641315372) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912791199888) (lf 999873890375352328) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023655) (lf 7969849208440028119066) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546404981246148614) (lf 6346436649659320827928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 8633913994989921583156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441764505) (lf 666609712141336588) (lf 119311441764505) (lf 119311441764505)) (node (lf 3244321) (lf 8560036937906308562980) (lf 3244321) (lf 3244321))) (node (node (lf 720662262378037388) (lf 981868289167409176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 104466155389082) (lf 7896161326730020814902) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778560549) (lf 7453340366678639755276) (lf 6778560549) (lf 6778560549)) (node (lf 3277145) (lf 7969849220534656024624) (lf 3277145) (lf 3277145)))) (node (node (node (lf 40133852209157) (lf 774711497837576203) (lf 40133852209157) (lf 40133852209157)) (node (lf 127004935774371) (lf 8486322021404397453352) (lf 127004935774371) (lf 127004935774371)) (node (lf 128656686547147) (lf 8634112170965712289876) (lf 128656686547147) (lf 128656686547147)) (node (lf 827469) (lf 882802288551657494) (lf 827469) (lf 827469))) (node (node (lf 11879456909) (lf 9060614216) (lf 11879456909) (lf 11879456909)) (node (lf 1053937981860438178) (lf 94565516771372) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1744981) (lf 6125057697579801018376) (lf 1744981) (lf 1744981)) (node (lf 210014103650366) (lf 7305649331493499338784) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1677893641) (lf 7527046284777389129752) (lf 1677893641) (lf 1677893641)) (node (lf 12550856883) (lf 954862083492184116) (lf 12550856883) (lf 12550856883)) (node (lf 122060489179290) (lf 765688905285681164) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178801) (lf 8560262117887677497380) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 756690506821730332) (lf 10805829787) (lf 10805829787)) (node (lf 516145) (lf 981884781841825846) (lf 516145) (lf 516145)) (node (lf 61029808136231) (lf 8191291194421656813580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309923) (lf 7674728344649111994430) (lf 3309923) (lf 3309923)))) (node (node (node (lf 614411) (lf 918828887084204043) (lf 614411) (lf 614411)) (node (lf 57727112241189) (lf 8486457129393218813992) (lf 57727112241189) (lf 57727112241189)) (node (lf 1695823) (lf 1053959968065929302) (lf 1695823) (lf 1695823)) (node (lf 131407344681134) (lf 1044943972181000214) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14161191059) (lf 117654187327499) (lf 14161191059) (lf 14161191059)) (node (lf 96768634470540) (lf 963864884700430380) (lf 96768634470540) (lf 96768634470540)) (node (lf 48934106488855) (lf 7969759126551875895304) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 8781442900588476366880) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 8633886957998994522136) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405351) (lf 1026919677798645812) (lf 3691405351) (lf 3691405351)) (node (lf 122610177982670) (lf 8781343810401557757964) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522875) (lf 8191246172719034187814) (lf 3522875) (lf 3522875))) (node (node (lf 725166411895472272) (lf 981870486714122268) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15302492357) (lf 1026922977138868282) (lf 15302492357) (lf 15302492357)) (node (lf 127008828350631) (lf 6493974571253223391252) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342703) (lf 8560289153779092930622) (lf 3342703) (lf 3342703)))) (node (node (node (lf 253963) (lf 98963563118603) (lf 253963) (lf 253963)) (node (lf 7046766601) (lf 1053934679298490408) (lf 7046766601) (lf 7046766601)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 7969741122048971030554) (lf 811091) (lf 811091))) (node (node (lf 99516339626131) (lf 1035953267681312868) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 8634112148975479734316) (lf 12819243183) (lf 12819243183)) (node (lf 1108004270019068102) (lf 8191237149027105013768) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3293463) (lf 7969885240535582031904) (lf 3293463) (lf 3293463))) (node (node (lf 981886983818403986) (lf 1026904284635660312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 450585) (lf 8412553067204515938358) (lf 450585) (lf 450585)) (node (lf 6913040483) (lf 6494019602851450667020) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 7674701312056231444522) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 1035913683719208988) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 119853210615880) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454227529) (lf 7305703368091958116372) (lf 62129454227529) (lf 62129454227529)) (node (lf 3441023) (lf 8781623064364780814404) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p35598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c56e47818ec21e02381c7f30e051b9605a805f227615c488386e4a347034c093811aa343071c8cb4055806e01528cfc0db003946760fa82288e6f1cdc15446eb8186443a046c6eb011944ee230913aa33703348ccc4770145465e066919388f2028a4e9c3ab13a51bee14a80548dd300bc046802f0dca1ba43f987ef0da21bec0229193023546563368496a327095c1ae824ca323017489e518f8eda1b42365c02f00be1b2c8bb518d8e0a1dba8b7c3cb22dd1c9e393808ca1ef0bbc87b518b819a461a8c4c76f0eff1fd43bf518785f6028a8c2c02f011a1b943f986d1009200148b5511d811a447408e4771811a1b9437487f30fde1b443b88047000e0faa8c1c03905fa028a8bfc1b500b645fa8c0c36b0e5d45fe06b917d86d644f28bdc095065945de230802f079645da8bcc02f22ef102c1f65173a2e602328bac783092d45ce37486d500911bbe377808ca2e300bc096811ca2df186c21946c7805e1b1a8b6c6e5011945ae87d8234a2d304cc39747e98fee1fa43424a2f875228ba8b3c02f04ba008c0225125825a02bc13182e90e5d44162b784988e5f00bc89287af0e5e08cc00780052209449601786d90dfe4492393c7270471459616383248e771ebc39d5163814212828b0c22b22bf07dc16f47778ec21dda8aec2d720b707dc11346e78dce0232379c08d0932416c37240f58de603d28adc1f5044d0a961c582a4a2b312bc2a3852ca1db00e48765157838a455617f83b8a2a7017415251518ffa1d5e3fb875693db00dc062805485b302fc16c8070931f263c07580ef13d9263e4c780f11235453e17e824c80a3024404b8050a1db0bf4876514d8ffa1e963fb87a4a297447c39c46ed8dda02323c6c79d0f76200a3aac7f70f191b3e3678754a2931a642a586bca28f07141de4053806e014a8a2c335075a0e3a88ac0bd22291bce37987f50da5450e23d80a2a283121c2b25109812201c239bc08d22121cda39ac7f30e6944fe0f985bf04751cae3f7872a8dab1fbc36a513d8062023488e8122a27702e404651398ff61d5289bc0cb03cd44b604f83bc8e831cdc3a0831e8dbf1fd436f50f5a1ea0c7a88dc05d006607cc89682a70e52445e3fa87368e4f446c39546cd806644b2365c777011a1b3437746c38e4e1cbc36186cb0da21dd488b51358dd20232363c08d0dca1ba436186c70da21dc488bd117009144ce04683ed0dd244c63f78770a25f1cbc3d78774a25b07cc11a4053824a014a895c3cb09ca0fca894c13321e5449e01880b104f204cc04686e50dd21b0c36386d10df64496022800302351d063fa8740a24711d40515121a23a023288cd1190119447e3f786faa23b1bec88dc7ef0dd14466375908902351d163658744a22f001c1f65115833a01c237bc7f30ded444e0188023015e04b4879c045011a43cc36847098fb61c22880d1010e4d44460d9811aa21f00dc029510d8fe61c9a885c03700a11c163fa87048edb1fcc3b651098fea1b9a883c6c30e371c6c0ec46fd8dfa1f6c396510582360114881c6f722031fcc36850ff8d961cba87ec30906ed43ee397808d0d961bb287cc305058143de0f98232a1eb023439f90f38fe61b92878c093077943be01c830921db07d41264057806e015a875c039061207d412743b7890615a21dac3b7013a0ed2874c1ff04021a4a873c1d10ae94396035845ca1c7057c0c750e183ba069a3a5c7f70e95437e08290daa1bb1a741f384e6a1b70cdc1ac50d983920ee486bc0a10acd43561a0801ca1a70e0454750d1a18a15d23b1d08100391b3e3678762a19f0c6c57e50cd8d361af2865c10521930ce41ac50c78ae643163c687f70f69430e258851f2183041c26950bf867204241ac50bd8a1a0f9c806478f8fe21e3a85dc0e10d2542e63d487bb0eb942de3c587a38ff61e8a85ac4e70f161e5e3fd8796a1670e741cf8345057d165600d8594a1630c1415e50af86060afa856c3db08ad1fe621c845689471fe43fd87e08937126c04a84a2a1571424854c4a70985429e0fc81f7074142961ce83a103ee428e18282bea14313d4072509f806e03141478050a13b00dc1498056a13711f42215099a13234442048d04a133424468a840d1a05425e18f90958e4e1fcc39f5093812202542b25091883e101c684508f80760fe435283f6a11b00dc061814900a5422e3b990898fb61bf2843c03b08fa175e1fc85cd0bae1a4a842c33906ad420e04d801ca10307e40fd869289f71a9427d907f807611f41fc507d807611f41fb507b88fe110a83cc6a10abd41a601b80cb20d141de24380a2a0eb037c25e50738d0e1a3427e507183861582837c69f0d6541b62a48576a0d7030c01b9069829e014a0f4c08f012e07920f1c1e90122078a833c4790941419604e81e4a0c7184c34f8692a0c300dc062828f00a9417e01b829300a94176064832aa0b71fcc3c1505981f6086400e50578602198282ac47d08791406280868909f5414e23c84a101221592828c4770ac700ec1fc455f8ac6027c2af504f88ee1282826c037018e0152825c1c308f21592824c037018e014a823c44f08ea10f2822c47707ed410e25c869106ae410610e801ca07f0c1c160503d83fa0af23e0c7f70f8140ee2f2902ea073037c07181a0a06f1fec3fc503581c605ea819c4b5003940c619a83a7071940be0fe830304a9) (ReplayFast.packedGroup 6 0x17c02c8db708aa405494cc49512154a5e45c901b07b94a560608074a5271a3c2d8501ba51e23bc02f805909ae134c258853111c61e942a987b5252623e42af85732036370c247845311954a4e28688f8a52315242ba528f8966134a43dc35b10f54a3631c890aa51701bc944c17103494a1e3548502a50b0cdc93b52838d1a4a061ee85aaa4ff12c4269527d82e249ee21c8540a4f30f6c2d852778d520dd293ac2b3074149be31d863124dd49ce0368458a4e3162c313526f919610e4483526d87520e42935c4390a7549a692f88ef094a12dc26288e324cf1d542a592658f6a15ca931c1710a7949862a4852e8a63016c02f84a5096614c4477525f80b6017c92384a90f4e1e3c262525d860a0ee292dc21f23f149662c6801ca4af03c40c95255a2721c3a929c2b30c5149462c585aca49f0acc1cd524d86720e6a925c1f7057d492602d805903a60642923c4a90a61451e1828397228d490e0198775226243fc89a800b04693a8602f846d0f75386e05e80a29c3338640d992429c33386c70c81bb1d41386e0dc81b5037a386a922c0cb03c9490e0db81b51c99490636f876ea47f02cc05380b11b2548f61e5841124770fb491cd18f009148de24181bf09ea14d42b052358386032c8c95233806213943f6908b0245018e01380310152018c3f392318dee1b72031c18b00c548be01280b104fa1074024522d8b1e189a915c025080a0fb4914d18f008d489e9138fab08363e92913c405081e3ea2912cdbb0b7e36b2911c55b244312dc29d521f8b1e197a90ec6690b6e194a90dc36502354866070833902f147f606291fca42f06e41b5811aa42b16a41ef521381b606fc0cb8178a42308bc114833b06b1483e056802b089a019a906c41f0c11482e0bc817d01c614ea3a0c2c903de1d02904c6d10091424617781f307160dac84852078382079a2f0c5930039176e2ed85e10d25481617f832a8e6f0174178838b0e6d480e8808234a40311ec33051ff83820ee28fec29500a9452e8a582a8a123424415451fb83da459c8808232a3f30cdc1ab51f7819a0cb28fac48307f91c6e37b871aa3e7162c2d551f186020ca28f7c38b036a05828f6c3b907760cfc1d051eb85fe07248cb5077839241da8f4c10f022a03741ab51e78cc2197c2c7862ca3cb031488751e38ba6158a38ec5b50ac507660ec80650dbe1c728f0c4cf07c1477e24391c4a3bb0ba42dc866b0ca541de18690768deb1bd437051db8b1e17ba8ecc6fd0471475e23c8566a3ab0d9c88851d386660e328e8c44d00c9473e2b881d8802b422400a51cd89e20fda8e4c7bb0dde1b443bb91c8a397420411451c98092001c1f5509785d216e433590970469471e2728122a2eb1eec8ba51c5861a19828e1c215003947068538226a37f0d741d951bd8c5a162c2c9822ca37713648dcc5b507f946de840822ca36b12142b15091a1221ce28d1c3c907d9466e186917f890a028a3a0c2e70e820a9a8bcc30d077145c687b86fd222145be3ce86f0a2db02ec02a516b81ae06ac37086dd223e1c0c08d816106ba0e241d9513f8b520f82895c35d077544968818044a23701148819110a2270c341dd510581860524885509981961272848c72b21ed0de6096911086e30dc434583788dd300e43744555837a15523fdc03322d51c9e01987268baf00ec2eb46cb88d21b2a361c0350d851fde0d6911289f713ec27e42a580ba0a923fac46522091fce02f916e8fe30bd48bf47ef806a44fa3f6c46b22551fae2fa90988fcf06b48d146fb80761bea3f1c03b23351f7e0d691708fbb06b489247db88c645e23ebc2ef22351f562109090809300bc0244045805e0112025c02f0095011e0178046809b00bc026416180b60582119c0330465019e02c8066854f0174153416380b6058a0b2c05b02c90fbe01a83ee87db00d41f6406380b2018a218c05f08610fae01a83ea87e700d41f943f1806a0fc211bc033046d08ee019823a846b00cc11a4239806608e2091c03102450476018811c823f00c408f41218062048208dc031023510be02f842e80cb016403242a980ba0aa2219c05f08651f263f887c88f371fc43cd47118fee1c42362c7ef0d891f3e3f787ce8e471fbc39146f58fde1bd23ddc7f322d91b063f986c08efb1fcc3eb47678fe61df206cc76701b11d7e3b3875e8e9f1d9c3a747198ece1c623dcc7bb0f711ea63dd87a88f3b1eec3ce47938f761e4a38bc7bb0e2d1f4e3f187d48f971f8c3e547c38fc61f0a364c7fb0d911f1e3fd87c68ec31d843ef47b18ec21f4a3d7c7610f611e863b087a08f131d843c445878f5e161a3e8c7af0fb91efe3d787d08e4b1ebc39247ad8fb61eb23cfc7db0f3d1d4e3ed87528ed71fd43b547218fea1c82342c7ed0d091bc63f586848d931f9c34245878f7e161a06cc6f101b1005636480148d8b1b1400a46c18d82005287bc03321ed444606b80312221453e01c914ea08b00ec82251b3818e413a8d8c0cb20cd40ee01c903a849b00e4126425580720952128c03904a1093e01c824e84a700e412943fb80760fea1fbc03b07ed46be063905ea05f00e481751ad8176443a8d5c58b0c5946a601d848309e20fda1fcc01707f115562a98555227907860e181e087fb00ec1fe516984c645a28d3c5650ace469625b8540a2d302c48b4513b8366441e1b3872e95bb)) (q (ReplayFast.packedGroup 6 0x22149a24dab9b561eca442c5210a4614149a0921f269222144495349a682025c04d85210ace026401c83bb268f0eac978521f8136026401d80390d3e17bc90f85f09cbb00ec01c8e5d06ce3d7a9a2d3411022206c28283ab219a4d0e40187b90ae54d0604c809700724cfe1b886a306ee0cfc1dc533d83ae223299dc8af03ae205299cc2d306494a4e112929306ad4cde01c9335866e0dda997c037265e326c0978cb6a65f050c0998e26910b220c4468887265e2212999c03b00724cc62c485ee99d7099c675516f8d3a45bc86e532f894e43742b9932d8f2e1eca995c6d70ee6102c1f58007008d4ca631186250bd14c9e17487faa20f04cc88346c38d8608d2992c68d0d22081a991c0e101ba0682990c33f07394c7e1e4840107d54c760f6931b85ee08d298cc5d925894c5e32a858f0bd14c56229843c8a6b14d40c05313a1d20932988c52902c94c3e0d980d702454c3601881bb0dd94c2e05e819900e14c260dc80d30252486a974c08f00391cf6177823a863b06e40914319886a488a189c05f0c3607cc18987fb046a1f5c39883190ec2194a189c313054e1cf488b87610dce0c743294313862a0c4c9748652a60f05741c74def9bde4c1c48c80ef13d14c1e07580f1131937be4ad89cf01da2d026e6cdef1be2137c6e653058072028a981c4b126031aa434952ff896e14ec83f8502a5fb070494652fb8872116a97cc43708b14bde2a4852aa5eb01bc16f5203a4060122979c3671ead4bc672683671ea54bbe378879309854bb632286baa5d71a3c1ab52e98fa21bb2793c2cd059236326b8cd7105963c9a973c4a909891d3e3a78794a5c3007c02245cb8b961a4a91ec4692479375e6eb92e11bc206246b24dd79bae39d207ac0a701ea0112972c5490a594b8e0c581851ab1375e6eb818b1aa54b860c281871a594b7e0c48d6ca5bb0c0c0fe824ea5b7440c08d52d985fa07d4141824ea5af19e433f84e6a5ab12c4969c4fd09fe4b462418562a59f12c427e84ff0906175a966c203040a1a4a965c693040a0e82964c7a50f6a15d2963c05d05ce1bb2962c1f5050e093a8c4c46907960fcc8c48432a58700cc0f686c0a58311b41e585bf07e54afe06b911ca57b207c22152bb80be11ac3dd52b985ea06f489a420f84ba07b41074135826a048295bc1c5072e05e295ac6970d754ace06492b18382028a957c0c9255b070c05152ab890a0ff2954c2fb05a64a960fb82bc99d34a9467482671e914a9e061910aa54b09ec130827919b1111e22584471a5d48a691483eaa54734dc09a8d1ea5434534296529f8076140294dc0cb017a34d294cce5f1cc216e4719523988c6102c91c83f08e83186c3a052978bca0952946c305014549be314909aa4d3034c06b8d20a4bf03840c0511d80624472890c0950126197a80dc2e703de0b24153501588e216dc1f64fb1812a01527c7c4f123e93a1e0d6912102410cbe1cb90b0864f0cbc04983269b7b01bc0d34daba06e1ae2485c3651c69241e25385070989235625388d49203152c8a488f98aea238e3dc880291ab141c8a484c511731e3c3ff48a38756433241cc10506b1207e25b853c8e27036c0bc45318c8e1aea1aac90111aa0d5447c853110724924282853110721c4c38c878f0f361ef448381d1103e148445c88e30a96129c85588a30ae5241e38c87bd0a0a15ec94c88b8920314c441c805b00b20d54282851d0a4623e4471881f0a960744873819111df1c443da45318a620d523acc68d0b5514c6298875911dd228e282869909ce0ffc45c47598eb223e243dc33f06e91d66282805b00be152493087a70f4a1e3c3cd87b50aea15cc0eb881f0a46148446a88b911c612a4855869907fe139a298c90b0a6218e44804531921614c4073875910f6228a3acc8f900b601741d483910eb21d7c3c788050c62452448388e30b160d5428286b10a3a16ac46a83cd098d21ee0b8890b0a62016c02f805910f649bc6ab48cb860a0eea434c51d251d20262be86268a63242c404805b00ba18f429888f910d206940d3817102de073445183a907221d7c3ab88050eca45241e388e3061e1a8425b876305c514c631e886900de14c243dc19b1b56016c02f805d10f610e42a0853f1d0e1a34313830710ab121c33045318c76232a1aac8b910aa039c7c788f91216125429888d50a2649a492f88ef1b7a1ed43aa84c5098e18c425383d507a2241c47189011196162c35085b10b5610e4349861108b646ac1aa915c9b7b23e429888d510aa039c45c851324be23bc485849524d201642bd857303a615142a588390a7a14ec471819b0d4236f427c84750ac514c645c88f9121612547c784d1096612c429888ef11c61e942a4850d24c93e3e43d8f8f11aa0f6c94689009f2301bc1714f8f90f6215407388b911f2144c92f901511de10e46d5c9070c62242a43dc8cb0c76242a42ad2971172406c46a88f92536144c02f805d1b560f541e88901119621ec7c7845b05ae0b542d98fb11216184418d885490f722e480d88d511f2144c94d8dab25320f44465805910f6117423a84a10196069c6b681d3107121ee0378451107201747c88e0f05ae03c443d4dab9172406c46a88f90a26017c02c8fef1b56242c24a8ff3253b114424d529b90d218f448552979172406c46a88f90a26016494b901508a6113c94c8dbca02b) (ReplayFast.packedGroup 6 0x4fd60fb85b0a7e70f5485553f187ee17ca9bdc50701e2074c9bd8906a7df144c2838bfaa7db0ddc1dd53eb8c1a0cb29f4c37b179d4f9e1bd8bcaa7cb192495a53e3837e028a743c0311d0d4f8628286b2a7bf0e0452e53dd985214345f653db8a1a30b29ecc5130a0e2c9a477c1d71225063e0e9857b11de063a9ebc1fd06060b129eacddf077e37829e9c09301220b1400d817892f7144c283897aa7a30dec5d550bd8c9a42f2707cde91c1e15bc70a53cf8c9a2dba9e6c3070cbd4f2e9e58b690c622daa9e5c6390c662dc29abc1bf03c91cde0da8736a277099c89d41d981520762995c69726ad441e059932a9e4f099c8834d719e4e35c295cc033257148e60599238a793147c96a5233837648ca90ec4712439425e1329096a2d30ba48b446cb81661b2a9a7c48b269d019e0148066a67b104499e5311836e4c42107c023041d474605691d0a5670bfc95953c78386159a90dc1b924350a9617882a48feb02dc3fa47f388d21fca3f7c2f30fdd1fb601a87eca2b70a148ad5361829e4a9a9aec1c726b9009e0139360a52f0c2c94b53c58392444a922c1c324891f9e01887e68df7031437d4535838e14d26eac5cf1ba9399628e8e64a07b0c0c81e53c387be13429e0c2bf014210fa9dfc5bf0d854ef60b8853ea77705c49dcc53d0d220e829dbc487060e028a9dac4930ae54ece0b8938ca7630cfc1b953af85fa094a3b8c7710002003491453ad83ea09429d5c367273948ee91d8236a7531a3c2f753a781621b0a9d2c36711054e8e8818046a7431a441bb539f86720e72876c28321d91b0e91d86c2a73b07b412d82328e7b07cc39e52df8eaa131273dce7b25be18ec31c8c1ca5bf39ec63d863f184539ee31886350c66307a6adcad90c7a310a644cd5b25be39ea0a0c14119114e6e9cd86a90d4e47d29cdc4830d260fdc2b185df27314d3e2059366a6931a9c2c485e88fd74d243f54d1987420b4c85247d5a69234543ea8d1893c72cb45f680f113c54d269a79348a7331aa41bb43b789ea0eda29ac0e30a694e5e37e8120a72b10342dd82370e5a1cc48448777024202241f85393817601ca9c8c29105a616a49c7c1f704514e36259853ca717071c38953898d264e1e2c8801ca70b174c8da50af83fa42ba9b1c0e30a72060278dcf1b04c64d8a9c1c143015e01129aec47f0a6e159232dc1f504a9196632c80a10cb54c6e15982dc9bab1a1c346828b21d20bf412746f385d602e433a86f2991f323c0998dd48e4716fc98d46e18dc21c8c1084e55a6ba10142058e54a7030ffc689537f833201ca9bec4a909854dee3aa87b50af5076601381d8a64f07b4993537987ce23da9bbc5270ac14dd60d680b522394dce1ae9146a6e313643ef536f897a1a4a6adc18b030a356a9b6c1bb26d7139408e536987aa14247f25367a6ce105c20e9006a6cf3f8c2118fe8a6cb06e42f8536384ba3ca29b0c18b015201920ecc18b03b103de01380a901ed4d7e2d5868d09a94d7601b8c9707fe326a99ec40926794d6e1b587dc80cf0b4403353598b1216aa9abc6490b854d5601d868d0d0e140a9a9c64907564ad29a8c0b104c60ba43dd911d0da2000c022534f881e102c208901ea69b07cc3fd46cd85de1b328fdc25d23f54b5635492d4a69700441f9532784b24c9a96bd2d70b854d269a484210846402a9a4d003084a401a99ec40319f54cee26c8566a66f16242d652f18d1a1a1c27f51818efe1ca22f8c2f5230117b62f886870bd94afe0d68d1e81ef062c07b4d559aaa39dc0c48d669aab062c0c28d54a4571bdc08d4c9f8872189a456c36b05ea3a1a442c06f08b91bd60d992be81ef019437a80f6902f327c446481586a216820f4c1e90d6207a42828885102a04949a092f1102e22bc99d85750f6640dc4514817812e023c09281e7115a205c097922aa5e3025c047812503ce220c99e88ad102d48ee0098005247548ae01d80371942102464c48ad8076108c2058e5f025a3c0a40bc03b006e32f42048cb2902b221440a88ad03d2026c04b85670a42205a40ac1e90136026404b803926820eec4418815075614842b392f09cbb129c86e4c9f892a225a456c03b006e22ac80784231a0d22ae20584091a39205e40d8495104507a60f48885007600e401b93491a2e39a47b3900906ce102c9a0888283d3221440b803b006e4d240ac81570a024d2c9a081e9115a041c64f8421115522b644388ad080e397240cc6a3266d205e40b86a110313d161e4922a9e373c6c1378f449ccb1a84732534ba696141c28988aca69722bc28488dca68b0c6c44b48d384b209746734817902e206473288d2902f206c40c88151cca144c40b533f8136025c01d8567268a159240cc819267e237428c88aca67f143c28888ae9033206c40a850d1031399601d8cd7896213fa469c8d30a2e145445748d391a614644554c9f807600dc68b8c9f09be341a442c8850132025c01d8039006e4d242808e651a2e327c66b8d0706ce137c99f88869ccb22149a4803b0a02026c04784a1203a3994802840f09be22b29a4c09b012e00ec2b385650d424d1625b84fea02304dc6484f6f825e3222645cc910252322a6e5c143027e04cc6e54f6d84761bf40914885910a049404d8097011e079c250932e9ebf40447b68f5f0b6e3dba808d345201e16e480853458b7616fc81648858d62))) (q (q (ReplayFast.packedGroup 6 0x51f2a18c6ab0d6218443ac94ed29d650c434894e8a8630e84851830500360eeca1894df2a0b0704a52548d8d564fe430594ab0eb251f40ae9504a8fb356c63486310c6e4b942a48b010f52523215ac1710eb20cfc15a53f98c224fe4a3e550791462f44a0b8bccaa0b0cfc1d090af06ed4fe631e93f8aa0742941ee85aeaa03025c04c83bb29d553fe18b831b141d53f617d839aa9f7184430586b1064e19647dd54f988fe10fa15ac2b507414f060b893c10a7d53de25b94aea8eb122c2a285728d831b043b483d8981f10542b94ad9981e190c31a8ad8981f303c31b8ac0950b2a14a3a53f5895214b215ad0a3056a0f749fa4aeda9da42942d64ac595da18d431b8ac4a5cb12a49724acd959a18d431b8ac6a9eb1634a6b50a7a9da16b485394d6a9cf183499994e70b59356e6ad86310c6e2b6aa79c6a50bde17ac84d83f523cd53c682d822729df0d141cd535582da05a40b8858d21064d54a6b54ed8d1e1634851533f8d264cfca3554eb873a0e7c1a294caa9d31a4c1c9946b012e02648f654df8222537aa73c21729ad520ea4193bca9cb11fc2b354e3a84a532a788d01f1e2215bc81354dba9c6535c00b84bd29b5538e00d84bd298d538600c8207056a028aa6dd4c7288a420c01c803b0132197c2f954cba9c2535aa56c3f70bd950be047809b285e128422b4759a95a1d62591c493092a2c8a8acd1590a8e4992297c57327fa14ba3acc75909664ecc0b88541216611fca6554598672042c1ac519fa33e253c2878b26a33f146428689548eb31d6458150ad8a9615245a44759a33e1d64856845b29b601ac26884a10d62026ca2c85aaa6ab15949aa54e181320afaa6fd4d1073a53760e081a0a9b71a343489279214a066ca2954d9a8d60e72a6bd46b003a05b48514fd3a9ae3f4c2b88eeaa9af15b42b58ee6a9ab15bc7d954d39dd23f442b78fd8a9a306840d280bd03cd514ea29845aa99f116c06084a0a99b0bec15f54cba97e159aa64c3db087d531e1a2858d0d2552b61ed8b03960618d431b8631159d31a6a568c690c6e2bbaa56c6312959305e30586b295db2bb43218c16a95752f4a5554598d1a1634a2c84d4a98b1a8ca61c5230d65530623d84a08eb3135c26a86b10eb152fe258851d09a152be2f785eb28c712141fb50b3813a0724859519f87b6467c2d586b128c6134426b845d033652ba8cfc68d233d52f631b863115ed52ee1bd8bc4a973148c83754b786f60e0c4b649a38706268aa5ac5212967183c83754b18c221acaa01c4a92805434628390d0a7834eeca4193c0a95f1a3434890a50b61511600e83452711439e2a590e698470f6ca224acd959a31d2581cb03159b18ec31e8acc9607308c3218b02a95b18f4576542d896250b2a55cc750c7a2bd257dd4ab0c7a18e457d54ab98f61904581519f87b61354a17868f0b1a467c85154a99fea40142028d12a8931524a2454a787564522a52c05502b150b628e942ca9471a9c2c88692a94302fc03850a38742428c1ce4419883e10642068fe2a93f154c626549d8d1e0e6aa4dc4b3278552662c682170b59525e3528692a92b0cfca49c6a30d254fd615f858d27e9524628983d509855236401948ca91f0f042ba548d8c9a1a5c35c53b1848a4ec2a45c4e51a7152263df8774a90f152c35c5485a4b216b24c6c3831319501e3dc879d0f261a64253854b280d520ea38843502e24eec29e868d0d2242941ce85b1060a114c15f81a32862006497e5481867e51fe3538376a86301ac0d19431034951f61c08a148d071a0c1a9547b8d5213f2a3cc3a507354fb60e981cf12b12a1631b863515094f069e090af087e05c4050809f210614f485982030d124fb260ecc1d0c6651e29d8c6a72761307660e86410c7e2b3260ecafb0c863072a3cc6370c6a2b22a3bc6890a794f0600d93c0a8eb2a4c3218b36a8e70c3c1e3539385424e4c1715471897605dc29e50d18a964344483546f88fa10faa36c39b28d70d141a3801c97430eac5d04c458952129c6225469873607140bd54679aa6357c35b8d5ca8cb038c8418442a8c7113c23a84d10966110aa30c4750941517e34f85f2a8bb074c0e789a0a8b740cc269945982020072a2bc16d034951564019148a8a7110c23a845ca8a303f400e544f813e0eeaa26d19f09a5512e04a8442a893152c62252c983a64b22a23d10f053d511626884d50a46036c086544385f60b12a13c01b284d510604f8442a87f0c14a1ec1c5077149963d29264a877006c0c05439874a1af2a1bc48b110950d634d83ab0d7550ce0ed80a2a8630774088542f8136110aa16c6a109f150ae85c9246a85312042215427858a02842215425840a07dc2d654238d1a1a1c27c542187562c5a341c6830989507e06584a0a83b120432f541b8c161624a0954198c2208842d953598c164d62a0bc6970c921ae261fcc3f1885505614f82d30539504e34f85e8a82308ac1714c3f8c9230faa07c38106f6290aa06c2f51e4d502e323864d18e55026323864d188130962a4854b184925ee28a897aa79f191c9e752f789524bdaa03c4c309ce0ffc2b95405803a0d1c3f5c4b90d251f563f587d4a16f12a485b9246a8074bdc85bd0b70985313e2a98c4ea80312e494353ff86f62f029fec7a30f654fee1c08a78a7f30e0453f461d813a079a2c0c5810c9a18729fbc3a917b1) (ReplayFast.packedGroup 6 0x550e18282c4aa83186c153553f82161354a9ec69106b1386e2c58e1aaa77546c820535581224d52a9cd39924ee54de184824ea9cb53942a0553582ce0392a99c4e50de954c619b9300aa5f0e2c492513b826644eaa96c4b901c954ae25d816f158a14ec29e843f02de420aa94c0a30aba05ac29e552782da0392a8ed0412a2e5472a92c6a72a261a4a5b9c3a916e528be1d58a2eaa47544c93b4f819f3e3cbc1648f80aa430724280551f812602441dc551d81fe0d62a8dc6a90fd54bae97585acaa3303fc00e505b8b1618b482d85acaa2f0cec19e801caa270d04a895515813e158a70dce1b0c51544e1a1801caa230c2c127431385ee0c4aa87c1990336056a9a8c03326a154360eb9151891e15ea1c8c3a90d7a45441c8550b82d6076c0d053d98d5212e41a186928f4f4f643d38b3aaa1312bc2a990dcaa0f158c280550380de1162a80c10506b553ee348837296f30ea41d58b7893370efc1e08ed893270ea41c6497b9326266c2a989948f1f25ec3c754f5a9ea0efc1e28eeaa9eb3e841e08eda8ee300d43b846bf87520e348a886be99d333a413f827b04d23332a79caed14320dfc49054f181ba037c34954d1812a027c0f354338c161a7c2f753eb83ba50ca9dcc1a302960692999c1c3038e068a991c49529b5386e2c593eb0b5a086c11085ab0c5a1204a7893b929a2162c34f865726661a4c00e80dd264603840d2853d0386386aa68c58b0c5a4fac2d585ad0442086ca7893b90902198404c809d003a05bc29e85670d421a4c06e8c2529a153c6240843d262a4bd4180832d011e032400e8dbd01b6068a9f5c58b0c5a12049f585a926b2162c31684810cc2086c2c5862d0902026404e830129e20074358816f09761aac29e938509fe159aa78d2f50b1610f431654ed87524f92a73c48f29cd53ae04b83b906e1538e25d853ca7d70b842d682dd00d20c049f59056a773120434484bb003a02649998660a3db162c159862929c605c49dc839f061a07248f654e3a9c6162c15994e98c5218b4240843ca9cf0f442898ff2a9c7162c159862900de4bd417083010442086c196808f019200740b681a2a9bf10fc9de47598eb22ceaa6bc6a50bd5532e11e9324a91b024c04883baa90712a42538c4aa8cb0bfc1dd542f8d4e17aa9f0d1c306ad4f0634c878d0d714d5604a8568a597164411f85eea5431a6408c88a30f1b1e3427451c1817219b417690f487af0f5c1ea8be6a2ff0e0453750b389161162853c699095e154c95086bca14b0e0c4d24dab8a4a1aca634cbc506f62d92616c51d24fd23e647c86bc984b148435942b5856a2bea4c6c98d16812676612899c95f72bec31886370c662bf2612c38316ad303e6d5857497d315242a58c4a95bb152456e4be5820e2ca629184d2932715242a5899295db0e0c1bd838112452b6696590a2959b0e0c4d54a85807645fa4c4c37b173525e60eb89448eb30dec5cf42b5856a1d646ad47a78a1a2c923c7c98917d2143c4bc42b595da0ad43c787a68a5f14bc5fb850b12f90ad657682b50f1e2a4c31e8b70885702542b342b5885605c457687590f1e0ad4a41854503d2429c30586b10c22196454291c10a264f3ca7d8f4104da18dc50042b58f1e10ac0b88759278242cc15a88cb0d222b16a7c85408f1f10ac0b8878e9563145c595449f813e127a2d2c3cd08ad10ae215860b0c222bb43ac85a50d621e9c6ad83270cb22ac45948b5b15162d7428993cf062e3eea558c3270cb215245588a93165e2dc45b68513062e19247dd4ab1864e19649e78a850a263eec81490532042125454a831114592a1631b8a828b4b10ac19c8b030d560d5c1ac85a5043a16a4852819b0d26519422d478f86724294842442b95da1e3c21587a7a97a2d8a215c7591ab610aca17878f079a31a425487a70a26130c3c587a30a924b940f4815d214d1e9e5768a830c6e2cba3c7d4e3067249341d081c502da421410e8c25208110ae566875915b22b145768a8508561d64558833921964d549f0855f0a4a0574289854925ca409c3d387a50f1e1ed4607937c95632ac431b8be4885710ac2228acc8a5f142428b8994885711143ac8aed29ae4d5419c93e102ba432ca6f948d29d2123c4c4852f22b210ac616535586721d649f0816902da4d54a738019184b2064a65452f9312309429749898a1a14644c454e997e218c45f9548da9be523431a86431579539e1ee90410b5d532e00e94cb01320eec926548d8a925232a6fc4451589536e28992672155535e2228a8495db0d2c576548d87a2123c289947da18e4df285ec54b282d2bb63ac90bd15da05c49e0854503d2429a9fcc3cd26f92bb685e93f915d950c61bd8bbea7c353b4a81533f8c8e50d2576d33f217a52ac576875928fa4f82576d33f217a52ac3ac833f28fa2bb2a17d42f29ea16aa99fd0bd29564cfc9fcd3f90d3e4ccc2c490a70b5a05a4a7394d729e207d488985eaa7f31a7c3ac93330b1216b4a6d94e729c6535ca7881f5075e53ca99fd33f0eb24f840ae8d5b18d21524972914d2a0d4f86a8090a6a67f0cfc576815d0d461d646ad8c690a924b940f487a729ea1e3c2d583cd27c24df285ecb0327f2182c32c94ab0eb21ac4355943102e2520ca76933f096e47d43188637157e2b9485e8b0091970e84465839ca8634fe430594ab0eb25234a18947d82ba)) (q (ReplayFast.packedGroup 6 0x4c42641cc8319820b4466e564185aa0bfc1d081c5014558fe0838dbcac7b00740bb94d8a357162c159834724a646ac1d0848102ee10f2b1dc2b326360b8405f8072ac73163410d9278ac47588c8425637a2da0542b1ac30d0c5158ce24091c4ac632d4c24a8b26ac5f14dc838562da30617aa8e7c1ed04ba08da38fd11f01e21c7c8e7562b83da0ba411a5629a31e012a3b4c76d0ed1304e31c863b1825589e05f81a6ac4b163c314562385660aec114561b86460b8a2f9c5f32c360db43495621861243bcb0fc24d03fe0d5ab0ec4f120f9586e1849312ac3314cc2215617a9e20072b0ac4b309a615049c5853aac270f9485a5611855e0e82799ccc7081e3ccab07c33b06ad583611085acac170f6c268559bab360072ad2c4872b494ef621c93bc9e4b071c7925609896e10f2b03ca0906362b6ab02c6a909fd1e3625386992292152c283878ca16b42a425390b4ac070d8cb00c2f5047153ee34494fa9d1f017402d8e8ea77f11c49df51db860e0b127a4c47707f93cb6796827b04ea09a478c4f2d9e5a096c1368f489e5b3cb41308f1e8dc31b846984ddd8cbe476c3304dd99a6e37740c38de88dc337940c38dd8805300a416886e100cd57a601195e8abff09f402655fd8046011aafdc30d0cbd05160978143028a3272afcc263245157de00d810cabeb53c408655f3a59a0af2af8c47f087957be293817aabdb16a411655eba23e486aaf4c26f00892ae631e863915713dbe09d81cd1b963dbaaf3c05d00b6353aaf2c5a7045927fe0c589fea12334b468f8d211a4e42446944cad86ce32b2a69c9590a9625524efc9e10a92277a8e7c0b7239d3f4e7e994d2abc7162430585acabc307f4181824cabbf031417e832cabbb030c0f355db8122443aaecc47d07f9575e92183ed2bab003400987fa8c9718f431b86528c1b1624306454f8c96153c35c55d38616094aae8c5470ae9573e34785acab9b090c051555baa2e007407d8358aa730cdcaad9538ab971a4434584fcab9340cc26848018f962002306c60d0b594e9e17493a6ab8f48d423b84f885730ae415582b4ab8b06fc0659122ab8706fc0bc519581724652ae0c19b02f545ce0179172ab7f43a412855bd8bb2158aaddc227219242c2adcc2852b6f07d412654eb818e00dc0e49192a6f3426c937858f07f94b0e23483cb07d54a7e16082bd040a189a8e3c1bb238d48c601392310fcd482631193cc9db73b6c76a84e51c3d39462c586288ef71d543bd488d8162012243ac58f24a507a60f4881910ea00e41bd888706ee1a4444648199ca22062457c0a7003e446a446c09900722234a4a94ea83d31a840f488190d4622bc2a5837b10e90e3e199838e9cab129c2734e518a9607a2656c3651e9d23de2028ff691bb00ec01c8e511c6216fc72448af8a96221a446c0392ae9213619986c89037008c9619208903320640f48545012e023c01c8037115e223442688dd253e148440d8133025e079c656488d903200ec01c8037192638cc20888f71c6d213640c81e90132025c01d803909ca4d04446836507763d3a40cd5b706ce2134adc881b0136023c25088af103200ec01b87d51caa148c29083e111ba50cc9bc484da682223404c809700760d8c1dd8e4890332064426809b011e00ec01b861111ee22bc2508e591932105c2108e531cb6148c1f048f79032213404d808f094222bc30788f70c2239541f383e11cca2372adcd34106fe2232adbd341111956d63aa90a8a867162401d8039286521e692982b3293920661c0837d10f2206444655118bca5442ad9d0db045545a61b39168aa8b049caa255b180de116aa14c6232851019e0558066a72b137c9ca48ad806622b288cc03122314b3e28f92ceab5f0c04195512f8b7e4b048978238aa8b06b4aa255ad882e009402352298e5a1b5c02280050469441e0969107081642243ef8011000648a237ac05b0de956ae2b988e30d7956a610f8356ab4f032c8a155a586024abaad1c1d30ae956862a490ccab3f027404f865eab3b088c975559baa26546aaccd47b0d2249daacbc6890d160392acac3db0b55564e0358458ab231a9c12294aeab1f02ec03a558da0d6069a4cdc99b1f3e0f14774558b87ba16caac4c68f0d0e0dd2ac3c5e30d25258e1d48962ab0b07241dc5583a3fe0542ac0d4d1034d55fe29d85412446071c051557d8d4e17baabdc0c7053d55e692e81c1038a068aabbc58d043616b2abac68f0d0e0dda30ec0930c3955ce0df8180aae3069cab7c1a301b60442ab6c16f01f20692ab5c58b250155a600e816d29b1559e19f9398aacb1a9c1248376aac7065cab0d39f2abf0704465555d844e556e0fa9398aab3151435e555387b6117233ec67d0d79549e26795268fd71a943f5543b8382547c0f34f71aaa63f02790d43b057935c66b88f711b020b4479050e1820a4382792c1c90739361e6c38f791b2a0b347954d879e4a0b241688d869e4b35d41658f24aaaf0eac1d48a96aaab0ea41c75301aa264c028d2d1a523ae14fa192c08f01320c92aa9cffb0d6e3ffaa7bc68929ed538e0b794e2a60312dc98054ada9ae52b2aa6c0a12a99554617d83010c51553e17d82bc893f024424f54d5a9aa3b62aa6c0950649474601591d0aa9707dc16141f983f2089a647cc8f027e04a464e55498036089aaa3c11d00121eeaaa2c0d30239) (q (ReplayFast.packedGroup 6 0xdc23180350c0a00341e58d3304ea1e7c24096970b760fa4693830b0146347c0d481c3038234e4696856b0de634acb4d8701026e1e8428d5697ad2a118cb4b4275ad2a118c69e85b704ea5a5eb4b83f084eb181c69586690b6e181400880c30ee61dd484487bf241a095c13482752216349c69281251a3e43b426f835d023d1816b4a96991a7a181c2db90150cd234ac3ba87bf241a095c13482750c0a349c692859721da07d4ad95699ad2a118c3cf83eb2d2f137c68f479f81865a5401b84630ee61dd4898908921fe1e143cf969b1a565a5cb4c569b818600dc18095a52566028c69c8d2d037e347c9348365238d1e7e3b9879f2d2a121c69c84db0ad6146c09b8d1ead3302e433a8498ad2f15ac69c81c301460b94183830b1a52349c0f985bb04ca08d2b4ac40b080e31fc3e7d06b1a6d192e1648259063d153620584710fb645dc1f8864b1a6615343e78d38ad2709fc025568d88125a32b48c3032d1f0244196568da0fa34c2b45c12f22215a1e1e28d2b2d0e348402d87272d130d9c68f568785fe4d34694839728794d3602e934cad0b451c69054ebad060bdc2df84710c8a08c41f291af1a7617b41aa94eb081a34dc8358d231a3e02d40d683670e4d53ae8d78d3b0cd65a0c2df84710c121f343b6910d29d55a0e132825904c634ec6928c7f28de46bc69a54eb87da004c391546f8c0e34ec9178c7f20be030cb37522f81720bdc13191dd88164efa84bc0b50362425a3ebc25905921f5a8e0c037018e41da3c3c46329d634d239fc1c9006e16e401984830e7e425c05280b9016a4a3469a8d231a520c4c699935d034a491239fc66b0b720994174873f0ec31e1c69486cd0e621d8432986150c3634cc3fdc53721351e1e24181c9006e4a3406192bf1a451d0e03c85b904ca1b3439887612162185430d8d330f0e426a15fc66b0b720994174803303d6002c009800503e634a418282bf058a0b1c1cb831f1a421d0c89886d5202a01246988c7f238234e423981b70ff5470601d830509060724a75928d1a6a030c23391c10356348a858d1dd08e2119c2398d311a6a34e401d90b103e634a418292352cdd42c633585b904ca0ba411a87310f62182284bc66b0b72099417487fb00ba016c0058d291a42425c11a8397060a0b1c39882c10ec2185432947fb85d200cc3fd86ed21ea07ac0f987d1058e34a4329832f216218541c990a28f0f06a40448787091648bc94d8d23035606c4b42522f88fa00ec33585b904ca0ba49468d2903e61b3484b872d0e62443416490890ec21b4469286530c2a51bc2278d2f245e31fc822910f211e136425b81251a3e1d8c1b380d1023d1e1e0448d350c0e34c4b418786ad0b34e429b8d208f0f11f433590550886111430a849723ba1f443c356838e7e14dcb40cd392cff06ec68f45518aa21262901c0010016480ab3dc05f08c24612b3cc483038600ec8ca80a3018631fc2f28d27243b45a468f5195861a45d61df8d2c8feb477c69687d98372347a3e7c4630f9e1df43c19195088a1f623e7c2ed0cda118c32986150f9e41ea3ecd5f10f9f14dc39fcd210366347a325c3cb1a660f246978011000e00343038d3b05da19b405c8463006a1bbc04686ed22ea1e243b087090e76111431a86530b6a16fc693864b1a7257c49ae85271a4248540b28d250712406c694903d25ba0b1c12b91c08c9702e4336849905da15ac3fa86b71a6e348c696906b061231fc962917304de3492303c27b0cda0bb405c873f063e16dc23186070fb2192a303c66d05da02e439f831f0b6e10243e786410c0d1d1e142919c8e7f16dc20482ed0cda02e423187430e7e1d1c898877d0f1240541f8921d232a12641e5854b0c2a111469994f91a7159de69582ed0cda095c05c840b2cee34ecb3c967d0e8a0c7c16383bf078a34b469181c12cf559f63ba86d9202a001c024567ba77e349c18481f50b6e1efc30385970772432411656799a5659dc01e82a0acef0bb405c825708164efc693866d08c60a1c692802300921b6436d87450f120c7c3219194aceb34ecb39d1fd2ce30f14695566f878a348ab36c6b71a5959ae334866b1a6a34ac17f87e2acd316fc1e4847107e5174635b8d388b9717442e5566780d2069a67ed66719fa102c7f9566787fe101468856658bca46d2b31c10f21b5269e5b38383134d2f561d48bd4acc30eac1d48b7e97030eac1d48b80acbf13cc2778692acbb13d427b90e89387270c129565b9c4e15ac7155011a02232e40998e28a023051c80849c38cb60a824e0d65b2cba270c07789c0acbb03ac0768a86acb7250448880f11275388e0a181331c4559660968120acaf12142f283fcacab06b426f8120aca7034c88c565188e61fda78fd6511e3e09fc65f565184e609d466c564d874207141cd4f6fac9a3dbab27c3a907562df2b26c1d7039e26e27b7c93103a6243a6e5c0e102f12dce1d58b72917322e49be4c8b9b963dbc645564b88160ffc6805649882a400ab23c62308b1591668984112009590e2589496a0db238c8364dd987ee17a2644cc891bb14ea6345868f0bd14d9e8f3862a9ce717d420893669aab1a8c3594d0b9ac606247394c85895e14b2641c5bb1a151b866aa86e09903320c9d48c81059232129d4c2cb059a330a8c6c68b27511676692859d1a5d337612285ef0d1e0dca660c7ed231a) (ReplayFast.packedGroup 6 0x52cc8da477d857e030ca6042bf8df6095c69386f31a7600dc69e85b920d634dc37581251a3e0d9c15f96c1083e10343968d351a624224828904508ee1a94a5684d90d1a1a3c08f80d127110afe3798d3b20d634dc3758d271a3e0d9c37d81251a7a16e412b82bf1a4a07b498e87310f624e543048d310cd246cc69a42bf8de634ec6938d3d0b720bdc37d8257051e34ac33586090f9a44343be9603046a5b3469682bf0c2a42c237dcd2701861bec69e910b0de634ec2dc82f7029e34dc68f826906ce08e439887b1209a483469a46fb8df634ac3d08d31090a030c01b96d5232a028a3d0c6f31a764d8469b8275209a34d237dc30101860cb2379c6fb1a621bcc3d046fb81861bec6938fb1851a015237dc6fb0f4334b4b69934a8de71bcc69e851b1a4e4d2c14a8d2b1f6211ec3cf8d348a37030c02a83090382030c01b825705120a346958d3b2dae028c698851b08f61e8228dc0371a7a146c2db866b1a6a48d483484751a7234dc699840d09b64b0ca448608adaf00dc06181c10612028c23b8d35090a34f433484831a721f3c20f856b1809577e14495dea3b3476409046fb8df63ec2906c66924195b560e09174ada70a54b67c3bf1a553ec6061803703823ec469886f31a7a0c340514fb1806e030c97e8d2920be34949a582951a560bbc0f6825704625b3c1198729222e406c9c28d3d0c3634cc307907e8df71bec693828d1f611bee23e84770906117c9c28d3d2da61bec69556d385ee030c82f8d3300be34e469a8261017234940f682312d9e347c11990ff2619466e2dd85b91a62466c69e56cfad12349ab66c26100f65a2411c50f5861634f4050809d0d6e159c69c50958786348a7b6c1b900620dac0059135227a1cac007823a801700240058f6c8c9719b405c82e506120c146938d2928de5a0c69286cd212a192a3ebc2e505fa0bfc6938d2d03e60dac3a1c23b0dfa4c3a39fcd3d0126119c2398d3520ce34e2189c46d0625167668f81bb1a7206cc69080890b6a13640f98d3721ea34b417f8d2b061a34f435280a1013213fc2ce87fb1a66186c3eb8d252102007407085d71a761cfc3a1842518fd43d6172809303720dac11d872d2112048409a8125221e31fa2cec2a30cae58920f7c05d0bca34c401a85d51a76029404a8091012607bc63f80c701865ae469a8d231a56118c33a82e7059209c495f90f483df07bc10485e51a62175469d85b5014a0254011841104ee012491e86d10da61b6469987352d9a1c843a28d2b05ce0b2480d8211063e18542ce86751a6a113c21f56cd819a34d4b66846308ce34c42f28d3cad9b032469180cd1a6a1bdc3b680230b6a0174b678d3124721f6c00896cd010e0bc41798d2d1a7a347c09684e5023634e41ae93c4ad9f0324691805d0bca34f417996cd8fee347ab65c1ef05de097411a5101a2020122b64c0c518fe008c0648d23019a34d40528093035a04b4b648d272d9a118423196cb1a6634c412782552bb2095c1ae84d9008a440cb2c56cdad9e5b3469856d189b20ff2b67c0c91a46031463f812d035a017401780cd1a6a0294205910709ca57f469c86d10daa1eecb5b82f31a5a477c69e56cd812a158ab65c46108c611946998d311a725974aec56c9835a0bbc79356c7890211d469e8d350b6e34ec145828d2cee31faa00c30900360384a0086932a361a9412a540180360c242ee8255236a477ca00503b8eda1bdc81d835d1a3e5b160998120a07740ec8178d310b6a17541f896c3882234ea8e6c1c90c4615042b446e5872e14d401d81c909064a3405286e51a56031463f91cd27a73c9c69351cda07a0c8caf092dd0d4e0db42ef86928dcb0e5c29a848303924a343728d3320fa14dca2584f70302189485d46e5a5a20e5c29a848303924a3437291cd1a6d4eae30a82c48dcb00c41cb81310dca060c9e991470b1e54928d7c4d905ee5b0cb6085b91a7646bc9d58d24ad871cb4844836702415b0617b836704715afe0088013023a1bf411a56bd8ee61dd484490ff023a003c11a554784ae41323c2c7850f06447caa356bb8b6a1982b5cc037018a028ab45c35d2d16347a8c7c41104fe0fb48c7804cad6f01741789134ad6b0224231846108ca119c6988d331a7234f4aec95a52cf234aab59c3f71a61462e17482ef1a56462c69456b188f6159ab57c3c11a455ab601c95e92d573494b54c1f500395a9e243865ead4b5a5469184092ce91e7e17480b9090e120469c8d332cde017c23180352d2a1e7c898967f22695a7e1f685bb1a754aeeb4a80351a5602e4137802300921b44b4f8d2705d248bc69e8487090234e4699967f25755a7eb4a8d2b017209bc01180490db61e2436c87450da21db4b4f85b52d4234f424384811a7234cc96196a389ca347ab50cd2b04de02e417696770cda4b7418f82c91a515a7e22f80b922ee34cc2408d3d0cda15362a68498ad3b07d469280552d3708040ff969b03fa082404a80c3018e031469582db03fa34a41648d371a6a348c2b885630bb234ec1388a0ead37597c7d883f6ad3359c4691548ba0ee522ab4bc1f5050a093a3c3c46f0f0e34e23d0c51b1a691bce3798d1f23fa34ac37581250f42349c146934b818601523d0c2ed08e25a0c2df836704721cb439890890eee4d2c08f479fa5861bce68f84df0f9d181605980488a371f3c13ac0c32d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x4c66696835d0dee5abc96dc1bf1a3e444469051f1859e31fc011835d008202c402286d122eb1bdc8ba83798382071469183791a3d42c628d969887df0ff469842cf815e054e28d90b11a4502be0208d1f02a634f4a889651015d04d62ec824e815f347c02081a9013a31fcb3982cf015e4b6c69b91f1026a422436b804d008a109420780231a7634c498c8d2482a7347c020815307de57acb0cc13318fd57ae68f851b074704bc69141538122015468f8c7f2bd631fc68f81cd025a4b6c69b8153074557ae09982cf9a46070469681c31a72010416783ef0f610b3e69181c11a5a06fc9348d2103d607d40fe8d251a520b3c15295eb0e714b6e63f8041015e04b496d8d3d07de07d46928023008a1b4437b96591a5a58641e196d6acb306a40e2948b24d2047296dcc7f025a02bc02081a92c3a594496d80010006008c88c8d2505da0bccb2c8d2b2d9a34a296dc12d0082594405781a92dbe011400492daadbf59cc0178041035202bcb28911b21e6348417c81c51a5947c663f84d90082027469b92a309ba137c69c8d31038e070c8f896571a42348c69d8d3d015e4c64b28911b2db3008c6925691a21631fab43c7010eee0fc2020c25701220104092910b2ce359cc63f404184ae024402a804084f709ec695552f84ae544604880548083027463f95111a760104962939c8083347ca888d3b0baa34f42ec8d3108e231fcb3880411a7207240e1952eace331fc04e824d03ea4e72a97d6871a45010669884e51a7a16d40d4835d02421c043bb91b307e60104006801122320bb41798d2b2d2234a2a88c27f18fd0fbe04e824f0baa54441f78d30a3e307240e18d1f2c32348a1f7cd3b1a3e0fbc2728d390392070c69196192bbe59c21f7c09d049a347c69d835d049e16d40d481210e0242243bb86d70f9e31fc208804b000e0fba1d1cc7f035207d469280232db20e8c69681c1038a07246918d1f24d234e405784dd008a440c08e43a398fe07d4b6c81fd1a5207fc1d291f11a4606fc69083a32a5d47c61d281f5078634ac8f88d3b2c32347ab6ccd2504ee09bcb6bcd3b23e234aab69c1431a455876238847308da34c469c961d1a6546ce27283f08ba317440e08d23236604b4379d0b118fd174669686f30ba15b06b6b8d22ad3b1b4437b921a8ba331fc0998d2d2d3a348c0e185d0ad3b34b4b0c8d3b05165b5a8d9d0b1039234e423981c51a42016c04f8c7f015e46cca9996c11a6146ce17696d3236559461ae8091013a0934af0825303ea34a4692805d05e65b54b28969d18fd5b561b28d2cad0f095c63f9659273947c604885d523e24b741705659ac3234ec63f80af013a07d4b6c9319258a34c42da85d51a7a11c47a28d2f0b5256cab0ccc7f04fe34b41b296191a7a31fc05781a92daa3494011911b008a348436881c70dee34e4b2c84d92d0d5b56b0c8d3d18fe02bc69696df1a621044b6a804d1a721b440e386f706f30de469056e1878634b2b0ccc7f015e586469081c70ba234b2b6fcd2d0bca4b64b6b56d5815e06a4048809d08221394237877105d60bc46958d2905064ce2b0ccd2d2da6586469884712da958660e6815d0396016cb69809f0c8a31fcb6f820103ea07f4b2e8d2507fa09dc2f387f721d211b4b0c8d32adbf34b4b698c7f2daa119c69a96df1a4a008c13b836522355b7e04f80972db24144b6ec01d2a26177cb6dd51b07ed5b6669690ed2daf0f0c69556d581ae016c0d4836522315b4e04f8091012e31fc03d82f305f20bb46948d2d1a564bf40e281c91a46347c9348d39025a5b34692802304ee011436886f70fbe4db4b67c4d92d655b3687683b125515b0637a96b189b20fda2a8c2f704d6117c241847708fa34e469a8d33084602cc2a8967aac5316dc208962907e159460e081c91a46594469c569d847e0152b0cc6292c31522e0fe8d2903ea349400c969d0bca07bca458d30ad3b07f469481f51a4a136400c92ab1a62139469c848720ee0724b6493c72d62033ab43c4e52cae34c2b3ac2f31a7a0b9c69581ef2d9159ce0998d1eacdf022c03d82e5019a460c3f1847b08ea34c469e8d330b6e0f2caef8c7f2c07347c099918ea95b0b9c1798d2b1a7a033423d9182a477104413585bb247552261e08d2ca73b09cc692444988c6008c21186050db61e24368876d0166112469e86690b6e126491c91771a6611fc2a58d388893118c01184230c0a1b6c3c480b3090234cc3378449092d4e56146828b050e175463f8d2b1a4a4e246989395257659ba9cac30b0cc14e262ea91b4a41b19a433691b39a760a2c695519585120a3469586071a751f3e3e790698a3659ba3d0c51b1a461e842dd96748f4307b428d8d23016e04bc0d68037046e1cb484481212d0e0f1427282f71a5634e469e80c520ed1c8e834851b1a4604bc0d691951a4e1c8c39690890242046c26c84e50f4249a2391c1ed0e464e7411b8d3d05ca11ecb5d51958a36348c82690b1851259c2834c25b04da349c3e7d5df1a551f3628d96731a451e8669c81c723ad1df628d96ae8df70d9468f451b84ea1bec28d87a11a61146e13a851b1a5a030c3be8d390386120c8c196ce8efb09d428d8d2d0efa1ec635b8d3c8efb09d43be969d2a211df613a86fb8a3634b4379c2892d9d09d613a87ce857f0c0414c42758a0a0afc37d86f31a761df469a82751a62) (ReplayFast.packedGroup 6 0x6668f846725b616442da86450062485c00c8d2705fa07f411f85d90bce4c4c6948d3b00ba0bcc33486ed0f761f443c186530c2a186c699847d24de10fc25b84452d1a125a00cd21725b607ac00c804105ee4e8c02e805f1a5234cc17d81f708fa3494b5c80a318fe032412e8d23046a04b488686d122cd4e8e17b803108ce4b6c0f591350e560d9c11d5217803206ec0d681b91a72348c696848325651d0e17b84e50b7e1d0a8f8c46708e234d43f18d3080230c2c011825725b601041458d3b0846485c02491830da203243b686f71a46050c68f921b002247c4330521b9a4606b490d811b1a5a0d74a46536b83721b5401892db2d6e34a4368876d0082002400887bb05ea0bac6938d2b2bbe31fc8f892dd25b2095c1458d251a76485c8c19319878203246915217890a112469851f18b6a17943ed8d309bab4b6c023840b084610846988d3b1a6e37542ec965f07f5478e0dc803125b6000400380030046046c6928701223e4b643bb85b50fb634c42f28d3d2383119c17c9134a35f00cc96d826706c643dc39587d92d6d2236131888ca30b1214020914386025ae2878c3012285012e398910d0eee1b441f6800700953a1e14a82890bd91e1669d84491a491df61799540854f4b6c02085b50f9a31fc205877d1a4e0bf414592d925ba4c1412783291a4a34a4243847f03d60b1c0118d3d1a660bcc30d82a70e721b5413980488efb1f3463f85b525b616fc69e91df1a5a0bd468f81b91e4d173623c80c70941014e241851b1a4600dc02092d107ee13642788d371a3e014c69385e50bb234f469d86e50b9a34d406395cd2099173623385cc8dcb010417282ed1d0d17360d6803125b615c4334841f0f0a1262029c48307ee347c27a84d925a216d428d8d23006e01040298d350efa4b6c8c28d3b0b9a174c2eb8d3d05ee1bd47b686e51a4234b412b839500aa549487851858efa014c69a84830a36348c020825f0dca0b941748e87ad7234aa372d2d10b6a120c1fb84d91a3e06b432d8d2d25b64d3437a8d290dca34823bec0531a6a146c691848307ee347c0d684d925a216d404584671a7a4e1469d825f06ce476232dc36b272e580212fc25f04ca34948308d2a80a7146c691848307ee347c0d684d925a216d401b8041018e014c69e91c11a5a0dac0518121060e1bfc6948275a1fe1cf2029c51b1a46347c0d69547235d010613a8c7f0a36348c0208d3903925222020c27518fe02440298d1f22ea34d4232827518fe146c69192db0efa34c40208d27013e196c0e28d2d05ea0dac8c285b507fa41fc26c8d3300be3a1a32dc0411a4e09d463f865b05d234ac8308d2503da34848ba8d350a36348c2b784650efa34c40d4809f06ce475412d86ff0e0243fc3d782370b6a0ff483f84d91a6614a42ac465b9a42016c93491751a6a119496d80411a4e06a41b3911884eb09d48ba8d3525b61df469880411a4e027c21084231a6e34ec2b183f7235216d42e984d91a7234f468f865b2ce60bdc7b686f51a5a071469045d1a70a34ea13ad1751a6a09d42328d39039234b40e196ae84eb47c413a8d230ba231fc8f18d2d1a3e04bc0e28d210082349c1b391d50dfe0f1487f8d2b20c234940f6825b046d478e13a96aea30b010469391751a6a4b6c8c281a905ea0daca978726a30b45d469a92db0efa34c40208d27013e016c0408d21038a347c69696b11ed9174613a8d2322ea34d496d80411a4e174402d8001001234840e28d1f1a5a04b49d192168ba345d469a92db23e2010469381a923c634ec135918505ea34b40e285d11a3e348402686d10dee47528f1c77d1a62027c98c91e31a794c668ba8d3525b61df469880411a4e00cc0d4809f2ce60bdc89a86d5008e000c1fb84d9223a347a13ad1751a6a4b6c0208d27035209d40e08c7f1a3e503469652db816602dc16751f18b6a1df4a8a8d308efb1df468f47a184ce1b0a3bed1751a6a118c0208d27035247c469180b70efa139469c81c9038e34b4690926905ea0dac02d9119024a04b4aed8c7e8efb45d469a91f11a4602dc231877d1a5a071469087a1025e1bd23d0c0411a4e0ba4695877d1a5a45d469a91f11a46118c05b910718fe010469390611a4a096c1b387a08efb45d469a91f11a46118c05b91070ef947c68ba8d3508c601046938275037e070c0e08c7f1a4234e469680b309ca1fc23bec77d18fd1bce8348c7e8cb711bc6988473270a34f22e8c1c12da5054e96682c4815f163c31185ea808301040578d230a3659c2057c0af0de6050c020c0af00821bdc32d8d2b0512054c69685d12d5d45d604f80910941174637d92da816b02d405882cf9a46146c63f415380821bdc16780af035207140a98d1f24d234c42e8811d1a7a522c94b465b878a0efc69181c11a590de63d88d3882a706a40e281c91a3e49a49b58d38808302bc368804102a631fa020c0af008234ec14582871a56349405895e8808302bc020865b1a560a0c69280232ca2012c20883791a61196e16780af013a02c4aff95e908223494698865b06f3179469e85d11a3d0b3e0578245059e31fc1bc8283050e34ac69d80b122ea1b44aff84232a2145d616780af06f231fc1418d2b06ba45d21bcc2cf18fe02bc122835d0082349401191f11a560a2c69d96510da21bdc1bc9318aca3011402580b32a23104469a90511a61)) (q (ReplayFast.packedGroup 6 0x4c3a152c70b0e761c1c39581f306d60a941888232a24b02d42df93271a4a51bca758d34a117109469b4f45ad2a4efc63f461f8c3e3d1283dc26718fd07be22f80d10036121424384811a6234e4699852926220f2c0f74fb1808209941358d2b2d7231fa7a2c53d08853a1e00b8041014a4b6c051847b1a6934668308c7e8e474a6c0669698888f11c412b919518fe59dc205828b0d8e16dc69d42f18bbe179c34941ef88660e249d5408587ca146c74396988103347c1728017008202141788d3d0036020422382550caa028c2ea8d3b049a07bc698808701a21c8c68c8c7f02663126020936d1892047268cc51b0512031c0278d231a5634d409786750812260a660c041238e048c624d33b1a711c8e1728017008202141788d3d0036020422382550caa028c2ea8d3b049a095c2da81ef1a62022c03d870121121ddc36b855108120fb48d983f1000e0f2c1e48d3909b201246998d2f0ad231fc299853724f60f7cadc93368aa334d494d80cd018e348c6958c7f025a1044aff444785e234f40f78d31010a020404580d100820d741a184470b6a17542ee86550d8a34eca8d84bb1a3e15a469c91c724661c0469987770c4646cc69484090aa234d2223c34306ba0bc469e81ef1a62021430a80810116021c03d82e501a2005c00d824f04ae312469582e705d634a469686210c460dbc3498d331a3e40cc07183cb1a42330463f851b051a0a146918d2524a25a2c37c877f0e460f8421884471a693306099811b2236422401186d71a4a013496296c29893010496c82890516349463f8d3b002259bc69a42f183de34c40428081011601ec172801b0c8a0bb469582f11a660f2c68f922d049e0a241458c7f1a7604cc2db918e85e30be469682e500820eec04282f31a5218941768d2b05f234b432281ef1a620204045808700f60b94068801b06ba0d0c1b786931a3e12ec0718d2105e216d42f48c490f9a31fa624c1331e8a046c6979089208e4e4436b8d351a4a102cafe42f1849e4b6412b82891a4a31fc0118133223507be042808103de34cc3818d3d05f20bc4696470380364a5c2f2861f06863122178c2e5002e01040f78d3308fa028ca4681ef1a6611f404282f31a5218941a196da83df0214040808700f60b94068801b085207bc1ae834305e234b43818d1f198234f417982ed1a5234ac9548d25245a093caef825718fe04cc0119125023533062f292ab0972500407242f18686021404082f905e234f469485e50c423126a8d92aa8e070e240f7835d010e034468f870318fe146c691812f02361be43828c49090a120c69e8d3905e64c4469483971a41312604086e51a7a17942b147af802e031c8cc470383de0d0c02087031a6a154423b8d29072e039425c83f68e07021c0f780811a3e0d7406881330236422436b90c9068610a438196651a791c0e04280810036191417982ed24e234a469582b31baa08b4b6c41ef8852021404082e50036095494b922c810b020417280d1002e006c02080851a7a0be417982ed1a5a34a469593d7215e0e5c1c482d31a4234940f7824d04ae0a2c19182891a76028c63f966f004634d421184490c0a34c4368848308fa1c0c1dbcd39262234ca0f7c081010a34f41798d2927ae0be469683971a42005ca35838901a201041ae8d1f01ca12ec0f78d31076e426c69c8d3326221c1c88f91112d1604cc16741ef802e02040428d3d05e634a49eb946b05f234b41cb80e5097212ec68f82ed1a560b940f78d33088641ec04a8475065a34e469a8245241a5b1c2728c5c83df005c04080851a7a0bcc69493d728d60be4696839701ca12e425d8d1f06ba348406881ef0abe34e2327c7af024507be29484e52466193c624408581020b94068801b010a11ec2428487090234d46988d391a6607bc12a835d0f06347c27291c70f5f422c961478388165a9463f41ef810a121469884811a660f2c2438d3908f634d4040808b01a2005c2da85d51a7610241f6876f0e0a07bc1c4946b26221b140718d2083df02142da84811a66121c69c84851a620b94068801b00820b1469482f11a5a0ef41ae92331a3d0216040808b00f60b9400b801b0082028c04282c51a520b9c69596b9019231fc691865d0b6a17542ee85e503de34ec6988d2521da0d74a929603028609fc0718d1f000e446c690408585ca005c040946b010a198c362c5dd2b0d02161c4808105ca034402084bb01c612e468f84431a4234cc33185b50bca34c466085691a7102061728d2705ee34f4040865f1a4e0bbc69482f51a5a02141cb801728d6020417b8d3d00821b1469c952d239a12ec2b446c59a4e0bbc69482f71a7a188c699861505ea34b404283971a420e241748d2b0102005c9598d230c5e34d4045808701a215bc29493110e1a1e043d784330ab20f2c26c94631a610216693804105ea34b4177925d1a51020669382f51a5a0b9402083b905ee34f42408d33090a34c41e584871a72005c3178d3505de34a41748d2b05ea34b40458085010203441c4946b072e348429493110e0e1c3489887810866185468c8d2503da1b140118c7f23fa5a94b4f462f85ee34f4020847b23151546a5682ef1a4d08061fd965d1a7207fc100965f1a6e07f42b18d3d1a52025423e8d330c5e186c2a88fb118fd15462b584211805125e2dc82f704d608d439887890aa1) (q (ReplayFast.packedGroup 6 0xc242308d1f0366047469880d1002e01042ea847b2b4e34ec0518d230aa2031c3688c7f0dee04b462445d3848a05741db830908c216d468f81b300b6047469880310102118c22386ef1a7a1ddc2ea8d3b081246cc9e28d38802305741db830908c2347c0d9805b023a34c4040801b0ba634d42f3914f21da111c1448d251a7a004463f45e780b6347c0d9808102ba0edc18484610062047469885d31a6a118c046908901a201041ae968b2232348c09285df8192079a2e9c15d076e0c2408e80170082033487882f1051647da230c5b5023a34c468f80d1002e006c02080a525b602d474380a31a6a34ac178847908ea0a2c8a78d391a660d7491943b782ba565c00d83b71a76118405a85d288c30edc69d815d2b2e006c23085d39a560a2c8a7834306e9118669683b71a76175469e86fb023a34c423883a902c3347c02d81b301a2020488c812500621b9c38283c302c2348c0c181e2877b347c02d81b301a2020488c812500621b9c38291ef03060f0c0f18d22876f34b40ae811d1a62005c02085f505e20c2c1db845f08c6028c69a929b019a348cb708d2a876f04740ae85f505e20c2c7438d1f0366016c69880310102034404690890df60c4e8e38d39090e3302178d597275217a4132c68d01c90476189811d0df634b208ecd1f0062047423085d31a4e1c1c69081b30102016c39686ed0fa21b9c38285d91a76179469e82650486179c2ef85b506260d74068801700360104b3583bd071251aca0282f109760594329918b0c2a426c2b483b68e5b099423085d31a4e090c00b8041014a4b6c051870b88ee34d2383c0e101c60bc2132c3131a3e09941fc46fd85fe0c146958d29016a098c9a6426586260d7400d914f2bc209346958d29061202d469683a704c9174e68f8367062504761898d1f0ba65b5408e8c7f08be005c02086fd01460c3439f46fd818e014c69a84651a71174e08e95eb18fd047668f85d3026604722e9c45f08c20c4c1ae801b0082174c04986fd1a7609f41358d2b0e07460c69346fd8bb21bd61338d268ba7095c020824d1a4e09ac1318d3b1a56174c8f88d3c823b1bd403e808908be11842da8d1f0102034402683f709b2047484492291a4e17942ec8d3d1a76587484546f588be03440448d1f0da21bdcb58811c8cc7347c00b80410cc5118623085628cc747ac0668d2d23060dac69345d7872e34a2230c31306ba347c00d80a104aa0fe61b38d2686270c4c2418d391a3e117c0dd84771a6a4b6c068808108fa34cc02f9119024a025488796188627347c040804107ee158c26c85b507f234d41898c7f0a361ebc0638d2300aa443c0d68257048604948ec8d2686270c4c69583f7097213642b18d1f01a211842788d390376048c8448133016a16d468f80812bf2349c17885e501c234f469084730de911861898d2b016a158c2da83f70972423c0408d3709fa4a8c23090890dae57e469385d91a761094aff431387f234d400b8041062603343f190f10e7d0fe62b185b507ee347c04092db0bae34e42788d370dfa31fc33184612546108469586ff21120fe487f86d71a4e011c002823a8dfb146c02981311a45198e1fb85d71a7213c469b808108c21bfc84492a321fe108436b855708d6349a2ebd2db0ac616d41fb84b909b2347c04080d10376119489e805b0016348469380e105e1155e05a95ff0aab56f469d43f980820c4c17e87e323e20fe469a446b84c62234002823288c3347c06884d909e24a8c08f442d84d6480c39343139a3e034418982fd05fe0bec6938d2d1a520fdc2b184d90b6a0c741bcc6fd0e790c4e68f808101a2005c02080a30fc65ae405280c91a6a31fc691812d035a046c88c908900b6000436b8d21008e038407184230bae34ea132c05d1a3e020406880410372099469583131a4e0bf43f18d3506f2460cb5c80c918fe348c09686fb223247c41fcc4611a7a34cc2f287030cb90c4e1bc8d1f06d607cc1328d2b03720174018808101a2005c02083130e7244d415486150ca234f418091850146198c63f80c90ba6348c69d812d1f621cba132cd1f03720174018808101a20994690842d1a660fe4693836b06f20c4c89a83c308c211ac6918d351a7249140b7904a87f30fe41bcc483090a0de21fcc2651a42038407182f107f110b61328d2101c6038423e842d1a4e0bc42b1442d88fa09946908d1f03720174018808101a207cc1b583130e7244d415491530c2a0c443fd90f71a721cb42ab908906390c4e88f872b024646ec39e42659a3e06e41d282a3006203440ae870702ca149c8c5870b1a4e07cc1898d3321361854848873704ca1744850431381a2347c0dc870702ca020402e852723161c2c693836b0aaa34e40f9803106260ff426c913d261e10b48a543138b6a0c4c69e96792129462e241847d1a7214a4699470b80ba020468f81b900620a8c0ae918b011a422496387d100361c2c69e918f0b6a177c2ec926f1a7634cc335861b0ca5463e68f81b9010203441fe84d906ca44f2385c30b0bca1c2a8c5c01b08be428494b85e5068654b41fe50a188be34f4239846d1a7234cc9bc926f0d1e4282383cd1f0372017401880810e0e1c2488f808d054a349c8c5830b0e7d462e22f8d1f01a2005c00d804101461c2c2f28d3d08ce34d494d87af1a460fdc9b88c7e8e1709541fe835d09b2) (ReplayFast.packedGroup 6 0x234042800b1a72003408e8d311a3e034400d82cf18fe441c2058d2302ca16d41f887730eee422436d83bd049a0d74099811e877b0474698840b1a3e095c1dbc133009905961678c7f023a34c400b801b049e095cb3b92d905161e14957408d810a002c69c800d0022348408e8d311a3e020400d84d902ca045c0468d3d059e31fc0968d23062634cc02f86cb088e16d4127408d9a3e059408b8119001634e4006811d1a6200c404080d103de121c046908919810596042800b1a7200340088d2101c6038468f808101a2006c0b28c7f0a36348c0d682cf1a7a1b140f7825506ba4462167c0111a42038c08e8d31002e006c8ca824d049e54942e78d3b2bbe181c6954165823a34c468f84d9010a002c69c800d0022348404080d1003601041678165037234b42af838b82ee0ee21c4c6930b9e34ea1bcc487278d0c4e23f962e859f002c69c80111a42010402f8d3308fe0a9629b856082cb00c488c86ef0dd20d743bb800704aa16d43ed4085801634e400680111a4204746988d1f0062020406880170036010469a923508f2348c05181ad018e31fc096808509b2158429385371a66017c1e586e70f761ba43bf86d1004a008c21785511a5e349422292151a7502160058d390022348408e8d311a3e0204068911d0ee2017c2028d331a5e14dc823400d802e010405292db014611e469a400b8022348407180e1023a34c468f801b09ca002c6938165061200341ae8255049a1b1412b8d3d010a02d469590ed05160a246928d3b18fe008c0999628810b00446908165001a0d7400d800b1a4e0c2412a80e301c21b148a38d2900ba34f42da824d1a3e06ec08e8d3109ca00c404080d1002e447437784470eee34d43f68d33025e5714691400d8016349c0b283091a3e06ec08e8d3109ca004469080e301c20204068801b238e1c043bb8085227a017402f800d1a5234cc1f983970b6a4f5c12a862506de1a4a042c11d1a62006c05a8e87010a34ac1528d3c82cb002c693811d1a62005c00d80411a5a1bec0b280a525b602d469a8d2b21e20bf469e8085054b16dc2da8d3b0516093a0b2cd2d023a34c40688d1f0df6471c88f800b1a4e06ec2728031010244f4b5b8d29060607bc3d8400bad120594695811d1a620a9469e85bf059e347c0dd84e501020344042800b22790b3e08e8d311a3e034417d82ff1a5234b41b58379238d0a960b28d2b1a3e06ec08e8d3109ca0044690808101a201041808e8703de447489e82a5024a0d741b58d231a5a03241d9816d03bd07be0088d210036017402f8d2903de34ca152c1651a560c047438d1f0376047469884e50102034417841659a3e06ec08e8d3109ca020406880b502ca31fc28d8d23059e34f415282f1825e4472152c01b00ba017c6948d33054a188c8ed42cf816a347c0dd811d1a62139404085bf2d06010a152c0111a420e5cb704165816a05920f7c4810c460b140bb844282cb347c040816183763c9a021d2432baa0fca008c161008634f40088d271a3e06cc040804106023a1c0b296b91e4e31fa0b2c0431a7a347c0d9805b023a34c4018808108be1204243847b0dde34cc69c8d350eee0f2c272878307d5058668f80111a4e0d9c69581650022349c08e8d311a3e005c02081611a5a07bc22f84630f0e028c94d8c7f0fba348a0f7cd2b016a010c69e8d1f0366016c08e8d3101020344020913d09b2139469c84870acd05860b280b5008634f40088d271a3e06cc02d811d1a6200c404080170036010415286e70fe20ef40b087050efe13642728d29071234e40f782c5014618543118d33079610cc2939354854b04746988d1f002e010422f8463014634d4063929b18fe4d6c6914165816a010c69e80111a4e347c0d9811d1a6202040688041061a0c1c6968d2906d60e2c15283bd02ca11bc29391411a71010e0088d271a3e06cc02d811d1a6202042df8471059e0bc469580b5224a010c63f836b0dfa34b2178c2cf0142047469880111a4e16fc68f81b301a2010417d82ff1a5234b40f987d707160dac3a184d90fde34e4394870526ee0592167c11d1a62004469385bf1a3e0b3c1b38084859f347c0088d2706ce010e08e8d3108e2347c0d9808100b600c437787770dda43fc0088d270b7e034488c872704765a0c00981ed1a560fb469280431a31021608e8d311a3e034400b8041014a4b6c0518d3508f211d469c92331a65004608e8d311a3e034400b801b0082004404280a525b602d469a8d2b05fa460c878919704aa093c23a8d3d1a720d741458d331a7616dc919408582ba00440428d1f059e0c0c18482fd1a5234b4695836507790b3e1678d3d00b6347c0d98081006205740088085011a422408e8d3101a2006c0208255049e0d741a18447227a471c0728d3509b234e425d84790ac10b3e02d8d1f03660204018815d002202140469089023a34c4068801b061609541ae8312810b047469880170036010422f847108de34f469c830b04aa028c1a180e5097612e49aa401182ba04746988017003601041db830908c200446958085049a0d741a180e5097612e4167845f08de028c9aa8d38859f347c0d9805b0102034488c9127025e0b3a042c0111a5605741db830908c2347c0d9805b023a34c401880810ba634f4178808508e20a1c63f87bb1a4a1b4409995e88ba7174c69a815d076e)))) (q (q (ReplayFast.packedGroup 6 0x9cc69d8d250baa4b6208ec0c91a46050c96c8d25023a40bc091411da5b2349408e8d3b05164b74091cd292d92347a08ecd1f014a033469a842325b2349413b804d0da21bdc0648d2306ba5b248888d291a420f0496e81fd1a5a0c8c197408d9a5617d401e85050126270c1df8d2d06de1aca040c58b0b6101f603c94c109164a6cb4c407ba43a31fa03cc47b009703342504043816a34ac96d8d35008200f400987e31a62104403e807b1a3e59cc02184e51a72465c01c827f1a4e16ec1b3804b0471010eb398d1f016a34ac96d8d35008200f400987e31a62104403e807900f6010c69c919708f200e46938fb10b765afcb5e83ec808759cc68f80b51a564b6c69a8041007a004c3f18d31082201f40408043236600e42dd8d26810310443b9877721121b6c9b680032d25004e63f80b51a564b6c69a80a501420c0417e82fb1a7a349c69485b904d61b343988777010234c400983cb079234cc6978085889e1272040cc7f1a3e02d469582fd1a4e09ac1808d3d0b720bfc69692db1a6a01e4099865b09b24112021c041014a4b6c69a80b51a5643c469e87e3014634c423a8013079634ca00bc2e3065d004e208901480230334878400d98fe01f4044808b002201040068301232d004601c93d2801b348c69596e11a4631fc0068d2708be00449ae8d3308d234c42f291c48023010422f856709b204b403e800b24d21f7c84486d72d59003603e808901163c9a005c11d1a620044690800b08de11a469c935d1a65002e0088d211a3e020406880170082002c69c8013011a010c69e81ef090e028c0068d35253646840638d231a5631fc0969374801b02340058d39008634f40f7800d0026347c04080d1010a348c0d682f0810b047469880851a4e5a5400b80431a7a002c69c95a51a56048c28d8c7f274e16d468f80810062004c046800d03de1fd48e44123808634f40428d27001634e400b82570246348c28d95a518fe098c6954123811a010c69e81ef001634e40068013023a34c468f808101a206b488382cf2239010e0058d39011a003400980111a4204746988d1f0102034400b8041024634ac8d08d350086095c0f08d23035a441c63f96b9018a11fc8858d33024a017c88e41e18086095c04681231a560596064832c808702340058d39002e004469081231a56468469a811d1a62021469385bf001a004c68f8081008606b4691851b1e89048e08e8d31010a349c2df800b1a72023400680131a3e020400b9683008606b4691851b246a31fc9178d34811b004c0428d27023a34c468f8081011a048c0b28d3d0b7e3db469682ff060a34ac69496830c961b3469a87310eee4b04b348d33208e34ba091c0a100260214693800b1a7204746988d1f01a201e496d80b51a6a34ac331830105f6048c69e8d290dfe16fc13a4165802602146938d1f0102034418683071a5a34a40dc836b2321023600980851a4e002c69c80111a42347c04080d10a6e34cc02f808d02ca34f41868d2d037245f20b2c08d002234840058d390a6e34cc2938013010a349c08e8d311a3e02042df8f6d231234b430d83051a5102360508013001634e468f80d100f24b6c05a8d351a56198c18082fb024634f469486f90efe0592009c0851a4e002c69c811d1a62010426c801325b602d40068d351a560284331830105f6158469e8d290b7e1cf48c08164802704746988d1f09b20214693800b1a72020400b8013035a348c28d837918fe34f404692351a6a5a5413393be811b02849e340139a3e021469383671a3e13640058d390102034404680131a7a07bc1bc83a32231004e04680851a4e002c69c80111a4204746988d1f0062020406880170b7e078489a91190e4e44c439581252d0608ec695801303da46841f68d251a6a102c84f8c7e83c3002c69c80111a42005c020805f1a6611fc29b9355014502360058d390022348402080a1011a017c1528d32811b02346958093010a349c68f80310102034489a91190e5604940f08d3d060e34a487b825704c65a420f0c11d1a6202042df9683047102360428d27023a34c468f803101020c0417d8d3d1a5216fc02e90fb0e7902160058d391a3e00c40408041010a0284181830905fa0c2c6948d2d1a5634f402e81b9016a1bbc3c0816503c20c4c691851b18fe02342da8d1f0062021417e8d2b016a02041818d2900ba0c2469681b9226a44c40088d2101c6038408e8d3121ea0fc4352841107110c4e042808d0486002c69c83031a520c2c69e805d01020bf469580b51a3e00c41848d2d03721bbc3c08165226a447c05080d10082078488e87df059f049402b8c7e811b002c69c8085060634a41858d3d00ba020417e8d2b016a347c01883091a5a06e4377878102ca02840688041011a348c17881e189b215a20b2c0111a42047469885270a6e1fcc699408d810a0c0c694805d01020bf469580b51a3e00c41848d2d03721bbc3c0830b1a7a02840058d390022348408e8d31011a136418990711a66149c3f9408d8a3631fc04282fd1a5602d468f83091a5a06e41818d2900ba0c2c69e8093001634e40088d21023a34c404080d1003644f488e835d024a09440f0967702de412c69a4085801634e40088d2101c6038468f808101a2005c00d8041001a02340428d3d0d8a07bc243825501460d7489e81b91a5a50041c59354810b) (ReplayFast.packedGroup 6 0x3640208703003200cc63f91770eea43fc13386cc8423084469a4043803200cc63f82fb06560cb416982571a3e34941b380428423036402091831a4e34c400c82111a7a09749048d2884bb118c0198c7f08164b6c17787a0846f0bec99c4211806631fc17b8267006631fc96d91dc82c3578487682e0824700cc83d40d99a62006400980d901420cb206cc0a1013634ec0198c7f0082095c148828b1a4a349c01180d91a7a4c74398910d0eee1b4408e8d35232e11d411b411d8816181206cc03318fe008c03e84871a6a34e4b5192388033004c69d803318fe0064693812304ae0a44692802302c234c42df85c10b7a34f403e95af1a6a0b1c96d840b08c60a9c08e86051a721b44369876d0ece1c84107834d04221204699805f07964b0c40d84e109ca1a1412e80d8842316fc69e83012d7505862da8211006631fc00c8d2725b61c7424184851a7234f417b81611a3d097631985290865048e00c8d270b6a014c69e85bf1a62048c108d0511a69048e09181ab85f60cb2091d2db00a634f400c8d270b7e34c42da907f1a6611b402f82f71a5207cc2b192d12a9a34e4163877d0e764c3468f411d84ba07b401186050422012639286d8803316d40098d3b05160bf496c92dd05c20ca2009c03318fe010400985b5024600646938039023a4b6469280491a6216dc69e801104f5012617e803318fe04d43854019802601042dc85bb1a7a34c41808a848027004c0198c7f007634c420888b7002600ec01c85f5231a51fc00c4043a39e008c8804019802600ec01c803318fe34c42088d27274a347a009c03318fe09fc0248d3d0bea00cc63f80410356006469385ed05ee09dc8c380a31a52004c17f805d0d9a34b4395910d0da2010c0268d1f254606e41b5961d0859010e0198c7f084a34dc8d4961d257234e200cc1ab009234f4020918308be0064698825f1a6a11d423c966f1a6634e40198c7f00be1044b3f80430d8d097e00592db054a5aaa00cc2fd001601043f18d352106092400c41ab806631fc020825f1a4e047417e92d91a4a06ac1528d310fc604d469a42a9a1d2093a152c03318fe008c91e8d3308ea09ee2248d3484bf012469e803318fe010417b82770146004c2b18d3108e2097a13bc2f7006631fc02080a108be06ac12f8d310fc6120c23e8d351a7234cc33484232cf6125c0db81bd03e634846968d29072e4aa40f68d2484bf104436141ab8066010c63f404980820c0402480a2824700cc63f826b04ee349c96c8d24809301040088d35006631fc2408d33090a34c48bb87770db61dd487f913100be121c69c845f08464b6c18081ab1a4e097c091804884bf00cc63f800b00465aaa0d5c03318fe010495c923b225634b2019c0331a621f3469d851b1a461f3c69385bb0356024c04a80a5018a031c7d88d2b1a6a0ba42318409257e575a029c301065900ce0198d3d230a42c2019c0330f9a34ec02985b50b72349c12f8d252d2e024c02a425f8f9a34ec02985b71a6216e469385b5006606ac049969b049d0756164831e80a7014c69a80332099014e0298d310f9a34ec3038d2b018a06aa029c053012a06ae019805480a71f3469d805304f6014c3e68d3b008203148c1825f1a4d014e02080531a4e41a469580c52305014e0298d392cda11cc3e68d3b0a36348c02090971a560bfcb5c40538f9a34ec372851b1a4601040298089035e06ac6968d212cd61d82029d0b10dca00dc02080c5230e5ae469482ff1a5a1b34394911703e6146c69183a9055219449a681d500a500ce8348d2b018a00cc96d8d35209e41a469580410a36348c15296b905fe5222152cd3104ae41a4695828f1a4a0a2469380410f9a34ec01b803325b634d40088d3d0b724c74398877708ea11e411bcd331a7206c63f68d1e806741a4695828f1a4a0a2469381ed018a095c3e68d3b0a36348c01b8041059e5ae422f8033010e18bc17b82f505de34d469e8d2d1a5246141528487233634c46998d3908120f2c2b783ed0ee61dd43d690ff046e0d74b5185590a525a12019c7cd1a7601048348d2b059e5ae422f82891a4e095c28d8d23006e00cc69e8011230a121c69a8d311a7210242dd81b12bad00ce3e68d3b008241a469582cf2d72117c1448d2700660a3c69282570a36348c2dc931d0e560bc495f913485e334ec69385b90c8a017c1aa8d3308fa17b2167d0691a560a2469382570f9a34ec28d8d2305ca0c0417f82fb1a7a34b469485b9035e4d3423384731a6a173469c42a58902450a13ac46307fe468a0f7cd311a4e07bc69282751a7a48bc37941ef85d200d496d845f28de34f424084871a6634e402f83cb0f0607ba13ac2e9061e120469984871a721e0c02f92db08be1e7c63f8023257645cc0d88d2284e334f42408d33090e34e43c183cb00be00d496d845f03fa34a417381efacfe44d489896a307d507866958675016a121423e8d3d1a6607840fa81fd1a4a34a4138874083c3002c8414135811a34e423292db25b23494011811d090a34f409a8d3b084609dc33480490da21b6c37b8789093215ac69b83fb09b213bc2798d1f21d206ec12a835d2d8904d6145820102690236241811d1f1e34dc2108483007200bc0208d2b1a3e4a8c2ab86d503c2028c046855483c34b6c1848303061634b46948d3d037201748e0411d808204748c1412384fe)) (q (ReplayFast.packedGroup 6 0x246948d21008a0e5c36886f7237e046a002cd1f0246001469281ed008e1b4488683670465011e0028d25006631fc01181231a3e004c0528133008900160198c7f1a3e04cc0238d2b0246003c68f8013012600cc63f804100f600140d981bb035a348469c8d23253602d4368910d01b234c49178d3d278a0d741dc90f70bad03660098d1f035a348c0dd8d39036634840918095011e002c91b801d03d6420411a84f7237102d60098d1f035a348c94d81bb1a7202940198c7f009a5a542108d31235234da002c0471a56048c68f8013014a02540198c7f005e1eec89a90f326a21b44395800509b2013411a83e70b6a0fba03dcd1f002602940198c7f00ba016c03f8d291a424dcc39740479a3e004c052803318fe032469181ad1e4d00fe68f80130192348c0d680cd1a6a029404a803318fe00bc3dd90f30da2000c026911d08165b3a007cd1f0026029404a803318fe00bc69681b9001e34ac06680c91a6a348c096803f1a4e0dac2f8826b23f634ec0238d24807f347c0198c7f0026003c69580c91a4604b403d8d2d014a43b46928023007e1fdc02280092d3900fe0198c7f21da349401180131a3e0324691812d019a34d40dc80a5005e095c8a795e103fe34a4b5b86d51ba9003e03d803318fe003c1378263022e34940fa8d26801f004c052803318fe00bc68f8d2d0372036489a872b223e1eec36880950362349c1b585f10e4e11ac08c80b50b6a00fc007811d063a5b4469841b1806631fc0d881ef8046078669281d583ea004c047800b003906c668f8d2d037200cc63f802f0026029489480d98026023c005805d1a52036469281f7003904661b58232822f004c049803318fe095c131824d1a4d0366696803318fe347c099803318fe002468f81b9002602941b2811680f734b406c8d2700f6002c02e8d2903fa4ba400941178236440caf440b5802634d494d80cd2d8101ee68f81b9006631fc1ae807b224e34aa023c1170f7644d488c86d10e56000c00780470476102c2da80b4822f004c0668d351a3e02940198c7f00ba0024694811b2722422469786d72b590366118837080f74c640094019812a0fda009c0131a6201ec00c84832d01006600c80132d65006600c8d270082004c698803b01b234b49468d29022e01ec68f81bb1a7213d4278859d0145045e00980b58ac634c203ec1ad1a45004e009808900f5004e68f801300320fe2009c07b023234d40198c7f002602d400c8d2705d2098c0d8807d1a7a1b0c2028d2f03aa045c8978d33010b11d40424117822e347a0eac0191a4e046469a81b1006631fc009826305d208e488686d10e621ddc03d80b5008a001c95f83f31a46136468f81bb1a7211e49e341b18b7e04d603e8d3c80f7004c00c8d27006601ea08cc3e50026006469382e9006631fc13180b5008248bc0f7840b08c634f436185b5026a34a418380a31a3e06c4403802f0f7644d48b991c90da21cac002804d023208ca0d8c1b903aa34b209ac0191a4e00cc63f801304c60ba423180b508161b0c2da922f1a7a04d469681b11a3e07560dd91df1a7106c600c8d2703e60174231803318fe102c00982e904c602d401787bb226a4724368872b009a08cc08c8d1e826b006469381f300ba118c0198c7f00260ba413180b5005e1f6489a872b04660dac68f401980320c2469680d9877e004a00cc039002600cc63f8041003234d48918d33026a34c413c80d8826b006469a80390082466206cc0191a6a00e402080d9232634e206cc0191a6a004c0198c7f01b2104469d807d1a7a59fc176846900be02d40198c7f005e44d489881b105da02d40198c7f005e3a8436880410b6a4b1469295e9024a44dcb6940d988d2017c00c8d350072004c05a803318fe036469d807d1a7a0bb4b3f86c722e616d401192c51a49036600980b5006631fc02080a308f634f42db866b2cfa1efc30440198072004c187803318fe010400c8d3b04fa108c05180d903c234c43038d3d04e2121c24082551a7234cc1ae967f1a3e139432792c300061ddc36d811c81b300cc63f8d3b0846004c33a827d0016294411f90828033004c187803318fe006469880d90b6a175469e967705da19b409a8279016a00cc63f811d000e009401187db1a5e34943ba85a903ea1d1411482c7063d04d63368463006631fc20580b50da21b6c3b687890a99036600c8d3100260c3c0198c7f00824b14692802304de047436c87452d42036412782712609036600c8d3100260c3c9628d25006631fc1378023023a1b643a296a1272a34f2021c2e703a90066009803318fe17640468d3908ca4e2469e820105da09541ae967f20fe34cc02f91271a3d004e0198c7f1a56004c69d804301b234d400c8d2705fa176409a4019806631fc13380d91a6a34ac021803b003200cc63f80410422349412f8d290d9a1ca488b825d01460c0417f8d3d1a5a119c8d7425d83e609746958043014211f42428d331a7a45943be425f84ba08dc695421181b234d46958043007600640198c7f0082084212ec0d91a6a34ac021803b0032004c69d803318fe010412b829105163494693821184221b4488696cb263a34a469e8485230d08460198c7f25b659cc8b340d99a56413c021c04301b21282021c0d91a6200cc63f80411a6a4b6c20582111a52460c0218d26842308446998d311a6a) (q (ReplayFast.packedGroup 6 0x2d8c2368b5b09e62d4435085050d66152425193ca88db13cc5a886a10a0a2d8c43e8b2f0a32144c4af8b4510d203f4359846d21aa4b3a236cb1716e218e41be846d16d113d62bf85850d81125e0fb91da88d71524ad542f1892e13cc5b88b63165e1254178895f08d62d1429186392b562da4a1084a31aa911ae5b184950c72501ca6d8b6910060f3485e935916d90bc626c8b6303ae0dfc1c28579162e28ac3d99037229242f417883a508d513ce5b1850d165d13c63bb827489330e94a1083a90d5221ec58f449796a2125c5b48b710d42126429086b309472d8c2fa86110c1628ac5978b6d06361254a0b8649094619da24ccb7116c6257c24c8b6d282e200c3dc8b2f092a14642b944e18d421aca24ec1d70a2a15d224cc6a10c161264278906e89331624305933128260c2cb5344978c722dc2239c1d70af111b63088a2a88d74ec45b64163842e058a234c6a719b911862bf85f90b85112e1be8b16811b0234801444986de40bc1cd444781e2131a219c6a509fd10beabf843b2a5110b62c7859105891096400932a87f318b431383ef860e19821f6c78f0a5e2fac4c58511184d0fae2c4949687af1a8461243d38c924f9440085c4877b5784129830907350ede15d8206874f133c1ee43a386660d4a1c5c37506ee0c24154436f86120952194c3372a750c7618e836f0652184455c43298a0e2ad4502832907022a0a194c38b23f20ca4305953887170df454c4389aa2655721bcc4b724d50dbe18e8ab2869354e48fc431d8a260c74b0386110c722b5218ec5130a1a2b4428c8941092a14142fa831d15ae182ca5a8a0906fa2a741c08a870653050418fd19d23f10c7634b86490cee1f8481b86bb0d7250d41d285452b322a72189c50712010c0e2be867925da18a217cc0430d1a49ea178cb51163e0bbe1d49148859f178431641f3878232c20f0c1f303c10a9e12285e30d8a43a41a442a587ae2fcc1e98c1085071754ae9427d8d3a1e5c3e392d684f700eca8b4277870a0df44b24271803652141f0426b81fe4e1a12fc0c325f9097606f801c82f7036c0bd423b81b606fc0bd42398976410211ac549181d08ce2ba93fd0a550846b188b4a840318b41708481262907fe1d390310d9e0f1a0f7c1ef0bee17ec52641f384d23c7a0f7ca4f0bfe29d20f6c5f90bfa29e20f0cf1f04ce096c66541d58b26010a0d9c14d209106c600d822882c749642d7414585660b820a0c337273103ae07580ed01de2742075c9ef01d62d1a09ac47f2559048e2a48c52823b311c2a58c62822f2fa463240d98a9231ca067c6890d220dd205ac3e70b8d023667e84171a09022601c96a880ff0334833407d828a404203dc4b12c1501d618c905680cb147c93f404d8392159a023c2b30c59011600e85930576010e21c862c8083115c22d803f818201c2019c2210c1900966478137028e050200bc30d2561004e06d95c0801f0eac4b1400788ca02b4225852902c61c3438487810dc610bc0038064801b114494a400b8cb21984240862c801310dc916400588a601d2000cd1f002e5b5400b835d001a349c0048d1f006631fc0028d23025a000400980a5001600948768d25004659d40228d290da207f437b800f24d2486a012c033000a00040128012802f00cc00280010026005c012cd2b019e0bb409a4017801a349c0008d1f0026023c00580171a5259d4b554017802e34b40068d270012347c0198c7f000a348c0968013014a002c0fe800f1a42446c0118d2505060b4cadd40178026033469a800d1a4e002468f803318fe0014691812d0002022c04380a505f2478c69e80450da24dac915400fa56e599c197400d800a000400582f505de34b4694800d1a42069c95b400d9a3e0d9c00082ef1a52004c047862f1a6a0ba46958009006631fc0028d23025a02948ea911b2112009401186d71a5e34940269391084634ea004c03318fe1bd40198c7f03aa4e72002c001002600cc63f80c91a560ba4693800504de0782002c0010026032469582e71a520bb469e82e91a4e022c0438d1f006631fc0028d3100121b4481d84d909ca0de469c400980264a6c0198c7f019234ac0028d310816347c05283b6800b00041738d2905da34f41748d270116021c68f8013014a02540198c7f001617941fe813309b25ab481d86d08003347c00980a5006631fc0008089000a002494d40059a460034695800500260f0ca468d2c801b00040448d1f002602940198c7f019a34d4004c00927a5001600080051a62022468f8013014a0254049803318fe0d740068d27001e119c69e80170192348c096872f1f62174200bc00106ba0034693800f08ca34e424580051a62022468f8013014a023c0198c7f1a56033c13196b50e5e13c4951400f9a3e004c0198c7f1a6a4a6c0668d230fba34aa006c01300121c8c69a4009800a34c40198c7f08ca119c69c8d3d0bca0232002cd1f002600cc231847108de34d494d8d3d001a34e2000c013011e00cc63f800b000a349c00082732d55000668f803318fe04cc68f800900fa002405a86d90e8a1b4439a8d1f0366348400780051a4e000401f8d2b00264a6c0ea8d25008234a40fe80168083004c052901b0086185433691211a79002600780051a4e000400980a5006631fc01781ef21e5000668f8013014a024c0198c7f0082017402d807f0002) (ReplayFast.packedGroup 6 0x5a5c01b805703ea1cf43d785cf010e046c1f9808b806e07d4142873d00aa024cb4b86a722b60cdc3e7805721be024481e808b0d2640d41ce411b806e07d4142805501265a5c02b873d0f5e173c353808722b60cdc3e790df0e8e16a409280c7012241849a5916d0fb217cc81a808b1ca20f2c08d82f305da3a0c6bf8f771d963dcc0c3916b23a1046e08d814d21b5046e7dd82e71f29022e142805503ea1cf404996970d4e1ce4add40878116021c01b828500aa024cb4b805703ea1cf43d785b5024a0d740639061269645b4163881b0e4a04c409083f1078a3c4c0a695b31bda16a40698ef9023613c6278870087e340847868dc1029a018c70941218116021c092835d09be0484380877707e24c7c2038ff90b521eb2098cfb51dbe1fdc20381308e4b206c01b828500aa024cb4b805703ea1cf43d787fb010e16d4092835d018e418417687ed09be1e8420384011f4e16a439247ed85da206c01b828500aa024cb4b805703ea1cf43d782c70b9e1a9c1ae9061269645b44a087390fd92506142805503ea00dc049969700ae1cf445b87ae9037206c17687dd050a01540499697006e015c0fa873d0f5e418472288b7829a223630595b28fbb00dc142805501265a5c02b81f50e7a1ebc2e786a7269614143ee481ba0c2391c142934b103521f60fa873d0f5e173c3538869a6961f7240dc3c51c5d1fee163828500aa024cb4b805703ea1cf41ae9061269645b4b1283cb0ff60fca403cf13078a3eea3fdc7fb05e60bb47658d7f1ef2018c0a68df68ff71fdc1738f951b163b3c0a680631bf11fde7dd8d9b1dbe05340318e0487e741841f943cb850a015404996970b9e07d439e86a70b6a015c09280c7012a418401b83cb07e70fcc71d82e71c8d0fce83082f305da38e21e5c08b010e0d7426f81210e021ddc1f983f10796101ca8987cf088640641798f8c8feb1fd47d782f31ee91fd617382ed1f151e863d081208fe706b40dc8ee68fe3016402f8d568a6714ccaf8476b8df21dac1ec40b7815a02dc6b647efa06613523efc3c90fbd1fb66ca8ed900c6380a237c05b08dd1f8e3f184e509ba3f1a3f1cfc909be3f623efc03508e244ca3eec73902a91f6e185824c8fb31a9c3ebc33706e91f461e083c51c791f3e34987cd89760072363c68d0d8d1efe0318dfe8f6307040f247af83ea4d243d6d55b04551e862389686826304c426f96868f3f09cc9c14797a3ee0284025478f8b161e2636983f88f0f174c40190bc8f0b011c24092528f0731bc2a58c588f030f9c370477d959a2daa3bac593056218a23b9c133025232323b8cdd1027e32523b6c2b305bd1d9e10f835a8ec30f041d283bf1a164f523a7d40b18e904660dc836b272e04623a2cb8b17860f9c5d747438aa62d2a3a0c59328a11cfe3fc947524d51b5636a90728e6f1cdc785856b1e211cf602a809304991cee1b38e4e8e7300dcb0b47378ada3c4239ac4b709f91cc686490db07691cbe075891d01e22582396d0210cd63eca395c3b528d6232a394c33721b61a4c393c4cd07c11c960fa822b0072578486d801d02060f82391cad3063a2b6a390c05d00b2360a38ec2b31ca11c3629a938b09a51c2e26d84dd1c911c26345868f0bd51c1e03884588e0b01bca294703887248b237ed60b0d1a49e237dc50d095e151c8b746f58d2e152435e46f38dea1bcc5588b3e8deb253c4ac851312a51bce28c851516491bbe2b185028ddb147403d46e9a1724982373d0c525210196a2880648dcb4b249fa46e3aa2600742c993028db7158c94346d98c620bc2132c68f04c91b5696892f08da7195c91646d1819e0c2424c46cbaa261b2a367c3a913a51b36109801c8d971aa487e9522814f029c97046c781ca4e1a33ec3a90cfa5552362c6c51dae19ac78646c58cea19a476f46c38c722ce2360ca550c72295a352c6850c72179a342c68512720e0c516468587020e144b0466396be074c4e744f389e6228a32dc58b0ca71844b064607896e181c29d4651979618cc5e8464f8c9e26ac31989ae8c9f18e431889a88c972614317c639130d185631286928c1b0c8419180a28c1326940e9891c8c0f12dc27d4605a05e09541858e508bfb131c3a783a28be30ea4aac43538e9e0d4a2f3c5e7144e0e0c49945e7870a0e044ad438f87520e3a2f1c68b0d22054a2ebc4af0aa6139a1d6c3ad2199174e284940683db17ec0f6411985ea0462098c1312ca9174634c94868b9b1024b2545c78386079a2e1c52102ad170600d952a8b7b1a34a7b425f806e097a2d7c1fb2bc9167624092088477065c11d458580b2579a2b4c6112b3915861a294e088df11bca994559896e55fa2abc34306ed155634f93f08aa30d04a51454d97ea152c5ff452fa0fa411422c451f817a4dfa018c03103721bb228dc45307bd128e0e2928c89331a249d0408d811a33f42078407080233ea046c08d0932106c2098d0289333f8c2108cf6811b02347f2446d82024e1a225c10900c90bc65b8863b0c7a4f2c59b8a93165e2dc45b1849508962db432c85fb0c921a5c2368b510a960bc4251902c88db2dc4324846d093219dc187831b14561844110902b204a0a84290904889331f8481b84992569112e5b88b63092a21f4305858926b200ccabb83cd07b628ac00e8b4529b62d4425c9525089513de2a595aa89e7238cad1446d96e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239e01b946c91bb00dcad348bf806e571a45bc0372ab522ce01b9568912f00dc9f54559806e1562449c0372601224601b951c865300dc194488d806e545a443c0372a25220e01b946a90fb00dca6c4873806e5112436c037290921a601b944c90af00dca2d4853806e4bf2428c037230d212601b928c908700dc9594823806e48d240dc03720ed206601b9196902f00dc82c4811806e4102404c0372085028e01b80a28ff700dc81947f787062caa3fac5e124a51fce319863918191fb63208639157d1f8e21c853e8fbf482c29f47dd806e01bc6de88852b6257140d247d987060e0449347bf80de0b823d7c64510111eb68008ff10a523aaa167c03724f605dc21c8397059d1e86159949d008d1dde1a282bb07351dbeaa8876d817e0caa3b4c487234d1d8607390c88e8f41fc29d401d806e0072022c03707be49ec0bb80448bc300dc2f0474381f61cf601b93e08e7700dc8e1473980d21db20b1c03702c51ca601b93bb24c60abc3e64725aae6069a0efc1bf032e077a2f1c0372a31173601b876d0566011c315868f2c9a00420d5c0c903550c96124942e83d332840a18e2c83c304cc0978cbc81370894975409999a6331c12c8ce4812f149c21e408f9fc23d5c2dd8fcc80771f8c726403987560c4a01bd34103d200dc45f8639116500de01b81e903c200e41be860f10a218e442b40398132025c1dd80370756178c1bf81e9013600ec01c8661011e242441188dd06ce32b420783e71ea21484473408f8756023c31c88fe811f00e404741e9806e026404b83bb03c2026c3089433064a19841d5803906fa214c047c64925e6237201bc09903c2026c0478039006e07a4308943310860cb419288930cc217320f4c7250e52220c04d808f007600dc0f483e109420232394c5211032221a0f4c0370a4639940ab810903d11c9640888830136025c04784a1102e079c99745cd8c924d146758f4a864b225c1be885683c3026404b83bb007600e439281e1064a17342f184110e0332b472445e3807200dc667836719290c9601d8039006e178c1b283631926104471941e18132025c1dd8701007200dc448872910860e040f08ce910da089419247298132023c01c8037053a0a7c110832a8e4b1c0444188b306f60df4439856910911c0631c88bf112e487c1d589090bf2173236fc26119851afe7118c97025e32c22f1c0390bbb0d941b18e368b9b00e42c1c73b1ea913d664f868d24d513c62c184f489db18a415a447189ca39b2137c26f19a911363f18e4a87e70aec1d043f1856649d41cf868f067e0724889925287b312cc81a43998d260e64af943c98792345447b900687970c142f143c9a69e1734684436d941e0e04546435387b64d7a179d07d24e10bb681292ab200d0b9e29086a129610a167f08fcf0c363e120c4d4c72809061e2c681f50b5906160c28189030e379a0c2c001030a35aa13ac6690cea3eea098d0ad0e862d52090c52120dd046e78a85712045001e01b81f5050a015439e8093012a5a5cb6e81f5050a015c01b955b000d018e201964880573ff480583ff203d001e0319061050a015406380950056024cb4b85d50c8a07d439e86a706ba02449a5805722da089c163906f0cbe0534290966705be0acc994856724160a8c92e853f06ea0cc4003811a81ab111c0788352800f09d40988e1929ea001c3e883c51f4604842048f9c800f39d46f08ee71dca359406a800684eb0f041df8edd1daa102476b411b823604c63b08dd6823727744ef86be8117402480e8409204d021e78183c51f59018e0fa82850e7a0154282805701265a5c353802b0bba21a2015c28500ae00ac282805501265a5c01b887c80570a1402b9061269600ac031814d1f560f1477f4063850a07d439e805700aa024cb4b8037111a1eba015c28500aa024cb4b803700ae07d439e87af22da4d2c83080c70d4e173c045802b00c6364c1e28d6a80c70a1402a80932d2e00dc02b81f50e7a1ebc9a59061014a031c1ae86a70b9e018c04580870056046c09280590262379c78680d308e244640dd87f31e120db43e7959b26a904c602c828500ae04940fa873d06ba015406380a520c206b41e28fb51c0211c4b29411b829a3ecc1e28f06811707d42d48729045500ae0438063006e0a1402a80932d2e015c0fa873d0f5e16d40529061269645b4045802b111a05341e28d6c805707d4142916d0e7a015c9a5906100aa029404996970b6a018c043808b08c600dc3d785cf0d4e04941ae80590056046c0a683c51bc6034c88c81b903763b8477a836d0be613b43e7935482370f14779402b84ea00ac3b785970dbe4674163920e8117022c0a68fbb1db236547d481ad00b20ffc3ef408b824a0d74ad98597011600046b18d8f09e21f9a045c46300b200ac7698dfd035a594a043c037050a0154049969700ae07d439e87af0b6a031c830934b22da021c0458e1f1a82390c722814d2b66373c2d4818b1c7e474492082748057113401583ff079209d43b483d881170a1402a80932d2e00dc02b81f50e7a1ebc45b828526960f147144087a0c23904142934b078a3892031c28500aa024cb4b803700ae07d439e87af0b9e0d74830934b22da021c3fa808b058e1f7408d812105da36cc8068f0500c6053470641219f563b546c8814d0f7d046e73082ed1c81021e14280550126) (ReplayFast.packedGroup 6 0x2a567d4e50a792b2621d92228bef17dc31e863b0c722b222fbc5f715fa190c60f45f78c7e1904567411d98c204742fb944898c304742fb8c609e132524782c63d0c8226aa2bcc4950af13ab68da87d49a6734cc61e46078aba181a734c9ab07aa2642687c5291a1d38762c787eb8fd6007266dc6330c6229e2485c90b091e125452b490b94e6124452948af99ce3ecc2058faa8b774a9431641e9a0fa4aac93841b783c206dc4858cd10b6e336a0dbc1e1028604cc71285bb1c3902ae055854d1cd23d9c1b388ae815707a478281b7195234146438ce7193a345c05582e908dd06de2058ead1cb640247d581b722d13c167d98d111cc6400c759901d05d248fc2374ef9a71e234a77ac97f041f18e44c140498092083a005c00b0c513b9e67f93811a0d3b96469908320ad234e2f0862884df09bc4698cc904c63caa137cf4704de3c72641ccc91e72102c79a490b8b72320a130c90b04c2099c673490b99aa09e47a3436392160d9c1b18e4a9217242c7a841e999aa3d742058f6283c307840f44947935e18f44a34edf88ee012a769d1151b0d340e00e821d07c1008613c827304ce3c6200fc021003e00021e4cd030791314624183f697d30f6c24d427584ea40ac7dc866d203d045e5f48c530aa6045a61bc0a12259300e61b8bfb17e2141c6014c37986e4fbc2848c50986f4f6c61b4ecf844a47a41ad4ecb82de007275dcf9125ea540c0fb801d1166538ca134eab87b658e401b4d7fa43235fa750c1dd2ccd38de4598e3700393a1e31b8631152939ce8b691fd05c505ee1d0964d02f53996408886c9cc322341ac4ac589662b149c64e4f844a35aa724ca770c7229fa4b2c96d092a2592723c8fd249220f245fc1cf117d390e1888ae49c833e440d587be9c7f123c59c4e3b85c2510c1714e39820223fa71bc16d0fde1caa397d0ef2bc249322cac595021d03ae39780eb132138be24a8c189c5b2a6431e8b909c4718f454f4e1f85fa0952477d3ed11dd22fe0eb89f88fe3028445f474386721d0a3cfc5890da9175e34c85d68c3f1a3430f43258b220c92011c0230f3d171e06585c68797016c3f8439387260f2a100c2010c51386601790f2885f12dc21749cd85ea3db2448c8911ad5194632886390c622f2248cd45d1232075c4fb48ef91de2732607c755181d01b6036961a9c27087c3b395a90676384c8f44e0d85c638341704e138f7e3e44706c321058938167f98fa90cda3ffa700c321053137de8ed85ec8e771cec1ad472d911a37da13ac2750e5937f632385d09bf30f9472a4df7916e006c39e4de3921a375631989048e871d0c8644a09862e28226e7c63118ed370e1ec83a09b3711ec32f41c5838a444a6c9d44918c1363e81782dc82eb05d46c7853f0d223c926c7c1750a81205e19c88172191270e4e1829e823b0474627c549189d35fe38983589aaf35ac10a8d569ad722341ab4d57911a178c1ac4bf78b222fda6a0caa90c862e7269ec33b16b5340e739933d19ee10546814d3b81b6232a69cca030c8628ca606c88d16b60d6255ecabd181a18dc55f4abd8c6218f455e4d37a6fa2d7269aca2f0d7534ce1e88c1e9a63262c2f54ce58b4e3392697c0950655093e96e824e9a5b1624a574d2981820b7a63ecd2918f933ae25c8cea9a5712d46914acb8c7a18ec5654d298c6218f457f4d27935e18dc4a44d258bea33f69288cfd1a47085c00e4d21a932007268fc5532169093e12782fd05b9346650b863714fd31f663e863716010ca62c4832923f134562c48c269a174484a604cfd8b164f62457cdc31a2e39a44578eba99f70ec41b84ceb8d524b4a672c4c90d2533760e2917899973edc1df8fd8998f055c9a58154871716ac343868f0d1a0e2a661c3db06a616ac660c58d135132b604a809f03c9325e04483768b2b1654a784c938b2a4f62647c1cd11f132361d488f898ff0acca3c4c6580c20b7a154c0cf05513186a4f8c6098c74a7c315442b812210aa624c2b50e49311e0e989b6984f1fec4a04c25ab6a1ff2607c3cd21512ffe1d783b101452fde3468b5b09a52fd62c888b696db1fec5b64b718b222dc25f5c567038e15025b8c68d16db26a42694b6987c2115a5b1c2450d4e4cd25adc10300392d56124957c8dcb15243724b51910e1a4a5a5c33721b6205e40b8356968b0f844424b3781b6043a2a6c54d0a92154c5fb4a8780de068a542ca8500de2a1a55cc7ed15723022597c6550cae028a595c655262e11f49164b1fa10208aa58bd2cd05852b461ef80368fb31f6450d8385129d2b361c08b2c9563086445b4a9381264192543d28f09a612d4392c72503492a161ef84d694eb29d41bd838312c929d6583837f129d293e03090b294570b741708a27817e0cb24efc29d23ca0a623f7c1c529b900de01b87ee93bb00dc9db49d3806e4f8a3e7c0370f9d1f3601b87cc8d8f00dc36349cf806e566a3a0c0370e81062601b818880cb00dc03246e3806e1b8a3b1c0370ec51b3601b86cc8c1b00dc30649a9806e5142365c0370d951cae01b872a871300dc1c4446d806e11b2217c037085d128e01b84a2847300dc11c4135806e04d2138c03704e1097601b825c931700dc9c3426b806e09aa4c3c0372245004601b8010802f00dc00b4963806e548a4afc0372c81250601b9524921300dcb1e48ff806e496247bc0372b91)) (q (ReplayFast.packedGroup 6 0x3ce679c86269f7701bc72087bf1f2236f40d182ad0562036c974832c82eb49f434681749f6308fc1164fafa9c6007214bc1f7052d3eb605084371f46318a7d3c2bb00153e8e21b847b08ad3e7623a941e8023567c008941d2a051da631482bb003905d621c8c9f277a05c40ba87689f331ddc4594f95887258527c5c2bb0c51057e0af92e49eaf3f2c2df8f549e9f02fc32b83470d99051631c8641059e2a5205fc2b32636051444188e71d9e02fa78cd4351e32228a3fcc2b31c0d011625980450ff13d1631c864115291e863228874859f10e402387a10d1a0b3a32bc2b310ea195c703473da1921cf419c817a876f0d141db4f1b847a4e62784c58f1281264e15189929df30e9443c4e498d1a14f260dc639183538e63618b6b0c762cd21dbc593076d2b0602080568e5f0104397461f8902187a1c5c3db07150a9e02082a692bf2b048db478f81421e3a27bc69909ed1cde2a28736817f02fc4af46c38c7e1b0a6abc2b324a65934127cb2f0015091e123824e99831a4c66084d2958b05dc562484d894e2132299c5330c4d1d0e78d8743198913563468e3909a912261fd844109113506a78811295372a6c6a04d379106215c3fd95270039349e69b8b46953718f431d8a9a958f18ec31e8ac68fbf10e464f804707f2121c04f87de84030acc1004ce38caa10f266dcb7916e60f9c5c04c9388723d3c64f4a2b988230bc1f38bf2848f4b741238a2a9843143c8734c198432178a4a3cd270c62251a5b1ccdb1c912b0602091ca8e873c6c668825919c51cf602096228d8f306c360c63b183115a62b48c110c862b6a2b4c63d0c762b02072c0e50ad229e22cacc210c7e31e22b4c63b0d81085634786c6836318f431c8a10828f010412893ad2c1d040e1ab82191819039631f86c0811706c477c404180822d8c04540419aae051c3a1814702061a8419c9085042a432412e86930e7a56a42b480e51eae165459b828707421acc31291e10081307609d8f08828f040c04581471926050407d8c1c9927022c19b81470e7a040c3508f570482496c2b4810f09723d146494f7981261282081c08b1ef2022c0a38f8b0d460cdc0818c1d06ed3e2e35185251eae3e2c6aa473d82061cf27a2c6a91e8903966ab80e49e970c347b94e2f892238ba072c0e506724214ad48f4a9f0b1a6434b8c54983b08f400e40e5983a022c2b480e51f093d5e99a808a81cb051c7ab808b183a1aa419b925b01ca0504087824101be3d1693b95851e8a140a7abcc1d0ad20f7ca5f4c1d9eae022c92d856918393d5e7ca808b1eae085445b86a3066e0ddc14385251aa93e560a3808b0206178419b8f57042a1feca494f8f847a090415e49e5892a12444f2462b887a18aa60dcc6f0c7e306a01fd453007e01c4a2584569f1b036c00e4f859f0a47e27c5c28723f13e1610a8c9300393de67ab821521b63db607d801c81cb0cdc94281411eda090407d84b901ca1d0ca1e4f7784823dca7b6c141047a3db27b9d43d2b0a14f27b6c5e1139d3d9e0038156938b075c4e24f57a3f2022a7a7c3f9115611ec3834f39890e0fe25efc639160319045804aab955618e43208aae85f3451417c903095572aac31e8bde9e1331bc31e8af0938b073c4e24f059e0a3c22217c4392b2610ba17cc2a302ba0be2793c31908720fe278cc5450c8a13d26fbd3d71bed3bb69258e07873659341dd4de1a0fe46d43134dd1819a4814a7e832a9b4f381c6d380f71dd904ee320863915ed04be6f0813b025e37426f0cde102523882782cf050c722512369cee3078a3e622ddc58f0da616ea5bac3ab07522dd277accad283d34f6a30845a8f030ed469e46cf8d9e2dcc5bc878117013b0e3e6853c8ee738841b38ec28ee31dcc3b8421f93be087c8874ecf8142513a045cd570115387eac7958c987f502461f4e138b7216dc7a74d2f8c1e504a455c093012a198220cc08d052600aa031d645084622ac683402b805610646978ff7080e3fa2015c02b00c63fcc2048fe49a5f104c2009006992b03341954c6d83820562630cc6d0c6231ba5bbc295133526ae67a8fd508163f2a3b3c1170c72364a39dc3a907562dda396c2a11c3e0a72045c72d01151bbe1f0845c8c9718e44ba433b8c9618ec31f89aa828f0d6419e873a826f18fc31c8b9c826704dc725813319e504de09b8147192902ae7e88cf308163f1a045c33b015656a419c808b1c263b3c73d40ab81560cee045856915f5087e0498254823b0284697408b8116087c3b3811d23d1088e1118143025e3252111ce21026632ba08ec08b015756a419d8c0c811731847ab888d06b23c9c08780df01b649ec111821507c2078c12b811d2966022c465839d0892024404f8f2522ea3c548848f39221e158c1f6807d0155022ea59810f01b6037c0f183b51e8a1bbc1f6808b20923c62377c6a109fd047608780df01b649ec29286a11c3a1bbc7a2850320a6424c038845c81170fb411183e103c60ed40458b731c963ba40978ef4811752cc111808d221e0a4c215808b00561acca3b811c9eaf31847a5c2230bed1bbe465809f1e4a1bba7a2c563236a41fc0508c629e731caca8a95209e4f318410a8c0c9e3f14344b64f1980fa34f60078d3c9e2b0274048832a98c30d6c63091e89a7b157c4bd8fd898c30d5c69e835a95fb5334857829e823b047408b42bd857a) (q (ReplayFast.packedGroup 6 0xcdc351831f06ed1e6600a8798919f0c6c1888a948fe718e453947ed87021e9a3ccc7990dbd1f1e1c08b308f330e047a2474d8a4612cc947855113511d2619b91f9233a0dda39cc385070224ea384d19f070624b428689268df71bec1c2838112b11bee498838314491a9600a86a48dcf0dd4a9b83768dc734f424d46a58b2e1a9236fc6390c82285a317c101034d17c631c893885531a8c154837081ab24ac48780d5124100862f880210dbe32fa2f8c26d04b609cc66643af867e493c93a83af0546355c1918738874709141b842a382da1782030c5f10746082417182dd00c20a8c0ca925523a517c63a4874d22721c5c8e98195054631922cdc557003913060cc82de86770cec7e481c686773f2479340459ffa215a00ac015008a01042cb828787064f2a107c245290251fc1b884991e961c2200ac597002a193c022c04500820cec107859b0f8e18e437d828707062cc2143c2870d2e0f5428b863f07062ce40eb814516ba1b9c6934145896e05149358b210a8a3232107c20f00890cee02280150082083c2cd87f30c7218bc2bf8597130625844d285f91cd21a5c289867f1e0a0cec3fe84c1133e12dc167926b0be225da260c4a90981166e28e8ceb0dc5083e12294b30c1e163cabe84ef1e110116022859b041d1306977937d069a1e443e185a0841f0054020820f119e18e426086fb87062d92260c383166213045a9428787062dba107c5970fe618e425f89831cd226945ec8998808b166c02087ed008a083c3cc820f008226b402080151346083c31c85190706075c5ae8b532ba24cb4a84420f808200544d1855f12f6083c143863913490a1e2fc857f002a0104580863912c2266435183e70df60cc41a683fb06ee3cdc143900e960318e44cf49ad870618e45b249a38fe6233e1c1863916dd1fce31c89ac8fdb0054020862f0f8f0e0c3e2c639168d18be31c8990808b005435180410b2e01143174799870618e4598462f8c7e18bc1c186c28f2742945b240458966071c935868f0856419c1ba804521b1167e4d18b608b37183c2c795908b2b257c4ef44c187aa2f62255cc2b17de129624a84f688c330942e8428b95de42a200ac015027716543e340158c72165409d8041002a0f546058bfd180a2cc42bf869d0a0e166c2cf84c1041b1ed43fe86d4802b0054106859502760f3482c8c39185e2fcc28684610f66152cad18573286e27ba106d059027618e414583d50fd904ee2ca87c70c7212ac2ca8041027630146298c7316ca129c34e90ab0afe17e4106413b8082416425580150b2a04ec25290730a0a2c042bf85f916622ff43c987f306620ccc1a78bd318fe2352252c04120b212ac00a8595027612945804793894e1a7497744a58afe18cc34b84a516622ff42538507119d12962bf851317b22d4c62f87990b421f143c99491088e131c252948313ea039c21c926b2a16475ca81479997b2317c28986970afe0d343cc92ef059e520a5ecc5130d2e0f9c5ebc54b21691e6628986970afe19fc1a8834d0f32131c977908b0f161294a418c5f27ee2f6489c930724f52c066058c5d20ee144c577c78b0eaa40dc3da86d58a96523c8a4413b80822f5c29090730c7204ec58085970c823d1457d87ed0daa1de42898f27019e19fc57783a50ffa1bd25ebc6390082190409d8f450fda2f7c57285130afe17e4253869d119f42a4106c7910f261f0c10645958d460914a5a84ad8c1e155c4c594ae854b0a9457d44ab802a416425584ad0c7230e42ca87c79e36148436a89ce8ef31b54a3d960520fe3ce22cacc4117e617e42cb8a2b185e1184286854b0ef21ecc21395a309162d144f7446198821a5c3e3903717e628ac617846105de45243228c3f1df22f5a256c639051512ae82c86390c1e52d412286a30c66310c152c58f295d0a2e3208ada841b16841a686f0802b416400a86390549005600a904284171484ab38d5505160a3414382e302ae06740ac411f891e536a00ac597183618e431f8be720b2304428988d1119e165c73d80410d860f8c092835d20f616542bf85f90d2e19fc3cc908b182a14846758e57002a1b347984015841a082c1a692ef095612b400a811ea117144c253854b21b941ee3518245296a183c2c78c150bde1a642a59612a0ef302c62e90ab188141ce2fa8d54a0d322acad7506589661d040e3d26b193e010c93d842b038e277282cc5230d46413e7fe8b6ca097148ca5950438b2e17da567c4b3159d318e083852317ca2db45428213055e532a57fd26b08723ce240acaff15ea42f457147c1886e318a18fc041063d19fe3e087550986131c33f88149e370d0478d406580ca4f22820c34104924e6281dd3cf05e140ce469862d0902005a818c29d05420904816c32b20ba589a80fc2b11f5d1fc63f8941ea0371a9c44383748db729441ea8a608d971b2c36d501983a615ea032c4b10aa2019280ac2af29dd404681b94389c03090470046db8772561404f86da8be705b400e45cf8d4e0cdcb3180df28fe0dd42ea85d90b9e17ca801d0eb06ed040e19b8102a0030244a824ce3ac4a338c3164ea1910e0dda67dc1071d411d2e67d837123fe0562341c3b9019d13063aa874b0f821684341834f09821fa27fec341047b08f41bb4ff980de55bc6de4ff785621efa7f8c22d03ee46f27f1c16d07413f262f0816f24f5) (ReplayFast.packedGroup 6 0xe04532420d836218f48694063807e1a8c10782e70c22073ca6286b30a0a018c1068ab70c7a3012106c20d18e62bdc6298699187208f408b84f10c6e31d2278d1f30bfa0f7211ec3e7216a0f3431b91f318e90836106863d15e5083634b8ac7297a18f456f8ad315ea0f9c8f985fd079a347c57340638d46083c30886b30a0a00fca6281cf05ce018c11e8bf318162cc45fe88bd157e230425386990c8608340a2875501d203cc1a790a9095313c43f4423d807e083c30894c500c61a8c3598505039e0b9c11e863d157508f63248abd0c7a47cc55a8ab3079a1182031c03f041e0b9c30881cf07f61a8c35994c5047a14140318c4118ba31f41068c0f23e5018e2828063095215a457286430c6e30542fe8c5e8ad31a5c2a585d32116200c3cd86bd0f6e523a254cd5b0bfa15a2031c6970a0a157c08b8063189630bc57284a90c6e317c8f983cd110e130c3c5901106e9018e28280630ae61edc3cd908b2a1230c2031c3e7201e122c20a806317b2356c4438377000e494211ec6a3041e18443598505007e53140e782e70c6218ec31e8495047a1b54378c54b09ee0a941d28c7d1596162c06781c68dab2b0c57185fd8b1649440e384bb1a450a962b988e3282d08f6318863d092a2b742b987b50f661d5481b9417102a2bac56b93f923e5083e60e803f041e14846aa94b515724f2400a823d187a31e4289869715f61de425b80cf0932319c1d2828d0a92323c0ac423d802a125457d863d0ef22be418e84b7019e1a5c57483a508d5083e11e8c1d1572005426a82a5041e17f463c8c590f0630f42e98e5d0d97200c3cd87b70da917f600a863d15aa2be43c38ae08a57174c401420f8c1e083a152c01509aa0a945b58c590f0630f463394830d3208340a285d315f61e941a788030a561bc42e884290f5d0a9600a84d50d4612542fe860f048a0a922fec63d15f22b845748f8509ee19241e0823489ab144c9ee423d983a00fc55c823d09aa2bea11ec55f007e148c8258015047a31e462c878307ce14341fd900889ab148c9479065293508f624a8015047a143431e8ae0847b00fc29186a3002a135419f823d16d91356555863d15c20ea427b403f8bfa00fc3e18611039e526426a8983056a16bc47f89ce8b5f12e4365896289ab00fc3e184d50d4618446d544d58d46184435987ed09aa16bc1ed83a71c3e40c23fbcb4d0706265a0fcc98507062cd201fc6a30f8600fc3059337039e55240fc8c96839f1a8c3059337048a155c691403f8f8600fc37d859f0c2235543c98649039e147439c81150bf6260c32c8e170c7a27020e7c03f0df61f0c3088d550a4a1e4c2cf86490df618440f187ed0b160fec32c87390bf63c5c80983e7132a073c4f847398fee25f201fc03f0bfb1a1431e85fc8e131f6437985130702268a2fec7390bf903ae4bb8708807f1f0c0f186111aaa526401f851d139e04542c580eb128e274201fc03f0f8618446aa8525067e1a8c3f6868d0b162b646118b02807f1f0c3088d5503c600fc28e811501d627444c1894783ae251a4e8cdeb1a4a19644a38ded070640ea4c1c61119f900fe3e186111aaa00fc29240eb938218f4075403f8fda162c4c18b0307b600fa4c1c68d2b123ddcaba47ed8c22355435285aa8f8700543e147d796be0e0c4d047c39e0a0e0c547863d16d51e6628a851312fd1b6e28e92d48d87346431e863114291a9635184c916a119fe12595828bfb247c1c18a00820717f4081467980de18061f092fa84d7041c13545fd870217f22d0c5a107020e144a845fd870a255a2d0c92907062872081c92f0706288a00ac79902062d2c00a414591aa0f048684061866e400c3eb401582061a8c00a85970d4a14843598613028a41040304145802a1fb2030c6a302061a9429086b30c021e6403086390e7e1f1c1c08597002a184c2fa863305e2163c2fe93d916420ea436d8145039a4ba4a5241458d860f54289867f0f221d543e187b50b424a4433c814516b919fe36183d50a2619fa36dc6c30e7e0f54289820904da3eec4e881d3078e1d943aa867fa922349c33d81448bfb163c2fe40618b2e005430985f50c7228b453086db14a2144c319867f14fe03943b2858f00c229242fed5670baa494a030ca510a260ea403085fd0fe7039c663406184120d447dd89bf03a651cc03046a58c02005435287ed942e1fca352c6a513061fb431c8b3915de1f1a59cc38116a52bbe57793f29307260c3524b0187022cea352c0150d4a295c31c86db051629a252bc5070a26292a352c0150d49285e31c89af87022d924c1c6390e7f0e045a346a58c722982300c6a30206148c2cb80150d66184c1a4cb71184e092424c855084d7148c66341038f321a9486d91f90432040c39f8a5715820cdc1a48e1d142e273c13581e30c72260c300863303c226ba50bd1f90432436c12e8015142d0d2600a834893070e144c14a57802a2c043cc473f802a1fcc3cc86a521b647e410c8015020618e412e80e70b2e294453086db1272144c26381d70eaa1ed41f086332a1a4a4453f8a570e7e29b2580d0db23f2086419b86a30a4a1b9c3598c190b9d285e2e7826b2a6126b648390c51841268e1c1892a82071a94081879893330e144ae497b94420e0c49649778702467a493c38512a917de49a83831451075657d81d50bed1e663cc8597121f)))) (q (q (ReplayFast.packedGroup 6 0x247209dc4950c62260203ac075007e02d409d8521296a3554122820b04ba076c0ee827d0ef25814a3d907f0906028c306939b234e09040cc837107260b7a13ec6d10d05097678d815902aa0a54149828d04ba0b749cc83710ef20e4a122d4b5279214846758245195a541c0e181e5009e044c2e141f9837e177a09dc0150efa18ec0fc4075807e02d4022813b00e90916089815480eb1aa400a807500de3fe4a68941f0ddd01d63eb898d0f3204546f78075050d03a686292e680eb24640f187d70efa03a46ef80750c1e2cac6f5804b0cde379a03ac77d134e192434b8ded046a01d44ce40e98cce19cc3388ded1bce37ac23d860f11561282022c6a90a3a30b4a598ceb2792011408640b5807e02d4019822107461a8c30894190cb65834a6286b31c02562c2be868d079a0fec4369589074a155c1188505007e03a41228c5d18be2d4c61786970c9a1aec3fe87550986131c223948301ce27d49458f72848b1a6413e82450f1640dc8a4874f0d7509f634c8c39187e3104515914910021722122c505215103a61d28557046203a413e82450bf618c45fd427d81e609163188c5a81e71a5c1e940e9874a155c11880f30ffa1d5485480e9048a17ec2558c34848b18c45f840f38d3245249f2853118e103a634c8659187e1aec8098f431cde1ff43ff84e30fd21f241a685c5168502d605a801501d20e2405a8c13002a02d436380e9016a03cc30794b30a0a09f2079c54b002a02d412280f301d212246038bed0a0e0a92079c0e9016a0054079838998de31646048c1f1a66047c61e40f381d202d400a80f30c1e52cc2828c13002a1b1c13ec699002a152c12284f70ae60e943db93b108d21e6c6fc8bd4848b38bc2498be281e71b1c37b8c1281d302d41d1904b0a460054a4d80e918263162074c49b01d231bc6048c7918ce14341c440e981d21b0431d850d17c503a62af8d9301d240747178c0681d3157c6c99417203a200c71787b917c64ed460040b5874600fc00a827d016a31bc62c8c0918c609141d38c3c816b09f401f83a3002a318c12280b5189a30a45fc8c550a26125415285451b2618c462b926b087213d4346950308f60fe205ac03f04fa0e8c631824500de14bc0928257002a0d740748b5f180230cc6358509094e17ec32483e7016a2f6c1d78659201a1ac480940b587ce19242fd869929da0ea43fe87ff0eae1e6c3e4838f23a613ac8b880b481d300fc13e83a318c6091422280150d32122459688b51162301c5f68649217a141c253814508c21ff407480f3069e12a2244c54b002a00fc26a8495054a12241d78dce891312542a582a509ee0ea45ee427d802a17f4122827d091109163518245095909f600a803f04fa318437b863118ad09f613e8c4d18522d344f98bf918aa144c0788495031e0a940ae85450fc6364a13ec6f716be30044fb8c3318d603c428484a70bf619241f384c50f221e2c3e5827d2656364c2be87de8def1bdc5f689e302891bde2a5849509aa0a9461d89fb26f62d9a2fec6a30746148c827448998de316461e8c09074f17f463c4287850e193a1d1c03f0746088424486a30c2250643cf8ffd2c1a573c3598e010d1a0e9c29288ff2b1254d469b83b88747005439187d70efa07e424980150fae1fdc37b877d0a9613dc15283a507451c8e00a803f09121f5c3fb86f70efa01bc29786a30a961cfc4d38723217a19244c687fd1006129c3aa85d327821314094897e8e7f1a8c122860f231a0dda391c4891ffa215c00a89a7002a1fdc3eb854b0efa00fc244806f0e460a940e6848b034e133c44244898f5e1cfc01f849b0066088435186110cb63ff43598659272614941918073003a383443d8ac517fe157c24447af807e1cfc3cfc6a30c22506435983db0a491cfe00a87d70fee246437b8723802a1fdc34c87d70a961df447c8575074a1ecc81b90bd07470e8c4d346f78a1a143c4bf46f18872416a36ac97b0702249a2fbc5f7070226621a1c3432a591b2e2c5800a8d871bdc3f3456987fa4022278c5d310060bba1c4d5090f3a1b2a166c88719c907a637e8d2b2c1504c61668f7480c7162c64f403f80c600fc09887c714a104c6031803f02620e0431e8a82826318f45024121959a293201fc063026200fc4d78a72807f04c401f806303d213c419381210ad214841c4879f0b620f3444986c30e7e0e042898a95119e2d742a494030c6e3edc2148f3905e11b0e1e68a6114da144ca0186c30852378479c85008ad31fb436a873f07022ce42b48b6e8dab29a45308a7d0bfb144c2b444f1802a0db20f4c13100c600fc35180150a460c9c1b6812109e24f2408b855f03d22ce41c0850d119e3eda0f4ca6914fa14341f3900903d21b0a1b6d3fb16d504c6031813106d9048630581210f850db631e836c841b45fc5af4131841a018c01f86a3026217f429086b30f3e182c44986d50a2618f439146d5892a18f4378838115221b5454546f1941a284c36ac549054917f6098820d092a018c3e187ed0c7a1b543d7838115221bc42fe47ed8a2614345808a588f871a8c30593372a9202246964131841a12540318327007e1a8c29186b30c164f24278855f0c7a1b5428687af07020c6c0988fb68f5f284c3c1c54b05491b565448381141517f656e82a489e312cc4438cc0847b4f7c5a0420d802a018c106420f969a) (ReplayFast.packedGroup 6 0x6ae179941a8277136c2728e6a8113022429194b32696055a081cc831e6610842038cc48113078c1ba83930c1e12c4259808909ae4d84a68820d2a7e41c43ec813b02061b542a386fa81130dd430780890d2213241838249064e06ac421839b15090c1e1ba80890ff60f7c1d1820d06ea12d425884b30d221a34a6883068747183c0fb92f524210c1e3078e41060e17540fe862918910c1e2aa8207060e591c1604393896253441fb438f92960df44904375a0de1a24a6884b5096212cc348868d099252bc1fb85e90616197ca6883f703c6507c22e843d0c5a06943928061072e0d641ba83c914e9022634484b10d1a182ca5784b50112578a1c5c21b003909a6134827f199d0e26510837b146d0dde7ae84dd1c650dce349908101c200721b8c12500ad0db627f8501096e424a1a6c9fd03a631ba160c2b505810d2600a88ca86870ad4aa5424b8496100c20e8cb2866f07dc1168041271d0cc63ef8c92865b49d4347804686071a044c98302805b129c34b854b0a0e174423093c10ffa1ffc40187550f361ee448384e70aea00b43f383e90ed50626258818886531c7415988e711060c343fc431f8a462f9434486b286230274b47428786360c444a441df83be558201dc70b00750a0618d89c68417082c505831714d109f666f8f89080a3e1a096ced11c7a04b4670425d8082578470383092499092e778841119610926050917a848f108c2048cee848b381c17f924c83f3069c0fc81a4847b177c04e81648433293431c8a50841f557c1ce420da9a2507a105c31b1c8505061bf8a3080c3069c0d281bf2bb901164bc8af0807f006c1164015807e011400a8329008a0054030814116960c7a030c045002a0cdc01f804100c2082c10c8e1d16c60e1432740f3a4ba455416f40eb8c522bea022c03f002a03ac0228f6d066e5592075c03f0d4e03cc07580151696082e48780148243048418890ce8243284418b8a7881d7005407591f9007e436c353804118321d22075c015008200fc353804501d6173c6d5411f8d8a3c2c78b866d1db903ae01f8015066e51fc1248b5a81d324e418b891e80cb08948fc4061a3f20052022d0db002900fe00a86a3008201848fc401580ca00fc00a80452aee097402280650d521acc29080ea808b019400a803f008a182c1228348816b11fc2b24065802a02d435380e9007e01949ac860b182e148c1ee858900de4ee412080e3128102d601f8045002a02d4abb8330816b03a43518045023e00fc00a80650d62048402286a3007e02d400a41218b4616a41238e730aae048417f832d0e960ee467d842b067e1ca49b7412185ba0c1480083b9055e0a1a08fc03f002a0114351811f016b02d4143411f802a1a8c01f80450b52091c443837281d3005435180e901e716249ac8c170d4a1492074c0450df61a1435186d5002a17dc07486b30a0a152c85e88030f724ed42d0838b0a4903a602285f70d0a1a8c01f801504fa03a42d482471d4103a605a86b111ed005608f8065008a00fc00a820d0bce04848618521047a03a41f1824b0936539a074c015041a04842f3836d092a430c11e8513041603cc33c80e8823f0194022803f002a08342f3820f024209ac11e828104960f4408f4281894e0834090836d092a14342f3806f0a96536c2b983cd0f6a22143aa86e3098a07740739666849729541c08b34848b1aa41a095770436182c1254065848a0d04ab28245068200fc032821b008a1a8c125c24706ed0916032834304ba0a040328343048a00fc9ac83dd2bc61a9c3058d2d000e092c2c488871282090480d87cf20ea038c33f92750742054416b8cad0a5e197ca0d4281850209121a4c6a9050d06160c28e79030a4b8c6ed4343808a0cc63518286827704eca544287910e1b9a140c7fb13522ca2122c0eb00ca1a8c3058d150d661624122852481d701142fb86fb0d0a03ac384827d008a1a1402287d9092a17dc35182a50a8a152497f810284fb1bec38487d9092a1e0c36a40eb808a17dc34287d90df6125436d86d501d61e0a12ec589048b221c3f54241aaee0072118c9e113ca27e209dcee70816105c7f340b58b1a086c2d84065808a005405a86a9041a179c2908065047a04842898231096e1cd4b02939b0ab6157419f8dcb234e03a421c813a8463005407985e706da08340908495041714843f981f18a92431c973418f81e2051209dc0e5070238e2074cb6307024f2a05ac015008a08341b68121092a083c28686a3016a16d42f380e90e9a08f42a5869909ee129c2e994db0ae618c41d288030e660f3c3da87b70f6617443aa879b0cca199c48384e909ce4c2420286ff06e20dd41188331067e1b242c381f1050213c452340e9802a0114106836d02421254107850d01d208f4a24869909ee31142e994db0c7618c42b98803079e1ed43db854f0eaa1e943cd890709d24c2437c877f08624bdc079ca6b07022d5a074c015008a1a8c05a85e70a460d2205ac5e7041e0db410686130d66148c37b407581d24a42022c0b500ea0b9c01f80b500ea0114354861128321acc28e83dc808b00fc05a8075044201b401986a90c22196c022960d0d6621b44ef857d0a0a16bc4b1910f04620ec45ff83a503ce0c647fc81150686322c0ae813b0f26167c39c85fb01e504ee105813b0c62246c178898f031d082e4cf89910dca)) (q (ReplayFast.packedGroup 6 0xdf41c282f504ce346c64e8d1108ce035c056911882c33b241338cb8821b3d441338cf282070094926908521924e7c0fb8f8c81570984882899a804b0ed40128339015620e486480fb217e421426a80ab076a009440b8025076a02ac19c8103219220e4842817b03aa08a2081c0ab291a3b3c42994a4815752341da8025210a02ac86483391d9e00f488581df00fa09844918103079e17c449941039272471449a86491ed60d9c73640ab846e0912039ca2906f628fa012c025291a0152012c10d004a02ac17f830502c20b74115807301ba2a4a039c0ab05fe05841da8305004a027408682dd04560b7c1868e51079e00f4130948d1d9e01cc28f88cb068e4264081940f005a153c485902082c30ed4055830505fe00f41308025021a0584a46822704a2361c71b807082c305841138ed304a1058616f819d15250436055803d05fe09840ac94f28207073401e80ab05fe098450c869b061a0c141da83a5144a234c47c82b50a8a15243948a22804b02ac04e801b02060494012807d04e60432081c01b007a02ac17f8261061a0c140b0837b15da09b4469940f02062902136c26d0155058601e80ab05fe09841868305124209b40b04273832e1caa136c01b05fe0c34182809d076a2a4c469872b056a543c16f41618036234c51682f10207191c40340ab8af20eea01ec03d291a0c24b1083bb00aa15e201ec0ab1ad602ac0b0803d2bc2040c7c082dd04a1040e0558161007a5784517826d020645b416e8d8704a109b6af094ee84a328041bd8a028207058412682510126028483785d9005a12841df88ae815700f4adb81f5275a001c04980a120de0f3c2ec802d094202ac517872f045500f60b0826d007a09e4139827f02063ee479585a92b6e43bc0fa93ad0456024c0508f9f0bb21cbc5b984a1115d058617e8a2702c20c9a136c26d00aa4d2ca46899a84db339c1368cc921de0efc6794103807a09e4139827f02063cac7dc93ad0bb2489c0164103a1da4ebc17e8f3f0bb247dc081802c8af30704636807d071f2bb41c7455f802a2e8c1bd837d167e010452d411b8e6e046c78845579eca40942df90068a9f19243238a7a8a630e2c15a450b81260c04b1644f5872e550a275cbeb0abd13a6311903e89cf149c22144e38a4e411a26ac8110225037e08a810d01be1342261c18b0e36551225ac1870fb5054e3058152826b04d4411950287e305c415983f0892f05bc25d927a85a70dec50f41a5a03e0b72008c1a5060200420d2cf91092e4bd20a9c6a30b12221c34987cf030e16f20a0c8bf0c1103760a080dd1b7a2a1c06d838b01ba36f454380db0986054c00e82af05a5054e7c882fb01ba2a1c6de80db10da0694261817102a614e4a81861123ed069606e8dbd150e036c0d286ab10d90b4e0c08091013e510425a41a581ba36f454380db0715050606e8dbd150e036c1c587be81bb037470d80dd034a130c2c594f102821aac8f94141834a03742c584c329e203e4a6884d509c6088416992a7032e037c93d8101003647b422785a9211e1a84351869f0d5a0fb430287810faa33a40a044e381ba196c7dd44c387163fdc00e41a580de069406e8eab23da162c32d84c301c605bc070934b0d261a8435186ad02ae00941f6878081bb037427384e909c63902274d57704820374273806f01f206940b680e302de038471d87050b4e1a4c3568cc689cf01bc11086112aee090471d80f928ad138e03785a9071655b438240dda9a2037426ad503019612d206ec4c329a2037422144c384820e2c3088e4081bb5344037816f0976538c0d293c70b8e070c06e86a1110a177c34985a71f2112d62509502875f47b41d743f187e24eea1c9c2b30d9507460e88392895b05dc73244ab91725682239c933002a0dfc51e423394f229bc53284ab10061ee45328a6f08e608cc4dd447390061ee42a584732b4508ce53c8a6f14ca152c1198a55276a11ce2868a4c846729bc532854b149a14341198a5d14f2125425588030f7211cc2bc8933039a58fa255cdfd0ba2452417784ab14ed08ce52682330ba629dc4018dfd14f108ce2a582330f1640dc2e8914905de12ae32283a510f2291a119c06f094e141c48390a901ce0f346de92fb2b6207345358429046512a600a896906fa24b2244c44f07bd113632c830b205e002a122c3390489098e7b18fb304c6344201dc03b089911a62a593430ba111861bd8960888f18e44b044318a16141c4ac43f9968e17ec59243e983a215ea199c5dd0b050926293855e84330ccc19a8a18805b0c1c10c83f90862005453a837b070228c45c58639171a0b9c124802d171e00cc1f4402d8c9218ec5c68b85005a330c5c3443187f200541bd83811462184421843f987f218e459643f9802a2c1c1be8a1b0c7a2a0c32d86d88433005410c830707f210c631c8b8c87f3393c00a82191c590fa631e8a9884330df41838219008218f47278a0484330df4020821887a70424a9e8b28879f1a7c60b43c9abc239421d7c58b059e0acc929804711ce220cb1992752c9a195c81a8f08860f005418343a78a420552183c30717210e8e3a384f88403162c8f682b301020804021963a8727145403a43758962147435092d2860f0c1c1bd8b30860f0104528801506fa2e42179c015076909261248b27002a0dec5c44249802a0104525837d1711) (q (ReplayFast.packedGroup 6 0xd9c7e3836f1eb910be28684a4875f2c4c07889d6871f327468b84e51a090d4e00a8b9e863326f40e98a70861304247b7811e832f04241c2837d12e9043e06d8197021d099e65b82671d8d0c0e4e2891103a6250a17fc3a9214d0be62a586990752074c47c82e98a1a00b216cc50d05d109dea058c708497006c5b683e0838b05b42f088e7038a18a210cc37b0135082602080d481bf037c26b41ab8a32145c2af40d5821201ec31c893280f701ec35881aa80f7042417c824b021206ac28282770c6218f403d8937123e162c92891f32aee0ebc1128209079a273c492821901a906ae08482d9125a0f3c49a802d04ee24ac3c3893080f724c413b892b125a141c3188937005a12543c3893500f606aa16cc931005a09dc4958513079e0b6217cc63b0c7a24a406e891e85b300b424a86a1126a0a942a28549125e12dc1d1427784ee24c416c802d02120ba449a85890c16565431d892885d312543c142d9805a24c42868277925a1bb4125c9290c76042210dc24b0435042607282871459039600a8a4305b20394524810914f2205c36f410981ca292485f90c901f609dc17440e584ee398407380fb0212298407282e989aa35aa072c30714e6144c13b89bf03a600545218a7907aa131c0728b630f161e5489c871905f2438c5364277802a290c13b810b06b20dfc3488be5127109de00a8a4304ee24e4082830714e6298428982e9039a0094290803914d10ba6b1b81a685b30dfc49c42c7802a53ca141c2830969074607681d0856f0054a5b4287802a503a13fc59116a9058e00d81628013195400442798ff6134a13bc37f002a290a139c3a9060509a61348cf504ce3d520e7c61129321a8c2c5865b039e3e3c2cd426da67e50d43d082f084c32d94130863916be18c4178865b048d09865b2863d1519096e25a8d2c848f08f400a824594760dec512423d802a0df41c08b10846f306c36340a7814e0802115c58b008607dc11586f12bda457497d422b887216ec381888d0472172c256854081d30a1c0744227802a08ac1138a448457010458e837b16f9089e1be8b7c84373c0c77b84051979057e323846880f71914234405392c2057c029821b0a3a258403d822a8437086c4b0894f092a256210dc95512c2111c4ad821b12b2089c4ae422b8c72256a113d19f0f05057e31d895080a7014c4a8863b12c1014e11386f300a6111c4ad4053929e25841158053075e08da029c22b12a625844a6823d01ba244c4ac849502be014c4ab415f82be1524932423d92c208de31e893a84571b644b0422792a6255421894d312b22584223895b129e1254152895d043725844a7821b12a22564247919f12aa11a4322864703560bc210dc5890c16253c4aa95950b56254c1e68959264625820efcd230b6506d6259928283230e14a79409b802a06d404d94b716220e140208a3a813706d404d819103be01041c28472832306d400a8383070a18e409fca4300822c62094c015070a28d2086cb2f10e9026e00a809b036a043406e889107062a0431e8b18821b06d4086801507060e145848041146504360da81d7013606d400a819107060e1409f81b709c21414094810c836f2c340208a368253454424787b50eaa04a209fc01503aa22445864129836a005424d81291616010451a412987a2131c09f81291cc6326c8358e268323026c0db81b4821b00540868190836f143c2a5869911f200541c183a90c8618d44488b05150247b4178409b836a00540db838301362c2431d8b18813706d41c281b7002a010404d8d38836f078c0da80150436075c1c181b7161604544e480ed1bd607440a28b0f161a0c645838b19092a19c46f3804b1bbd06de0da8385002a010451a89b301da39940e8814500360cf451c8a370f9a1a8418c80570d2616242c581470cb228fc2b181b6843706d400a83532b2a16342c58b5b07060bc43188b1883bf00541c18b1283ab147427041b5802a06d44b78975002a18f4318893d12e6026c32d8160836b00543254195853e3ec41504191802a09dc518417b895201044aa4161802a0e3a0a1d1ad2ae104360208a74820726ac1238fc5082233c206bc46112e902b629c9034815714aca5340a7843646ac00e405380a6200c78c80151295014e25b926b0a8a49ec0ae895908721ee402980a709161bcc2b940a7892e10bc2f0801d056e010a029c7b90e2e256447789130aee293c0c8402f802a2e92012ce610047040c012803d005e28bc7a880a719e602b405581331f3e014c01140ad820600bc5178025014e33cc01e8ee90286008c08283631245029e0178025007a0d8c1b88923020a008e012803d020600bc517802319e644147748363009326cc0e98a3a8047009401e8103005e28bc7a880231f3e02ac4cd4023820600bc51780e7004a00f41878023039a484c1b18e4b1d3e26cc88883c721121d9436b8711014e0652011c02f020628bc012834b007a3d4477480231b46029c36b875306c60e1a011c2d929423cbc1638049004502ae05882e92426392c89d8e9e80a7041411e402f804a00f405589ed070a040c012803d021a003c07d810507820584ae1802f152647da017c3c102c20324017825b04ce332465482d900a602b4643402f87820584064837d070a3d8c66a8e7f1c6a02cc017805b036a444488f805323823daa056c1b500b6) (ReplayFast.packedGroup 6 0x440408047016a41e41e5925f0a6a1a4c2b2805900be01746c280a1090e120c216824f06a902060088047010204340e480b5022d0726086805b00b2017404f81691a9e0acc2214117808e0044040810d00b6016402e81171a9e3574155859d1abe00541dd86b71aa5045e0408117072e4bd400a9464822f40542f9410d80be016402e84591b0a0f2c2e682af055613d46cd8d9f1b76414c11d4081802a011c02c805f010201746c282af05660f2c27a8d9f02d2004408685650a9a11e42dd8db509260eac44c410d8102017c02c80471b7201746c282af05660f2c27a8d9f02d207248658011060e04342908db70d6e36ec23d86591b6a52d42b58246821b00440868116839302040e4432d80b201746c58d890d6e36020e4c04703925604023805900be0f2c02e8d85072e367c0b482b300220c1a0e4c08103910c1e02c805f00ba36149e68565054736ec11dc6b71b71072602383cb00be0164008823b1ad201746c283970782367a040c011008e10f422082b30f0a0a8c2c24011808e016c02c805d002205c41f883cb0346353c15782ab0102170418394d102e20f2c02d805d00b2353c15782ab0102537c0d181c9278d0c1e8418896839305c4a7c881e810305c40d1928901ba10d444b85e3010207240e1882301460f8487241c9a512538c088408182020202008c04700220404259808117ca05bc00e84d503f2042c2cf8015027e0dec40940118392011c00880dd0c0100460e480dd01e6011c00840f3920618e4486401180220374183816b01e601641968da90c8e3752196c63104250c1e02d805900ba0f2c6a784390b3a55e46af8d530d6e1ad4183864704250c1e02d805d072222920e4c04700b6016402e81c91a9e55e46a982130c7615620e4c04700be016402e816b060e361492e8d9f039216ec31d82138752229a0e4c21303910c1e9ae81c90b89084e29b805900be01740238d8505623b2a0e4c213159212dc023816f0391084e109842b012a05bc023830703933ebc26a82b10eea415c0e482e0860f011c02f805900ba14e46c282b10f990b5e1d4889c8427011c109424fa44a10ec6bc421382de05ac2f0801d09aa0ac43ba9551049d072634f87628103068c9c681c3159d01a602d805f00ba23ac113855f285649b2023c04700de02040e48069042618ec463421380b6017c02e821280d3011c04081c900d201bc16b854d24ea0cfc19c8305911e0bfe1bd826085af016c02e810d24ea0cb4159868f068e4a744698e89073e40cc40d8e710ade3a320e4c05b00be23f4479827d24c215243d488031146226419f9321074249d41d282d71bc61bd40d2d5e306a90206023806f0102127417f88d1060e123c0d283a507560ea444c9321114d0696037849d00d2016c02f805d1d623a2474e82d705aa0c140d2872908fe072405141a58b8656140d242ff80de016c02f805d05fe131c2d78eb11d123a7416b82d5060a4974ac2809f034a10fa2d7c495092622a2263c06f098e124c2acc3a91135131e02d805d1d120b541df8e94893b4a7424f91a485ff0fc4086c63b0b5d0206037810c808f0204023816b02de12742a6816b02de12740b8806f0b7618ec17f88a6893b01a42f086270c5a0ac44ee8fae85ff06640cd805b00ba49b43ae875f0f72201417782ff0c7623a4080922111b2151424e83a710490bfe0b7806900de16ec46185e10ab20ab4316404780de016c02f805d008e043413e82138c76226c10988c484fb016c02f805d114e23cc109c6e924d907b602d805d227207b4936889e83db1e8c02d805f24c10436463863b11f9011e040816d0b8e1784023408180de171404082d726ba4a740cc80691c36043413e94e302d614e47d788d32102084c59786ab0d5a0d5408d81ed005909f6086808105ae386c037827d26ba169c02d84c7114223b417f88e08b4f41543508503087a027c9b144c785ae131c1aa858f19c5131e34b805b00ba169c31f854b0722226a13ec06f098e17ca086c08105ae386c0378236810301bc2e38081021a09f411b410d80d201bc1f8816902da0acc98d810d098e3b9221dc015205d09f62e380810a364d7494e8199033601bc2e482dd22ae10ec7d7801d20aa10f4a74903901421204343858f2b12140c1aa8255006e017413e81550d621d9c7af443b80d201bc263877502d610ec59790568b93066415882d5055a189400e943d2072038434986ab0d461a7c356902f1e5a0a645178fd2810301bc70d808124a20ac4358885707b9171e03785c58b76170e31d8635121916f693688a48b7723442d7c631119915362bc88fc84fb0fb48d6852504fa15347c945a791c218e447445a39afa37242df8db08b435104a1381808b3f04fc029459b90ce18f4482458d90b6161e34d83908b0722041be88468af318c447d4577802a20aa2a7cb430082297a12ec33904b914ae05087c0832308b4150413f86fe0e0c0c880151432049404d8611027e147e31c8b128323095c00a81250321144603786e311090406a5f8c2d09621a84080801d0ec64b343df83df2bc60dd2287d06b221e02ec0d344d5a2be0b8a263c593056253a225ac01d11065842256ce8705e112a680a82b4894b024c8b14497805a144478f43e98a3212541f444738c7618fc5e54467896e40d2230c2dd00e1111e25c84fe88630fec3ea436f86ca))))) (q (q (q (ReplayFast.packedGroup 6 0xad40ba800d10be18ec435400d8c7a190c4684005802a0014008805f00b201741da800d10ba22041d58f7d1b3e229c18b8f9b05f61db2006c011000a0ed402d805f00ba49b41d4875f1efa201402383ad002e0032023c05b00ba49b43af88050eba1ea402f8545008e223c93082ef1116488444440478a8a016c02e926d0ebe20143ae87a900be50d4322804710ca4984a53886324422182023c63d0c6e190494f890d0f1e2412002c015000a1514008805b00ba003402380410b060e4434d8016808f0054002854500b6017402388710b0e21ba023c011000a151400a800d06f6005e31e8898801b016c02e858d10b9001602e8005001a005c00a83b511020eac7c14017801a017400283a905e63e0a006c01100ee001400b800d00b2017400a83b51b02066494e8ecd0ade3dfa00bc3ab002a0ea44404005801a004402c903d09d250fc00b85a10a722c5c35086a30d3e57641aa80050b46011c35b8d770b7e3672023cda91b66352c2728b78800b004416082c3040a024c1a180050b62166c31980f2802f00340088017008e18943b78199287e53d2023c01109d2005c0418077001a50fc02c8da51b9236fc1098495092619a43368dc71b2e0bec1938f150c1e4d8c790833b1151005e008800d008e020400b917508ea4d8c057869f1ef257ca057d3630c4a50fc274849b193e497c34986a10d6e576408640178102011c3128011001a01dc057954f1e2a080c9b186930d421a7c0b28016815f004403b943f00b202bc05a856f02024d8c08f866d0cd21ac46cc411f80ee016400b82130d4214846b2861d2be5040602c816b037e09f43368d62816b0164057856b1b2a368c3368212815f016435b8da08103011c312801109d200340cd8199253a01dc3b780af010202d40cc819b02a902d629086b1023d02060cc819b207a02d408086b10102047e08f8016816b15ac6f38ed7016a04acb2d41019e0e5354336827d042605ac92e8ee8815f1894274876f207a15bc2b68101002e04e405794d51c1e398c09380b4815f1ac435680af02cb19241aa413982aa1ac435680af20fa0d542ab81178bf600b2080c3a70ada15bc04094d51c1e02d409c91ad1a2102d640783171049020635891ad29ae33a414f83550c920422023c625002213a400680770102066494e876f008e15bc1e28fb4808f011c13e821302d649747774081801a0204350801100ee18942748059010637042b5856f1b8a35bc29081bf0c3a4d8c1cc4083801a004423a862509d2128424d91750126327c7904081802201dc00b854b0c7a2182023cf0d023e15ac3588f12802f152c474400d802200342748011001a40f402d801705820b0c0508205257a15541aa95d90102020c87c805b1d4a011c2a582d6810743e481e805b010616fc35b8e7c810743e402d86b71d35020675e8e810b7e3aba00bc00d0022016c02c805d0c4a005c6ae8ebd01064a7475a876f1d3219b413e88a7103e0e4434c88e8802f0034008801701020bec64a408180b601647ce929d1aa20f146a64017801a1894008805b00b2005c6ac8eb9010602043b78e950cd63adc1e28e79017a067400286b109ae3acc18b831c8107004403b4017801a18940088077002e020613e854b103e23a200bc4930c7a217c64f854910c50036008805b00ba161474680171d2200340418e8901023a2c2b580768107114423a862b1c9218a2006c05d00b63a4400688fb0c8e23f2006c05b00ba1614008800d1d1215ac745808180b601743588e8f0cd2005410983b51d09005e02d805d1d1a161400884810c3e4a747448017008e57ec32f856b1d0a0c0474582131d061ac433a8e8e802f161402d805d00ee1dbc2b7856b1d0639c474580bd0d62005c7478e850cea084a03bc8650c7a23f2023c8650c6e23ea008c165008e045c1e5805900be01746c280810022367ca8f84a28023017c08b8059008e00440b38dba802307240b280110102011c08b83cb016a017c02c8db919ba367c11d86a1020201dc28184b9030255cc24f8d691b6a15bc034407789b2017c02c8d4700ba36141f780770106017c02c85b50bca27346bc423b808e016402f811701020f2c66e8d9f02ca351c05a8db905ae13941fb8dac8393017c08b8059008e02046a380b51b7201746c280dd08b256c4abc8d9f03920b5c82284e51b59072608083e082cf02d411d4165802202040238117016a016402f805d1b0a02841e5809f0302006c16280e324be351c6dc943d1b3e059424286211b5a1a4c27286a105ad059602f80590545045e05a80810022011c02c81650142027c240847d07720c1c19f85a124be4d8c21b86250d26169c351869f021a0d5481781170b45059605a80810022011c0e483070b0a0b7c02c805d19ba36041f887bf25ea05940b3832c87e3017402c85851a7e362482a85a70e42139416b432d8d9a0c420b2c1810c1a036c0b28dbd08790b7e18082de860f011c2c28081060e455c16f4307808e02d419641c9816a0204008804700b250a418386a10d461a7c1da83552bb240bc0e485a2860f02040089429060e497419f925f26c618542d0433f816a011c02d805928cd0c1e05a8081002250a4023805b00b25104abc94670eea093e0b3801c8393043408bc2d700b21adc6d984e51a95043602c8da51b3a350c27288df0a92236a05ac0472666) (ReplayFast.packedGroup 6 0x23e0ba808e83370704a3241978da60efc1e08ed48327148c940418d8d3a21320c4ca93195a274c0f2820f07620e720bdc189008205ec5a74189804a299a0bdc01506f62eca0bace131ead05ae2c483c90bd505a65c1863d152d059e31b8be0800b0014b294031800a00c20b0c0051c3104e60029326821b00144564101800a446205ac005223902be00287ba810b22ac32c920108f602143c44083ab6e587a040c02d164638fa02fcab11ad50136767804c804b0df4016805f002a2f14040808307a6017c12b8015015e14845d58513004902be02f8015176e020404183d300be00545d5814509e2039c8648b828107095c02f8015032d02061c0805f002a2c6202fc0af0c0600541c0805f0102148c1e983cf047a2c5416c86490636125458686310cee1a8417887e10b1640dc0c494ed160902061c28139092a02bc04d860b00be0e0412b801502c225c444881e3122a0b640e9817b0d421bb42588057093656fc133405f870202bc00a8081013604e4305849501060e144b882a505b215142a4817b00be1a8497f40838356059a040c0af002a02d404181010a260202080c0af010614141e780b50c0600542af8ba7092a143418d8649173e19dc35087e1206e2024a0b93e50a8a15241d18ba0810702d41c08603002a020c080863b172504061c086030106126c0578257002a18ec5cc849502020f349498a9a8203005408094db1729040600a852107ae008c7f985a906b502d61c08603002a08f45858513010618ec58440af8c060e040808169010608dc1c0810d02d2040405a8521015d04360868169870a005431c896e82030e0412b80150a0a040404d84970c2604e428c805302f605940b3c51312cd05965fb888d2c8504e600a838512d90406080810d87020432080c0150202144c08fc6391749040600a80f28107005404181010a4203cc057c257002a1254057802321921cc431c966106363f443cb8f9e821b0054086410181060054080810d87a6147a080c015016a03ce31c8bc0816b02bc00a863917622e9427881450ec22dfa057c0150a3d029e08d87448107095c00a80830a420f3c0128261162a1254324831b0c7a19dc54087e501ba1ee480c89c88107095c00a80830d3e182caf185891a5a56dc14180a11bb1020e00a8083161a393c71140838106005458a8e4f0c7a2a92041c01505b20984040ce4f0c7a2a8a03bcf3d06a23852034c5490aa62eba02fc37d002a017c5dd8639177d019631e8aa080bf0df400a8381161e2efc00a863d1c9e2a8202ecb5d00b70054a18405985960b4479140478192214200bc659238a0c341c98c368027214c0ac400d84420802002c00d000a004c00a885a80270014006801310b201041be883e80270034002801506f6216a002c63d000a010443f801506f62262008c041027d001600280110026074c42740138022004c18b8108802700540088845000a016c02c805d06f621041d581ff078e211c3b290c90e22039c0c64011802a18f41be8898800b0014023800500210036009800d002e017c2af8015111e0dec130837f07a6207202fc8eb00b6017c02c84bf248e01a43d5871924ae064c3b08260802f001441a8013801a001400b8833002615da00bc00d002e016c02f92490e1e1e8c930887706f60054445401780820034002805b00be492438787a303da4984425801700ca23b439e863311e1005e1be888a80230dec2bb400d8022003402d805d002e4924387913924da01dc04088d10c7e229c0538904810301dc02d805d0022005c924870f227249b400682cf114d01de02d805d0022005c924870f227249b481b800d000a18ec31c8077059e3c6445088810b16054c3ef40779136029c4644017801a001400b82cf014e20bc31f8836802f001400b804790520104413801506fa20aa00bc005002220b400b875f100a0bbc41884b70d4200341c1880b0a4220f4a76863b06aa20bc2c7927b0d26181c6e54011801a004416780a7118e18fc47a4011844e0034002805b00b20174936875d0e2e23f400888350706495c31d881d0abe231c2918f948023016c02e926d0ebe2014a76835504c2004431c88f4801b011c486800d008e01dc02d805d24da229a03bc04700ee017c02e875b0eba1f4c38b86330b020d54041808110fd020e00889048103020492488f4810300cc1434077800a20f2023c00d000a15e402386311075011e02d805d24921c3c89c86310b79005e002805b00ba49b44164011844a578a006c005001a12ec25b80110c6223ec472854b002d00360068047068e05dc7928348808f00342a28005002e0042006c00528e2004400680178c6220ec47d92490e1e40dc4518016801b51c40068010802f005444a4011800a017c02e890d1c8e1c5431987d3120a16041c581a4801b14ec0028631107623ec0e992490a961c3c38c88e5206e1ef435088bb092a0fa42bd88210a0a144ca3d84f911ae225483f844b06f609b2002c015000a00340238015000a00441828013002e216a009c3ab0025011e445837b10ed004e02d805f24c24534ad04005802a001419c8359000a01dc0b490cb067201040068011056a558c00980830102075c023408380b201746b082bb072e22ca040c041111e0df44274077800a0ce400882b5273e0e8446582bb0bc61fba023c81306fa2032006c0050022)) (q (ReplayFast.packedGroup 6 0x1a7c1ae80f701c2028404a809f08f64c5ca09898b08da08540e4816d088a11540f3842d1b7a0cac02240f78bea05f2070c12d03de03844c5846d03921154a0f81a6808b2f9406882f90766342c25f895f033e555c07b8279008a0dfc554404580ca19ac0228eee84f32524032894481c304b40ea85f503de1a7c2f790e901c1067e640823700b103865f28693003a0384a78820d039211540cf41d583de1a7c2fa868d09620a0c3fd904509c609fc96585e90bde578423d830b23cd04b6096847903de1a7c8ba84890ace0d148d384b1185a0ebc389412d8bea04b40bec1d5208904b677a817d025a17d4a5c81ee82fb50b40be85f503de1a7c1ae823909c609e21aed4c3209109e61d88279046e3bec2948e7684f3328c2948cb482fb17d48ba835d2bde05f400d80db04f2148c86481fe876332ec11b8f0086bb45d41ec848906b90ebe0bb8872825b2464032814081ef04b46c68ed101ee37ea1aed1d7048107be8ba8be907620d740f7905107920ee41e583af23ae00ec1e343cb876207bc5f4869b091245d424585050992147429191d7078e0904257855308d64a844d243c987560ec21e3c17b059a31621dcd48d1d9e12821d8c1ef076200545f482cd17950ec60f78015179d0ebe3508cd683df07bc08b806509360f6c00a8bc683df126c1ed8065022e0bbc0f78041075b0dec5b343a78506134a1d1cf9f10323f621ccc283048100b6213802c872f0ffc0164393881200b21c8c48d00590e2e203802c870f10140164385883e00b21c1c40d00590e0620a802c86fb100c0164379883a00b21bbc40100590dce1f3802c86ab144c01643498a4e12f21a2c5270ac905f6293817c8303149c0c0417f8a4e05fa006c53d00190d0e29f800c867f1504006433b8a860032198c43500190cb621c800c82e705cc00643278ab60032190c55d001905de0bb800c82e305c4006431b89760032186c4b70019008e0208022824f027428540a98152049a0ffc13f03fd00f600a803c81af005406b42cb84b258aa164c025070d039602080e4824f049c26140d7827e035a0cec495005904c629687ab0f521d7c401867c80b30b2c02c8d830592364202cc059026104ee0ce813b061a4a6209dc5b7027506760ce929909ba4032186c37709ba16e480543079f363a4c2948fa0860b00b45bc8cdb0e764da4b3043018d1a14ca10dc21b005900ae015802c85ff10c401642fb9d5a00b2165cf231ae60b2c79442f9868e3f8a0b7c16f00190b7e9d9800c85b30eac27b42cd8bf200b215ec51700590ab67518fdf0a523f3a102d4e30019080e1018204850712cc0064269a2da41848b04051911a00741ac88b719d2036c02888ca84cb0de4006425b86420ab436682dc848314ec0064239a71a0032115d4ff15ed08765a0804114b908661e8802c839f142401641c980362b420e3c48f0059043e19c90c9021e55820dac26511fd064e1bd896e81e32a540788ada82d732942948cf8811b023401641539f2e0f147704103804a03541bf8a3a81570ed40ba8b792c9e2e042a38f5e80f74ca46fb401180220032031c025145d004600892510b1601ec031813f0472087457f8c0d2ad5018e2c591f324a21a7c837806325020b340ea825b02d501ee2c591f324a202ac34f906f00c606d4840869303260dcc94082cd110601ec02b800f1d8605ac14193c504d1018e34f8b2b24a210e4115806302a61e3c12082831bba12ec8d4926a815700b48f992510b16378408183d7039202ac02a87d50a4655ac0e38439066208e4a81905a815747cc928809311561b2c03181f701560f720e4c58b093602140314103804a01ea008c0410022040c17381fe820700442c594990f9a01040e381032966064c0ff41038b1652643e681c7093600b432d8de1003a4a040e480ab039e0af400783b50126443c08141ff8432014a0e4c90928e2525402640ab8b16064c0e4400d85be00345ae802d03fe2d240558b5905b20982055c0ab001a0be41e78b5681570bec00681ff169200b400a8b0f0a4609840558b3c83ff003417c8b5705f60b9c0ff42fb801a167a17cc00d00b6010431c8b5c80b718e4133400d801a18e402d400d86f600545dd8bbf001a18f455080dd0c762e5a179c51900590bbe301802c80cb17fc016405d892200b2006c2df00ba0bbc00682df002a009409f82f306f627545bd8a3912d60be45d682e700c90bce16f813f004a0bbc00689cb1636288c02982f906010bbe16f826106f600545dc400d85be003417f82ef001a0dec17942ef801a0b7c17d8b5d07560bbc029802d085e0c065a482e70c722d5a17dc37b001b00540068bbd0c622efa032c639177500365df8025147218e45dd800d00c90bce16f81fe85df04fc16fc04105be009431c80e485bf0bbc02082de85df393c0208025141a18f407242df804a29aa0ffc0251445010e2c9801b05760d140ff804328d10b5e209802c859f103c01642c5883600b2151c421005909f61d78ba484db105c0164267804a042211ec40b005908ee211802c846f1044016422587aa00b2109c0c903c9080e3268202840b31dc3238c788407192463d420181da26b2040c08104c107fe1a283f282cf07fc31e816683ff2abc3188aac83db242c01641d7883200b20e4c9a9251d06ae83686f4834b0094163419d89b611c20bac03b02f6) (q (ReplayFast.packedGroup 6 0x640ac40d3839a010401280f701aa0f4c03280490032054407381050116298c113855f094e13143c5903722721b2469a838d04e6186418c408b8082017c46a8c4680bf074c4da4051804a28dc51d82c9146a1d4436188d4803f0104012806501a6017c069801f0082009407b80d507a601941b183670ee6053c667814b195a01241ad8359278e1a4419e934700a2022c19d8d0320fa3d341c3870081a7007c020802501ee03541e9806501a61dcc020802501ee03541e980d3195a4f1c9a384dd14b20d5453140d3946e28ec2838a34803f010401280f701aa041400f8505198d007e020802500ca007c02fc0fb1475007e0328041004a03dc06a810501fe034c41c869103060d2c1b183670ee6053c667801f0332017c124808b1ea5007e00f80f51aed03fe1e980ff1be503ee4808a3681ef01041b88065024a04cc3b8822303c6042c29240838082020a070c0e101ee33bc1628fc681ef0ddc1c38cf281c33f0467682cf1f79036e02483b481372de439d8cdb039e42d2045c0410aa61524531405f867e003423f93c702a10146ae18150803301048268ac1008245b400c90e100a90066020805500a20f4c020916d002a01241da8091012a030c06280190d4214846bf809b06ba036cb2795cb06da13f41ab8809270a017c1f0808b08ba10fc183802529fe039204dc049012235fc3508095234e0d14186836d111a421a00cc42b0032030c1e98041002a026c06d855f004a008c0e78a6281b7005402483b500820f4204fc03b004a298a04dc0c302aa0066061809101260144357814d085600641ac814d002a01041e9916d00920ed43489219262601946eb809b268e1c0401289b7136a26e4272878c8137005402080251365019602480150082018a028c04122da005402483d700a20d6434586b3029e0d6c00380550126024404a842b243209ec3458691231a37741da86cf001a023c6eb8c4f268e2762028c3d70092005402080fb029a0154359906f0122025421586891156051c0bc83fd01560032024c041022a0144864804900ae01541e980fb029a031c73283e10055012604d8339002a0194024956101964d5a024c0650092027a032c0e1021d012607090c906720d5c04d8025022a005412e804101ca0ee47b78049249a03ec19981f71cca0194114409f81c2432404f809b00a2045419c8015043603dc22791751196475c06d8e652bde1c9c12040e1822a0f5c0b2809b0672005486480e1166e06c204fc11503a20f5c08a849b01360094028809e83a3126c0288115219203841e9810f029a0f74015410f81c20f4c86480e700a2045400a825d021e07440f080ff03f7397c11e8e6683c33d9411e8f6083a343240738115002a097466c80ff1941043e07083d32192039c00a825d021e07441c98cd301fe326a0e8d0c901ce014400a825d19a203fc64c410f81c20f4c86480e700a2005412e823704763d6c72c80ff86ce03b2070c09b004a014408a809f80822b0410481e31ede07840708cb7046e3bf204dc02521960824560801528b2014408a825d021e078404f86bf06fa0de46688c9906ce026a04fd45911220f82028c115002a097419c804106ae43240e886a107ae1384b2f84ef0ec607ec07f80db1196027c18891750ac601442ed823283a30ce48648115002a097402081d10d3e0ff47a4809500aa1ab417f41d187f60fdca31809f1a7634c20d8d1751195048623388ca822b432408a833906ae005402086b12196048470381f71ed904860498a932949045635880251582082403e8015021e51640f140ed804a0054020834b036e28ec0a28a3481d303a418b830281d303a4020813f03c603a402080ed062e18ec49f81e91e0903b608a8de9062e2702074c02503c60c5418b822b136218ec50380e902ca015c0ce8cb91e0e41140d88eff07b60e1c77940e981d228240768de9022a0744100820b0d420c3431c8121111a06741f58f0720a213fa18ac303062a3dba1f4c3b516f23f4c1f3cc4d0c72314a1eac19706ee266a13cc3b504f10f460318fd28797401480e82cf1a250f26348964d1b850f1e17484f687670594141832d09d60ec61968398875f0bfc2d4808c873f027486b4375865a18b2132c42928060cb20cfc32d04ca49cc0cf435d861a13ec12043098a8a152413242ef86aa4df2170d07d208a115a119c1e3061101961778065046509fe75b90230a52405a0b2cc2d04fe05940d284b10a3a1a8427e851d0d42335ca5992d08557070c1a2427f896214741ba84330a3a0dd407e84b117ca1a8427e827f10e61c3213fc4b10d42147427e827f02ca0aac1ba904b13520fd45f28b1f259a0d748d394bf0a360b821aec09106221184171427980c609e2193cd0d0a52344a190c3c11f8d0aae28e84b10d420aaca5a92d285f359841018fcd1fae0e2c7ee42b9a7ce2daa155c27f004a06c4084416586ea14740b2427f86ea14741e742799fa6091a102c6111aa907be2a4824683cf006c0f3417182ba45640b841e78b26007415d88d30c5a120404b41c985720e841cf868f2c6904d615782ab02e20e74543834725d204d40e441d59fde3fec2948ea88393081425a419f86420c9c051417d861a09020b6cd1d1a1e32aa07bc0e11dfa3c2c11b8cb681c3038411e839319790386659823b1e0501165f48015025a07545f285f503de) (ReplayFast.packedGroup 6 0x1a402180f504920ed40bf81ca81eb00542b380a32bde554439594f4816306c429186b30d0e005401981e90ca62a6a038c1b10a461acc34484d301fa1a1c01980711a4616b2038c0a1006606c4291904b02ca005417f804f0d661a1c18f81290ca22db497c800b056201c2019c01f048e007c00b811f02ca00b40d8826b0a460ba42a584f7203a0efc1e08fb31e0e070c109402d804a00541c44017805a007c00b83ab0d3606c400a80330d420f5c290824706aa56ac2358fd10a8a0c340068241076a13e41ca9086806700b4012801f06f6005c1d58a21039e13dc1234017805a0dec0d8801f075600cc00b80b116d62dbc16680f516a6073c11440f5802a06c400f802d06f61a6c1d580330d42148413083552b5611ac7e88545061a3b3c2b184f88163005c016837b003e1a6c1d5863105e202c413083552b560c2471c40b1802e00b41bd801f0162073c0a340b1803e00b41bd83ab002e18e45a684f704c1005e0d8802d06f6005425f801f075600cc173861104c21e9c27b8b5302f6192408b863d204a3f5400b8a888067007ca5994b50a0a098427b8b530c722d34019863d151100b600f8015036200b40128a19163202c41738136816300b400f8261002a00940db81cf1432057c234878305e219141048b14805b03d40168025002a089c05881cf003e03d40168025002a091c31e863126f613dc5018a41136647b451740f5816200b407a81cf002a067c07984d9002a11a40b88650833f073c26c8015006618f43188aa3154e11a40b8c645041103d60588015005a073c00f80f50c2205c45e1815f179a18f432d8aa482e313641b98649022e0bb207ac1cf002a18e410580d3178102c601681b1002a03d405881458c6218f431c8bb5153e196c5d840b1805a06c400f94b505ce005431886391782082c5e4835501620c2409440f5804a005400f8a3707ae091c07a8a4106aa009400a86390c7628f4519860b06120a9451f402d804a042400a81b1005a2edc29082e7178a2f2c1aa863f0c8208943198b9d15523fcc5e88309049651f412d819e805b073c2538025002a00b41338bc50d32051427b854b26f60d3c1d283a90ae6276c5c187b502e21d543f4839d215216641a383cd03be2f2a016c1090bea073c3078611179e00b45e5422996d62dbc5a9802d844a0dcc854877b0059089e31c8a3c823f009400a811e8447009400a8114841700541d68bc68413163c916907d1a5d080e00f82468363007c02d805301ae06c4100c6390325074600f81fe8363007c08581a4832700540c9419984d208ba0c1c203044a30fa0b6c2bd05e6157a0b5d2cd0ec60b6a0b1c16507f5056e0b2850503d2051e31c8b4c826f2c4c31c8b1882672ccc31d8b52825311cc09b8b9a805f00bc00a855f0252152c17484f3003e2c2a094c55f03a60dec17489010e762eac31c86310c7a2e945d483291539047e1698a34822b2e9c1bd854e821f4f445a34105820a0dec5a38b4316820dcc9a9857f0849041608f8baa81f70e2c3a1402f804a04141a98105005e005451a402f820a03ec017804180820b9c085c61103fd041607d837b06fe007c10e8a1f16760b9c0294103987a30bc08482e7132103960728b4681ff0dec31f8b9281f7007c07bc01501ee18e45d540f786f61f1207ac631021103b634b869902f5036e138816281ab007c0d240d3833a1e0a058c19d05490276a67849a8117094c989868d2825020e23a84e680cb019411d8381072633da032c0651a020e5c684407580ea020c045809d06f20c9c653409d9fda14a4753408b84760e040b54083810608ec1c08cfe8107344c1bc8ff480eb05b43d6826d04fd0196136823d1fd101760ce805d14a5017e64c836519dd016e00f813e8047316461e834d0625007e00a8041004a042400f802314de18f47278a0e8047010402d401f80ca073400f8041004a01d406a852102ca00640ad8023020a0d5402f4065804a010400f807501aa04241eb816500ca020c31e8e4f0639020e0328355004a010400f8165021218e452e4065804a010400f807501aa14840848049076a01940118ee92a7a1a840ce87f11fa101d602081250206007c0b280830a2a01241da80650032022c0738223039a484c03a830d001a15142ba88f90f6a19ec96f408b803201241da80650ee1020e1bf8128803f036c00f40518d3e182c696401f804a010407b80d5003e022c01e805102960d6cadb93ad01420c2c5fa83f70d62504a028c041004a03dc06a801f00325784926805100ca054465781050106388404e80a105ca0e7c17e87131dd63b4473a80b108de0fdc771408b8082009407b80d5003e5784926805100ca14140418093013a0e7c17e808b03ca3bac7688e2102b2137400382dd0415022e0828f672a0101460e680f5039a010401283d300ca00640a880e7020a022c0768a630abe1a6c11384a7098a0cd43c5903722721b24139838d0c2e0c6200fc041004a03dc06a83d300ca007c7188051039a03ec00c815101ce03b434d835f01a503ee02881cd0082009407b80f501a901467308051003e01947108041004a03dc06a8105029632b401193c71c9a0f4c020854b14ae2962028c01f00ca3884020802501ee03541e98a630abe39840a581cf0045007e00f8041004a03dc06a83d300ca0d2c0e6805106d20d8406980f58a0a)))) (q (q (ReplayFast.packedGroup 6 0x6c03a8043074a00cc00580190226016405e80df072e029405583e101b600c2086c0c50176037c1cb80a5028222fc02780ab006304a401840df87863eaa05ec2d7071615c41d28019003602b42af82bd0066044c0d780bd01be0f0c6ff40df835e02a41e18d90817b394c6a28dd307ba11140ec403180620f0c722403180620f0c7a34031835e0bd41b580311b5e382c9188391000900c61b582f5035e0e5c23180ab00620434002913f21fe0dcc6e682cb1c0502c616b838b015a3bc476a8e251d8a046489f82591d7d02b60e782e90abd02ae7d483c31de5027e04f8fc71fa20e5c7e0409f813e3f141bb8fbe813f0b5c1c58fbc8087010c09b80c7002e006401280bc808704dc0638017001602ec00c8075012a024400d80db009e52cc1f0811100c2158c22e8179008602aa02cc00b026e031c03a80950122024c270906f0d660fdc2b3868b0d4600ac1f080db284a381c04f400b826e03140638019012a0244049801b02ca002c1d3856700b208e4afb8179009e220c00b80ad1aaa41bca4682530eee40547768f2d017902b600d8091026e002c1d3805902ca02542b3823902f2220c00c95f7009e0e6414184d1012602b447f94c9079e3e9a056c01b0c26262c831405980160e9c0838165026e031c03a8057002a02541fb817101220a0c26880bb018a024c2b38661291a0b7c1cc80ad01620ecc75d82c105f2037c84e811b19b60164aab411b807635c47e98ade81bf033c06f803b1fa62b7c0038d7081bf2e04b2782cd0235033e0ba8b8116f204ec7af40ad8036184469192512991002e09b800b015a033c08380570c225262067c0ad026e02ec063800b2aa60064afb804f002e0204012805d050d027e049951f05520f4404f40ad826e02ec063800b2aa6025403a809102ca0fdc26981a707b2010c00b80ab8462071c0ce89e680873224370838b0309002e00d8095026e031c06783df0176116427385e100ea02440b2937707ee031400c80930156037c26981a709aa010c05688d3001617540b88199264902b6a8f8091015a02541fb8137017601d40fe84e928be53ec30986cf009e00ec0978dd7122d02ae00d85e1012a02449bb809320de1acc330800b0d461da40fe80aa81bf033c266801b012a04dc06383df0176116427385e10126037c44182bb030e172c00540df819e133409b80c7003602541ef80bb08b2139c2f08075012205949bb801901bd067e027817f827e035c029819d056d037e048801b0302031c05d86ab03461a4cafb8341009e09e2067c095026e031c03a809102ca4ddc05d80190036134422e817f2a3e06040d180df009e033c13c417f818a02ec26a817f03ce0ad41e481fd0931061e00d85e11f1505fe44180910126006c4658e072bde0aec160413780ea05640d8408982b2069203ac095011201d49c2906f0ac502f6084819d04890266b2783550e7501d604a808907ee05942b1817f017a032c06180c900ea176430583e108ba135400f8017045e00840f64075812a02241fb8165211e158c0bf80cb0186024400d8d31064a57840c390e92cba5234473962507c20c340c092bd00e9022606180cb011204dc17d8098826f02248374099803602640b282ff1316504a04cc08d07c204dc13840898112032c061808d01320f842d4817f002a007c06180cb0192024c1298021002e03ee084819d048d026604480cb0186023404c85a90dfa059406580c302fe025404993c702d603ec1d382390732484c21f82bb0d9505ae1e5816b1a0e0e2c68b416b854608f480440fb803e07ba04cc08902fe184a044c0cb018602340bf80bd0192024c00d869f0c160f840448551259a4204989887302d6523404c8017021228bc0ce8d71141d022639380888133026407d826e805f00bc4f5417f8196030c04a817f02ca0fdc046817105fe18441ef80bd115611649e380150186032404a948d033e006c46988e709ce0e9c1419213001906de1bd8bae833f40bc14b417f817a032c06180c9012a024c00d80db07c202342b1908f07ee183c11f8d310536197c22e86cd03ee257cb04936681b7184410b80da82e31a7c30792ca82bf0f540a9415b8c2234820a3c16507c104de04685a9283613841d7409984c61d0c1678098813f0ed4b27809e82671cec11296608253015404982530c160f8207ac02f13dd01c601789b480d300bc4f440339f3212a200bc01f002e01a41bd8071075600cc07a8260806701c400b81b1006601a41bd8025003e0b9c5a38639043903d659d87a709ed01c6034837b006606c400f816520960eac038817b078e0982038c06906f6007c13080690756007c1bd81b100660054825852302ca01c427b8fd116a63b3c8e28649204101c60b282e916a6056c0994069802a005c0348033175618c431c863d17522e9432d8a9c80d300cc0d880150a4601c430880690d1a134c3a0865080d300cc0388611002a01a409440b185064f0a034c1b10a462db401980710c2206c482580150ca203d401980710c2206c4291801502ca007c1248069016238440ab8293026e0d4479d40f5865a3ce41d840b1806601c4308801503621944291904b02c605941248069203a401416787451a260ba4146829302920edc1f44071802a06c401985232096059418f86b305fe1a24343804f09a603f40a48071016204a432883b31352) (ReplayFast.packedGroup 6 0x507c00b808d01230ba4044408d824a095c0428165011206741aa80f70205022613094bb06f603ca042c0290c72015202bc1cf020901565d8837b169900a60148bb680170054005941f002e1874a598165001a015c033825500a9019e2b1801280af05b402b89a50c72268202bc19d06aa264202ac057003e0d8c09f896501ad002ea59801f07fa507c005861d07da01540e08015002609541b1813f12d225c44ba80d312d9015600695dd07c20232005c1e3002a0154a0f94b307fa019c005885680cf50ec9e3861d13a608e4887803102d6154c5bc405583c6005402a8057a91a481a02ac03310ad00fe01f94d1283e00fc27094b30dd60bfa023c0070512363a01fc03f0d661a24270800d2966011c17f849b01963bd42888be507c1011e35980551aaa1a2c01f80470d12138400694b3018605242698067015a015c12485531fb2409cb3082cd1701015e35986891aaa138400694b300ea005c04280572cc22e0466d82cd2015021683e91f50481019e02a8d550d661a2c01f80470d12138400694b316f20f9c0338075002e0fec02b4075a2ea475c25084750481019e2708d5500aa2de4a59817b0d661a2c01f8047039a0fec02b81aa80ab3554359868b007e011ca59839d073640bc1579415018617cc0c440498aa63212023c3b5291a3b3c429819b041e13040c4403f8d661a1c6aa803f008e0ed4a468ecf10a613b43d84047807e1acc3458d55001a52cc024839b073a40bc0df833705320474023403f83a21acc34386891aaa138400694b3003e41a422688ab0cb20a6414f803f02924aac00e8ff109a6004c24084a08093355427094b300923c5408e80c923064f1c1fe80428093012400f800d03a21acc3448d5509c252cc11681f5053e030c0a483fb09a6010c833801280931acc343800d053240f4075400d8c225264a5982050d661a2c0248449001a0e7402a91751e4a06fc033400586c640247ae8e5b1f56382c0de82f50172001202ac00d0c2252cc27083fb0d66012434385ad293201544598ef503ca030c1d740558c220814359868b009200341ce949929661124343865300ea025408e8055288d01d630884e1040a1acc3458049001a5264a5984490d0e194c2b380671ba255ec250406789c20fec35986870b5a005c1d79061032e0e2c1c98363014d003630886b30d0e16b427094b307f608141dc83af0b5652348878125002e194c9028ecf238a01343458049293211243448067001a0e8446590a304be06a4313801d012e114c0688075010a0e140434085a01a09d480590091eba16e406c407587160e4c2318f691cd602dc815902705ee139405a4067865e394470382b5152601567c681548093184435986870b56138410294b3076a01241fd8057002e2fa430884e1040a0ed402494b30d661a1c2d583fb00ae005c8ba91d7010a194ca4c868900aa113c93882c3048201640318fdb1fba3f642db8c4e80c7300c1c1828480b33f1c7e18fcd1ef6186c601405780ae0e141c58fca80af3f6c1c98fc680ab184435986872501012630886b30d0e16ac1e6869509c20814a59964f00921cec5bc850719b62f5a024c2050c220ed435986870b5616b434484e12966134c0b18be9075e336c8469061032d010e1da80ce806b009407d402b81c642ea009c03511060124000802b07c2036c02a801b11fe010c1de8ecf238a1da402b83af040e009400982c680af3b3c441801b11fe1a84a9094c70ac214c409040438092000406d805510fa00cc9ab8088806b00d40154031808600c4151838b19dd00d61f0800101b6015401a404399e23f141678fd0806b0ed400b803505460e2c0318cee806b0ed40128a2f006333cc11e8fc680570004046802b00aa417c06d828d002e00641db83b5013e1cec099964f0132071c5ba826508ad0066046802b002e0a3414a80190cb2009c0188e051ffe3f947ac85bf179e0dec5b740318cb20e2c7d28feb0cda30fc1aa874e80530dec5a940278cb20e5c16b81832019000600a8137018e005c09b80bb0086002c033801900ae00a40188027000200d41c58571015a04f46a282610abe06b438f954480af01d409b80430016019c02c80950ac6183c0aa805680cf006c09b8019022652340194029804e04dc0058031006a15c4056838b05ae00a41f080db198e015a014ce531c1206b40544027806204dc0638027291a027a013c031006a006c04881370086220c02c800b0176031400c80a5012a024c0f583e107ba16a42cb88ff01b6182c2228057025204941db82070cba0abc15a8113004e019c6d780291e69009e7018f9f1b2a39140c58027228e45ac74b406788c6019c6e28d751af635242df81ad0271019e0148f411e3a37c42df866d13fd00a6168802904560964140819d01e237d201ac059001604dc05d80c500ea00d4a468ee8806b07ac16b838b1de23b546b383e107ba16a42cb80db088a3afc094802904b23b12018c01b00ea04dc02180590016031400c81eb074a00cc0898031006a0b5c1c58ef11c4a37941f0812b01b604a4058403580b2002c09b80bb018a01d40528eff1db238a46b68035072e118c17581b91de602bc1f083dd0b521b7422280671d8100c600d800b026e006402183a500ea00cc089901500b202ec06280bd021a0674130855f0062049407780e91c0500c609b80c50176)) (q (ReplayFast.packedGroup 6 0x366a00cc69f2bc20934989808b003616441a483751b35004e3588000801b0004282801f004a0694123800d0a4200b4069810880030054000400d804a01ca000c001003e004c0068001003e00b410180350a960ba400b91750772475c665400d800200340b2801f048e00f41aa811e801b0064000801f001a00840188025007618f408440318066005c000801f006200fc23b84a1018204dca08403f8066005c24d8001003e005401281a507720384517803f25ea56c409a82b3010500fe77a8158806300cc00b849b02ca000400f80dd1dea00540128247077201c41aa899a804300048268031002d0036000801f0042413400640218002059400f84e1227e00640108109000a00cc00b845505c618f401dc01504a100ce0008031803e00d200cc001003e004e3cb800d806a005a002c05d0936005a000c015000200141dc801680030034009816507c2004c002801722ea1384350816500020034a598019006211d423c817d09f2111c01981810076038414a815e8077026409981d480671a440908033116500c600280170002012c250899b07aa065c0638153059e07ca00cc47720fe0272009c005002e004c0639067000a005c00094b31e9200640cb899b001a009c26f84db0fa238aa013c01f0109004e00081590032004c000899b000a005ca598f49032e0b3c006807d004e137c3e88c90804f18e44cb4019800a005c24d8005002e033418794b31e92003400c82952bbe1acc25086890d0e45d403c807f014211d408e80750c4e4124013845505aa1344473830500b2023c0318c4f0745009e0028017094211d4a598f49001a116c1258043202a007200cc0130002003400f815900fa08040294013803e035c002801700020034a5983b922ea004c0b281630052475c0ac81550076031c07e83c1077e12848418edb08f6047414a95df202a010a009c3b900262f2c5e28bab044a0d544cd807900fe019a009c37b04c22dac5a38b6f059a08941d58355045212ac4cd86a1061a3b7c03f84f8800b003400a8013000a00641d580f280330eac5e24005800a067400a8013074a13840b28001001a0eac1d48bcb17562e0c32083551552266c3288291017d004e00f80152966002c00a94b300263b3c2b18015000a3b3ca59848b02ca4714350800d004e0f8c00c8501060213fa009c48b2966007c00985630062067c01f4013802600542458001001a007c04a803f09063f4c9ff8260807f001427084d9002a122c000800d003e00c414a910f011a266a009c00509c2136400a848b0002003400f86390026071c0bf8091011a009c7e9803f090e120c7ee80311f8e16fc1468f50807f007c0028015002600042458639038e024401394b3001a138426c817f011a158c5bb8030804f00140b2801509160034a5983b5291a3b3c2b1952107762124a32814708ba075c00c8461038a0722009c639002a007c6344005802a000400694b3003e0014009826129760dec05540138016122c0ce802906e60ba42a58027007e0f04009403f9d9e01342b440279dfe47d47874013813e47d47e94005802a0034a59801f000a02bc005c0a506f62f0c0ce8bce800b007c00680012966005400583fb1dfe0c84a59800d002a00041fd801f00163bfc002817f04960ed4a468ecf02b2013490291c523fa577c80487f5201a402c7ae856f0b7209da002c3c51f55000600a8001014252cc00983cd000a19649008fa3007e005a002c013079a00046568ecf000a0034a59802708ea11dc24d95b100ee060c15a805702660ddc7e64077893611d4ad886271f5a164c459405783060ad40998fdc804f004c0008005001a52cc00b803f0b4a41fc21b8026807f00140098057001a007c040803f1311015e10c81c70abd00fe11280fe802700040028ecf001a015c00984850906019a009c001195a007c01f94b3001a001404481c7033a024424580571d9e02840e6801300ee191424088552a06116498583430a0203b411a407780ce11fc03b409181020dec5ce4077aa062bec459852a80cf0f847b8403f80ae0004002803f039a0034a59801f002e46c423d847508ee17d4044857b0f6a1d54033808521520412033c17d284615241778627187e40a202bc00129a20014006801f007e17d40e694b300ae02140468089002e0d548d8847b08ea11dc111817d284606ac31383ab0ca1001600a80011d9e019c0028165007e003400f94d100ee0e9c0ab8249051a02141b184db268d01dea6881071959019e00a800529660594006801f010a0dcc053820a800b0594006801f000a0054005c09101090016a598163000200547678fc7000a005c8d8847b20121adc8064005807e52cc0b1801500023b3c7e3801f027e059422f8cad29a2041c0ab83a7052a0a341248004800300fca59806702c6059404b80150016003400f941f278e005c03b90090002154c09180a9842206740db4001850608e4860886900024d5a03bc16302ca08f40578085014a0e3c0a48293074e154c03b4067a966019c2b186a109fe1404155830c80cf507c054801f2966003400a809707fa019c0578e5b06de52cc00680150152005c04b83fd015902be1b98084815b4f1c0558bb7178a0dcc2a590088157067407940a9802a0034a59801f0416507c00b80a506f6029e31c8bce814b09840ce8b6e812f0054005800d003e) (q (ReplayFast.packedGroup 6 0x4114292941b003a348a005c01f002e05fc00280090c22003426c80030b1216ac0058c5120fa1a7c00c800107ee348c01583430aa60144b2b92711d9e088410b800715fa239c1f283cd0a0a412c34c85d7216a1e742af873b28a9002e00b8009000a184400185890b560f3400c800d0442095c0008505003e506c322817f20961a6400586b90ffa1d54854855f033a2eac1bd80e4801718442a9854b002252aa001c00d0042000c252800b002d000e00280130006013c0008009003241ac1478217001a1364005801722ea0ee48eb84a1130e420c007855329e9003e18d8240801700040098003000a002400c906b051e148c00686110a0a007c00583730d3a021c08b838118d2152c85a8bab06f60fe2001c0010026148c0928009000a006410b8221001a184412b801f0046003c00b8065079a002c1b9801b047602cc0fd800304aa270c0f090691e2a51949b2808e800702cc0028009001a13643088257003e0b941cf900f037611942a5816104c2000c1bd81008037003434e837309b2001400486110002141400f8d09022e31a42a58d07216a013402f8baa801f00140048019044218440074013800a002400c82210c22004c00d800f894a003a011c00d004313641fd4013803e443c06380128033001400486112bc65264396821f000a002430885ad2bc65264396868d001a13641fd92510cb20004282814d009e06d40ae8019091645d425283b923ae01d412a855322b24d1c7af8bc28033000400495e3000a1844a4c872d029a16b42d9852307ba06d40ae88ff079a1a3400684d90a0a1a6401080dd008e006414c90a90f1640dc3d1804902e605dc30683310482151404d86bc8043000400495e3000a1844a4c872d029a16b42d9852307ba06d40ae88ff009e0f342be9251001a008415a816f0aa612bc8538131075605a2010c01f02ba000428287070852006485490b70f1605dc2568c7d031a059a00cc55f005e034c07a400f992a270a006c009000a1844000801f0046002400695e3000a18442c4869f0002007c00c800f1a5a149412180070152005c8ba904502b6506c00ed4f111ba054200cc025003e00a2006c001001a05ec290801f000a042c004400f800a0104004400d800a00243088001003e003429081fe801b007c014800d000a00243088649022e067400b84a5077248047f083ab0289003600f81b704c10026000800f0a42009c00680090002003c29080ed003e022400085050a9600640698373216a3954112879d1796200ca5340198002141400c8c79178e067416c40198002141400f8225006606749f480a4801b00342af80090002003c290801f000a095c2828759022a034c087400f803e016c029837b0c9625ba006c0010a46016c00f8053032618e406b4009801a007c004849b002e071c0ce809080131a7c002860f0002003c00481650a460074037852f02e2006444295031a6e133c03d81f925e9006634f80050c1e00240b2800f003a01bc29780010a46129410680191b7a18bc6cd847b1bba132c7a782a6803b000429181650c1e007c00e84a5208a32540b8822d054206cc287401d8002148c00dc01f002705fc00b4009801e0014000801309162d140048521003a024c03590e523c20184816801a803b0f84000852109161a7c307845d235a006c032832b05fa13bc2ca4009800a003c009848b168a007c30780010a4a00840168171045a00c400e82a1029a013c0d08009049e028a00ed02d01f20072018c60f04860afc2f6402d87c20b82010c69f0c1e000400f814f03ba076c00d811d20ba460c093829d0b2208b200dc60f003e0652009c00f000a007c00b84a50036004c010832307c21442010c0011f2200846de80f90d9900860a583e10fb9006e00b84a5001e00143078001003e325400d8521041a050c0ca401b802e129464a9175000a183c82281710036028c004c00915f5006e00f80c70321003e00680050c1e007c0078021003600b415c80f5044a00c2019d267215100c601280010a0a007c1458028805b0014307800d003618e400f800103fe148402a802d0cc6074c1bd89d6805b01a40008505003e15ec3da8755120e00e413e401b80360002011c52303fd0086000801f033a0ae4010852302fd00860ce80f5004a007c3208a9515ca063c4e3400f801a00b401880212cc2003c0ce803b0045003e0168031000a000400b904502e200d400780330a4900d6002860f005a00c400b904502e245d48eb8ef5094a0084b3083b5001a00042828d9b1bee34bc01b868d012a11d403a920b055a00d4034821501ce07c201ac523025a2464824821a804300b40188005006a00ec00b904502e2003c0104037809634a4250400f8002148c0f1801f097e001430783b50d3e11142c78b2b0942031c03680c10d9a57d401b80d1191601140078da680770004291801f02fd00d600680010a0a00d4245819d01ea0894010826516d100d601880010a4a001400b802100673bd434f860f003e163c59584a1018e35040a84031800a183c000852103a100b60028f4f004300841bd8650804b000400f852101ad008600f93ca8037148c0e840198002007c1068dbd1ff211b48f0816505c234ba009c20d1ff1003600f8088800b007c1238025001a1a7c0008109000a067400b84a501aa148c2908013208a00642f68ddd0caa) (ReplayFast.packedGroup 1 0x150032003426c80050012184400080030d3e162402885ab0486001c005917517d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35598 : (runProg 6 (evenMask 217) (s35598,get4 s35598 0) p35598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h66 h69 h75 h94 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have good : Claims4 f s35598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,Z7815,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5057,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,(R (R Z5687 u100 100) u112 112),Z1820,Z1820⟩,⟨Z2682,Z7123,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z309 7),Z4315,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z993,Z5193,Z993,Z993⟩,⟨(R u71 Z2019 71),Z6717,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),Z7329,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z473,Z4675,Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z5304 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2240 u75 75),Z6861,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3430,Z7471,Z3430,Z3430⟩⟩,⟨⟨(R Z651 u69 69),(R Z4845 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5426,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u57 Z2518 57),Z6973,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,Z7656,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4035,Z7845,(R u1 Z37 1)⟩,⟨Z903,Z5079,Z903,Z903⟩,⟨Z1836,(R Z5744 u120 120),Z1836,Z1836⟩,⟨Z2758,(R Z7193 u75 75),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z332 71),Z4399,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1022 u92 92),Z5214,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6762 u75 75),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7367,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨Z518,Z4752,Z518,Z518⟩,⟨Z1209,(R Z5337 u120 120),Z1209,Z1209⟩,⟨(R u124 Z2278 124),Z6885,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3489,Z7503,Z3489,Z3489⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4883 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5465,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2584 u58 58),Z7004,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3732,Z7702,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z160,Z4127,Z160,Z160⟩,⟨Z948,Z5098,Z948,Z948⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5780 u120 120),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7241 u75 75),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4503 u100 100) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1073 u69 69),Z5258,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2145,Z6794,Z2145,Z2145⟩,⟨Z3317,Z7407,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z562 28),Z4774,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u121 Z1276 121),Z5376,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6906 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3546,Z7563,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z739 71),Z4921,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z5488 u112 112),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2633,Z7030,Z2633,Z2633⟩,⟨Z3776,Z7772,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z247,Z4219,Z247,Z247⟩,⟨(R u28 Z975 28),(R Z5154 u120 120),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1981 7),(R Z5817 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7277 u75 75),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4599,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5279,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2200,Z6830,Z2200,Z2200⟩,⟨Z3375,Z7453,Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4796 u120 120),Z620,Z620⟩,⟨(R u28 Z1344 28),(R Z5398 u112 112),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2449 u112 112),Z6934,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3613,Z7616,Z3613,Z3613⟩⟩,⟨⟨(R Z806 u112 112),(R (R Z4995 u100 100) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),(R Z5581 u120 120),(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2656,Z7073,Z2656,Z2656⟩,⟨Z3826,Z7796,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3955,Z7827,(R u1 Z12 1)⟩,⟨Z864,Z5063,Z864,Z864⟩,⟨Z1824,(R (R Z5695 u100 100) u120 120),Z1824,Z1824⟩,⟨(R Z2691 u60 60),Z7145,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u7 Z315 7),Z4335,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1002,Z5199,Z1002,Z1002⟩,⟨Z2024,(R Z6731 u75 75),Z2024,Z2024⟩,⟨(R u121 Z2956 121),Z7338,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z482,(R Z4698 u120 120),Z482,Z482⟩,⟨(R u71 Z1172 71),Z5316,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z6867,Z2244,Z2244⟩,⟨Z3446,Z7480,Z3446,Z3446⟩⟩,⟨⟨Z657,Z4859,Z657,Z657⟩,⟨Z1447,(R Z5445 u100 100),Z1447,Z1447⟩,⟨(R u121 Z2535 121),Z6979,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7669,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4059,Z7850,(R u1 Z41 1)⟩,⟨(R Z913 u66 66),Z5083,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1871,Z5755,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7198 u75 75),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4471 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R Z5219 u120 120),Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z6775,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),Z7373,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4757,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1231 u120 120),(R Z5355 u100 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩,⟨⟨Z705,Z4890,Z705,Z705⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5469,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2602,Z7008,Z2602,Z2602⟩,⟨Z3739,Z7708,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z164,(R Z4142 u100 100),Z164,Z164⟩,⟨Z958,(R Z5112 u120 120),Z958,Z958⟩,⟨(R u54 Z1927 54),Z5792,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u63 Z2830 63),(R Z7258 u75 75),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨Z2164,Z6802,Z2164,Z2164⟩,⟨Z3323,Z7419,Z3323,Z3323⟩⟩,⟨⟨Z583,(R Z4781 u120 120),Z583,Z583⟩,⟨Z1282,Z5382,Z1282,Z1282⟩,⟨(R u63 Z2404 63),(R Z6913 u75 75),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3563,Z7586,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z751 71),Z4937,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1663 1),Z5495,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,Z7035,Z2639,Z2639⟩,⟨Z3787,Z7779,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z287,Z4235,Z287,Z287⟩,⟨(R u28 Z979 28),(R Z5162 u120 120),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1990 7),(R Z5832 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,(R Z7287 u75 75),Z2884,Z2884⟩⟩,⟨⟨Z450,(R Z4611 u120 120),Z450,Z450⟩,⟨(R u7 Z1135 7),Z5286,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,Z6837,Z2212,Z2212⟩,⟨Z3385,Z7457,Z3385,Z3385⟩⟩,⟨⟨Z628,Z4804,Z628,Z628⟩,⟨(R u28 Z1351 28),Z5404,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2453 u127 127),Z6940,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3632,Z7628,Z3632,Z3632⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z5015,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1779,(R Z5663 u100 100),Z1779,Z1779⟩,⟨Z2660,Z7078,Z2660,Z2660⟩,⟨Z3835,Z7801,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3990,Z7831,(R u1 Z16 1)⟩,⟨Z887,Z5067,Z887,Z887⟩,⟨Z1828,(R Z5714 u120 120),Z1828,Z1828⟩,⟨(R u124 Z2707 124),Z7164,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u71 Z320 71),Z4346,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1009,Z5203,Z1009,Z1009⟩,⟨Z2042,(R Z6749 u75 75),Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z7342,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z490 u66 66),Z4734,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u32 Z1193 32),(R Z5320 u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2251,Z6874,Z2251,Z2251⟩,⟨Z3452,Z7484,Z3452,Z3452⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4865 u120 120),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5451 u100 100) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6985,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,Z7678,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4087,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z5090 u100 100),Z917,Z917⟩,⟨Z1894,(R Z5765 u120 120),Z1894,Z1894⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7218 u75 75),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4489 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1056,(R Z5247 u100 100),Z1056,Z1056⟩,⟨(R u121 Z2112 121),Z6785,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 (R u124 Z3114 124) 128),Z7383,(R u128 (R u124 Z3114 124) 128),(R u128 (R u124 Z3114 124) 128)⟩⟩,⟨⟨Z553,(R Z4761 u112 112),Z553,Z553⟩,⟨Z1235,(R (R Z5360 u100 100) u120 120),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z6894,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3506,Z7542,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),Z4904,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1591,Z5475,Z1591,Z1591⟩,⟨(R (R Z2611 u118 118) u122 122),Z7019,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3757,Z7719,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4166,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z967,(R (R Z5135 u100 100) u120 120),Z967,Z967⟩,⟨Z1954,(R Z5798 u112 112),Z1954,Z1954⟩,⟨(R u63 Z2839 63),(R Z7264 u75 75),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z387,(R Z4543 u120 120),Z387,Z387⟩,⟨Z1088,Z5268,Z1088,Z1088⟩,⟨(R (R Z2183 u110 110) u122 122),Z6811,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3351,Z7435,Z3351,Z3351⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4788,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1302 28),Z5386,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2411 63),Z6921,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3581,Z7601,Z3581,Z3581⟩⟩,⟨⟨Z771,(R Z4949 u120 120),Z771,Z771⟩,⟨Z1723,(R Z5503 u120 120),Z1723,Z1723⟩,⟨Z2644,(R Z7044 u75 75),Z2644,Z2644⟩,⟨Z3799,Z7787,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4259,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z983,(R Z5174 u112 112),Z983,Z983⟩,⟨(R u7 Z1996 7),(R Z5843 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u54 Z2891 54),Z7295,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z459,Z4635,Z459,Z459⟩,⟨(R u7 Z1143 7),(R Z5292 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z6851,Z2220,Z2220⟩,⟨Z3410,Z7461,Z3410,Z3410⟩⟩,⟨⟨Z635,Z4808,Z635,Z635⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5412 u120 120),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2472,Z6950,Z2472,Z2472⟩,⟨Z3645,Z7634,Z3645,Z3645⟩⟩,⟨⟨(R u1 Z821 1),(R Z5022 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1790,(R Z5668 u100 100),Z1790,Z1790⟩,⟨Z2664,Z7091,Z2664,Z2664⟩,⟨Z3861,Z7806,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,Z7836,(R u65 Z26 65)⟩,⟨Z895,Z5073,Z895,Z895⟩,⟨Z1832,(R Z5732 u112 112),Z1832,Z1832⟩,⟨Z2732,(R Z7179 u75 75),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z328 71),(R Z4359 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1018 u92 92),(R Z5210 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2055,(R Z6757 u75 75),Z2055,Z2055⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7350,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z503,Z4745,Z503,Z503⟩,⟨Z1198,(R Z5324 u120 120),Z1198,Z1198⟩,⟨Z2260,Z6879,Z2260,Z2260⟩,⟨Z3458,Z7490,Z3458,Z3458⟩⟩,⟨⟨Z680,(R Z4873 u120 120),Z680,Z680⟩,⟨Z1490,(R Z5457 u112 112),Z1490,Z1490⟩,⟨(R u54 Z2566 54),Z6990,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3718,Z7698,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4103,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z5094,Z942,Z942⟩,⟨Z1905,(R (R Z5771 u112 112) u120 120),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7227 u75 75),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4495 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1064,(R Z5252 u100 100),Z1064,Z1064⟩,⟨(R u121 Z2125 121),Z6789,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7391,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z557,(R Z4765 u120 120),Z557,Z557⟩,⟨(R u121 Z1268 121),(R Z5370 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,⟨Z3521,Z7557,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R Z4914 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5481 u112 112),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2620,Z7024,Z2620,Z2620⟩,⟨Z3762,Z7728,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4191,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,Z5148,Z971,Z971⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5804 u120 120),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7273 u75 75),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨Z410,(R Z4579 u120 120),Z410,Z410⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨Z2189,Z6816,Z2189,Z2189⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4792 u112 112),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5392,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2423,Z6927,Z2423,Z2423⟩,⟨Z3593,Z7608,Z3593,Z3593⟩⟩,⟨⟨Z780,Z4961,Z780,Z780⟩,⟨Z1735,(R Z5556 u120 120),Z1735,Z1735⟩,⟨Z2649,Z7061,Z2649,Z2649⟩,⟨Z3821,Z7791,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4286 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z987 28),(R Z5180 u120 120),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2012 71),(R Z5854 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7302,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z467,(R Z4655 u112 112),Z467,Z467⟩,⟨(R u7 Z1149 7),Z5298,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2236,Z6857,Z2236,Z2236⟩,⟨Z3424,Z7467,Z3424,Z3424⟩⟩,⟨⟨(R Z646 u69 69),(R Z4839 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5422,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R Z2479 u64 64),Z6965,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3652,Z7639,Z3652,Z3652⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5039 u112 112) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5674 u100 100),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2669,Z7117,Z2669,Z2669⟩,⟨Z3880,Z7811,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,Z7823,(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z5058,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R (R Z5689 u100 100) u112 112),Z1821,Z1821⟩,⟨Z2685,Z7124,Z2685,Z2685⟩⟩,⟨⟨(R u7 Z310 7),(R Z4322 u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z997,(R Z5196 u100 100),Z997,Z997⟩,⟨(R u71 Z2021 71),Z6719,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),Z7332,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z476,Z4679,Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z5307 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2241 u75 75),Z6864,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3441,Z7472,Z3441,Z3441⟩⟩,⟨⟨Z652,(R (R Z4846 u100 100) u120 120),Z652,Z652⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5428 u120 120),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u57 Z2521 57),Z6975,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3689,Z7657,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4038 u120 120),Z7846,(R u1 Z38 1)⟩,⟨Z905,Z5080,Z905,Z905⟩,⟨Z1837,(R Z5747 u120 120),Z1837,Z1837⟩,⟨Z2761,(R Z7194 u75 75),Z2761,Z2761⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4403,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1023,(R Z5215 u112 112),Z1023,Z1023⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6764,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7368,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z519,Z4753,Z519,Z519⟩,⟨Z1220,(R Z5352 u100 100),Z1220,Z1220⟩,⟨(R u124 Z2284 124),Z6886,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3491,Z7505,Z3491,Z3491⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4884 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1499 u125 125),(R Z5466 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2589,Z7005,Z2589,Z2589⟩,⟨Z3733,Z7703,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,⟨Z950,(R Z5099 u120 120),Z950,Z950⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z5783 u120 120),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7243 u75 75),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4519,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1074 u69 69),Z5259,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6795,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3318,Z7414,Z3318,Z3318⟩⟩,⟨⟨(R u28 Z563 28),(R Z4777 u112 112),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u121 Z1277 121),Z5377,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),(R Z6908 u75 75),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,Z7566,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z740 71),Z4927,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1614 32),(R Z5489 u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2634,Z7031,Z2634,Z2634⟩,⟨Z3780,Z7776,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z268,Z4223,Z268,Z268⟩,⟨Z976,(R Z5158 u112 112),Z976,Z976⟩,⟨(R u7 Z1984 7),(R Z5818 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2877 u127 127),(R Z7283 u75 75),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4603,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5281,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2204,Z6832,Z2204,Z2204⟩,⟨Z3376,Z7454,Z3376,Z3376⟩⟩,⟨⟨Z621,Z4799,Z621,Z621⟩,⟨(R u28 Z1346 28),(R Z5399 u112 112),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6935,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3614,Z7623,Z3614,Z3614⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z4996 u100 100),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5657 u100 100),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2657,Z7074,Z2657,Z2657⟩,⟨Z3830,Z7798,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3975,Z7828,(R u1 Z13 1)⟩,⟨Z873,Z5064,Z873,Z873⟩,⟨Z1825,(R (R Z5699 u100 100) u120 120),Z1825,Z1825⟩,⟨(R u124 Z2694 124),Z7154,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u7 Z316 7),Z4339,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1003,Z5200,Z1003,Z1003⟩,⟨Z2030,Z6733,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7339,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z485,(R Z4699 u120 120),Z485,Z485⟩,⟨(R u71 Z1174 71),Z5317,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2246,Z6868,Z2246,Z2246⟩,⟨Z3447,Z7481,Z3447,Z3447⟩⟩,⟨⟨Z663,(R Z4861 u112 112),Z663,Z663⟩,⟨Z1461,(R (R Z5447 u100 100) u112 112),Z1461,Z1461⟩,⟨(R u121 Z2538 121),Z6981,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3707,Z7672,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4063,Z7851,(R u1 Z42 1)⟩,⟨(R Z914 u66 66),Z5084,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7199 u75 75),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4474 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1051,Z5229,Z1051,Z1051⟩,⟨(R u57 Z2091 57),Z6777,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 (R u124 Z3102 124) 128),Z7375,(R u128 (R u124 Z3102 124) 128),(R u128 (R u124 Z3102 124) 128)⟩⟩,⟨⟨Z550,Z4758,Z550,Z550⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5356 u100 100) u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6890,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3501,Z7518,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4891 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5470 u120 120),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7012,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3741,Z7714,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z165,Z4159,Z165,Z165⟩,⟨Z961,(R Z5129 u100 100),Z961,Z961⟩,⟨Z1928,(R Z5793 u120 120),Z1928,Z1928⟩,⟨(R u63 Z2833 63),(R Z7261 u75 75),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4535,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,Z5263,Z1079,Z1079⟩,⟨Z2166,Z6804,Z2166,Z2166⟩,⟨Z3326,Z7423,Z3326,Z3326⟩⟩,⟨⟨Z585,Z4784,Z585,Z585⟩,⟨Z1288,(R Z5383 u112 112),Z1288,Z1288⟩,⟨(R u63 Z2407 63),(R Z6916 u75 75),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3564,Z7587,Z3564,Z3564⟩⟩,⟨⟨(R Z754 u75 75),Z4944,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u1 Z1672 1),(R Z5496 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7038 u75 75),Z2640,Z2640⟩,⟨Z3789,Z7780,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z288,(R Z4243 u120 120),Z288,Z288⟩,⟨Z980,Z5166,Z980,Z980⟩,⟨(R u7 Z1992 7),(R Z5838 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,(R Z7288 u75 75),Z2885,Z2885⟩⟩,⟨⟨Z452,(R Z4623 u112 112),Z452,Z452⟩,⟨(R u7 Z1137 7),Z5287,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2213,Z6838,Z2213,Z2213⟩,⟨Z3386,Z7458,Z3386,Z3386⟩⟩,⟨⟨Z629,Z4805,Z629,Z629⟩,⟨Z1358,(R Z5405 u120 120),Z1358,Z1358⟩,⟨Z2459,Z6941,Z2459,Z2459⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩,⟨⟨Z811,Z5016,Z811,Z811⟩,⟨Z1787,(R (R Z5665 u100 100) u112 112),Z1787,Z1787⟩,⟨Z2661,Z7080,Z2661,Z2661⟩,⟨Z3840,Z7802,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3991,Z7832,(R u1 Z17 1)⟩,⟨Z891,Z5068,Z891,Z891⟩,⟨Z1829,Z5719,Z1829,Z1829⟩,⟨(R (R Z2715 u100 100) u120 120),Z7166,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1012,Z5204,Z1012,Z1012⟩,⟨Z2044,(R Z6751 u75 75),Z2044,Z2044⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7344,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z491 u66 66),Z4735,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1194,Z5321,Z1194,Z1194⟩,⟨Z2253,Z6875,Z2253,Z2253⟩,⟨Z3454,Z7485,Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4868,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,Z5454,Z1484,Z1484⟩,⟨(R u121 Z2551 121),Z6987,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7682,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,Z5091,Z938,Z938⟩,⟨Z1897,(R Z5768 u112 112),Z1897,Z1897⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7220 u75 75),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4490 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1058,(R Z5248 u100 100),Z1058,Z1058⟩,⟨(R u121 Z2115 121),Z6786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7388,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u28 Z554 28),Z4762,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u57 Z1242 57),Z5364,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2332,Z6895,Z2332,Z2332⟩,⟨Z3514,Z7547,Z3514,Z3514⟩⟩,⟨⟨(R u7 Z716 7),Z4906,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1600 u96 96),Z5476,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7021,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3758,Z7723,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4170,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z968,(R Z5141 u112 112),Z968,Z968⟩,⟨Z1957,(R (R Z5799 u112 112) u120 120),Z1957,Z1957⟩,⟨Z2848,(R Z7265 u75 75),Z2848,Z2848⟩⟩,⟨⟨(R u1 Z389 1),(R Z4562 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,(R Z5270 u112 112),Z1103,Z1103⟩,⟨(R (R Z2185 u110 110) u122 122),Z6813,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3352,Z7436,Z3352,Z3352⟩⟩,⟨⟨(R Z594 u75 75),Z4789,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5387 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u63 Z2413 63),Z6923,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3585,Z7602,Z3585,Z3585⟩⟩,⟨⟨(R u32 Z774 32),Z4952,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1724,(R (R Z5529 u100 100) u120 120),Z1724,Z1724⟩,⟨Z2645,(R Z7046 u75 75),Z2645,Z2645⟩,⟨Z3800,Z7788,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4266 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u28 Z984 28),(R (R Z5175 u112 112) u120 120),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1997 7),(R (R Z5844 u112 112) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u54 Z2894 54),Z7296,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z460,(R Z4639 u120 120),Z460,Z460⟩,⟨(R u7 Z1145 7),(R Z5293 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2223,Z6852,Z2223,Z2223⟩,⟨Z3413,Z7464,Z3413,Z3413⟩⟩,⟨⟨Z638,Z4809,Z638,Z638⟩,⟨(R Z1389 u92 92),(R Z5419 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6952,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3647,Z7635,Z3647,Z3647⟩⟩,⟨⟨(R u1 Z823 1),Z5023,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5669 u100 100) u120 120),Z1791,Z1791⟩,⟨Z2665,Z7098,Z2665,Z2665⟩,⟨Z3866,Z7808,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4022 u112 112),Z7837,(R u65 Z31 65)⟩,⟨Z897,(R Z5076 u100 100),Z897,Z897⟩,⟨Z1833,(R (R Z5735 u112 112) u120 120),Z1833,Z1833⟩,⟨Z2735,(R Z7185 u75 75),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z329 71),Z4379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1019,Z5211,Z1019,Z1019⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6759 u75 75),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7363,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z514,Z4747,Z514,Z514⟩,⟨(R u32 Z1200 32),Z5332,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2267 u60 60),Z6880,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3469,Z7494,Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z4876 u112 112),Z683,Z683⟩,⟨(R (R Z1495 u94 94) u125 125),Z5458,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u54 Z2572 54),Z6991,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3719,Z7699,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4107,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R Z5095 u112 112),Z943,Z943⟩,⟨Z1911,Z5774,Z1911,Z1911⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7237 u75 75),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4499 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1067,(R Z5253 u100 100),Z1067,Z1067⟩,⟨(R u121 Z2128 121),Z6790,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7392,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z558 28),Z4768,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6899,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3524,Z7558,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4915,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5482,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2623,Z7026,Z2623,Z2623⟩,⟨Z3763,Z7729,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4195,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R Z5150 u112 112),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5807,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7274 u75 75),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4591,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1123 u94 94),(R Z5274 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2194,Z6817,Z2194,Z2194⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩,⟨⟨(R Z598 u92 92),Z4793,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5393,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2438,Z6928,Z2438,Z2438⟩,⟨Z3594,Z7613,Z3594,Z3594⟩⟩,⟨⟨Z785,(R Z4963 u120 120),Z785,Z785⟩,⟨Z1755,(R Z5566 u112 112),Z1755,Z1755⟩,⟨Z2651,Z7063,Z2651,Z2651⟩,⟨Z3823,Z7792,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4295,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z988 28),Z5183,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2013 71),(R Z5857 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),Z7303,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z469,(R Z4659 u112 112),Z469,Z469⟩,⟨(R u71 Z1158 71),Z5299,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2237 u75 75),Z6858,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3425,Z7468,Z3425,Z3425⟩⟩,⟨⟨(R Z647 u69 69),(R Z4840 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5423,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6967,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3653,Z7653,Z3653,Z3653⟩⟩,⟨⟨(R u65 Z847 65),Z5042,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5676 u100 100),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2672,Z7119,Z2672,Z2672⟩,⟨Z3881,Z7812,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,Z7824,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z5061 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1822,(R (R (R Z5690 u100 100) u112 112) u120 120),Z1822,Z1822⟩,⟨(R Z2687 u60 60),Z7127,(R Z2687 u60 60),(R Z2687 u60 60)⟩⟩,⟨⟨(R u7 Z312 7),Z4330,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z999,Z5197,Z999,Z999⟩,⟨(R u71 Z2022 71),Z6720,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7334,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z478,(R Z4683 u120 120),Z478,Z478⟩,⟨(R u71 Z1169 71),Z5313,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,Z6865,Z2242,Z2242⟩,⟨Z3443,Z7473,Z3443,Z3443⟩⟩,⟨⟨Z653,Z4853,Z653,Z653⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5443 u100 100),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u57 Z2522 57),Z6976,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3691,Z7658,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4039 u120 120),Z7848,(R u1 Z39 1)⟩,⟨Z908,(R Z5081 u112 112),Z908,Z908⟩,⟨Z1838,Z5753,Z1838,Z1838⟩,⟨Z2764,(R Z7195 u75 75),Z2764,Z2764⟩⟩,⟨⟨Z334,Z4407,Z334,Z334⟩,⟨Z1044,Z5217,Z1044,Z1044⟩,⟨Z2083,Z6771,Z2083,Z2083⟩,⟨(R u121 Z3058 121),Z7369,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4754,Z546,Z546⟩,⟨(R Z1229 u96 96),(R Z5353 u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6887,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4886 u112 112) u120 120),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1553,Z5467,Z1553,Z1553⟩,⟨Z2590,Z7006,Z2590,Z2590⟩,⟨Z3735,Z7705,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,Z4131,Z162,Z162⟩,⟨Z952,(R Z5108 u112 112),Z952,Z952⟩,⟨Z1924,Z5790,Z1924,Z1924⟩,⟨Z2825,(R Z7244 u75 75),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z366 71),Z4523,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1075 u69 69),Z5260,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6799,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,Z7416,Z3321,Z3321⟩⟩,⟨⟨(R u28 Z565 28),Z4778,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u121 Z1279 121),Z5378,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6910 u75 75),Z2401,Z2401⟩,⟨Z3550,Z7581,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z745 71),(R Z4930 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R (R Z5491 u112 112) u120 120),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2635,Z7033,Z2635,Z2635⟩,⟨Z3782,Z7777,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z269,(R Z4227 u112 112),Z269,Z269⟩,⟨Z977,Z5159,Z977,Z977⟩,⟨(R u7 Z1986 7),(R (R Z5820 u112 112) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u54 Z2879 54),(R Z7284 u75 75),(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R Z436 u75 75),Z4607,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1129,(R Z5282 u120 120),Z1129,Z1129⟩,⟨Z2207,Z6834,Z2207,Z2207⟩,⟨Z3382,Z7455,Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4801 u100 100),Z625,Z625⟩,⟨(R u28 Z1347 28),(R (R Z5400 u112 112) u120 120),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6937,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3615,Z7625,Z3615,Z3615⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5005 u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1765,(R Z5659 u100 100),Z1765,Z1765⟩,⟨Z2658,Z7075,Z2658,Z2658⟩,⟨Z3831,Z7799,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3979,Z7829,(R u1 Z14 1)⟩,⟨Z884,Z5065,Z884,Z884⟩,⟨Z1826,(R (R Z5702 u100 100) u120 120),Z1826,Z1826⟩,⟨Z2696,Z7157,Z2696,Z2696⟩⟩,⟨⟨(R u7 Z317 7),(R Z4342 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1006,(R Z5201 u112 112),Z1006,Z1006⟩,⟨Z2031,Z6739,Z2031,Z2031⟩,⟨(R u121 Z2961 121),Z7340,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4711 u120 120),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1175 71),Z5318,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2247,Z6869,Z2247,Z2247⟩,⟨Z3449,Z7482,Z3449,Z3449⟩⟩,⟨⟨(R Z673 u30 30),Z4862,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5448 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6983,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4067,Z7852,(R u1 Z44 1)⟩,⟨(R Z915 u66 66),(R Z5085 u120 120),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7200 u75 75),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4478 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1053,Z5231,Z1053,Z1053⟩,⟨(R u57 Z2093 57),Z6780,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 (R u124 Z3103 124) 128),Z7379,(R u128 (R u124 Z3103 124) 128),(R u128 (R u124 Z3103 124) 128)⟩⟩,⟨⟨Z551,Z4759,Z551,Z551⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5357 u100 100),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6892,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3503,Z7520,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z4895 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1566 63),Z5473,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7016,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3754,Z7716,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z166,(R Z4162 u112 112),Z166,Z166⟩,⟨Z964,(R Z5132 u100 100),Z964,Z964⟩,⟨Z1937,(R Z5796 u112 112),Z1937,Z1937⟩,⟨(R u63 Z2836 63),(R Z7262 u75 75),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z370 71),Z4539,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1082,Z5264,Z1082,Z1082⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,⟨Z3328,Z7425,Z3328,Z3328⟩⟩,⟨⟨Z587,Z4785,Z587,Z587⟩,⟨(R u28 Z1290 28),Z5384,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2408,Z6917,Z2408,Z2408⟩,⟨Z3569,Z7597,Z3569,Z3569⟩⟩,⟨⟨Z758,(R Z4945 u112 112),Z758,Z758⟩,⟨Z1712,Z5499,Z1712,Z1712⟩,⟨Z2642,(R Z7039 u75 75),Z2642,Z2642⟩,⟨Z3793,Z7781,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z289,Z4254,Z289,Z289⟩,⟨(R u28 Z981 28),(R Z5169 u120 120),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1993 7),(R Z5839 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z7289 u75 75),Z2888,Z2888⟩⟩,⟨⟨Z453,Z4627,Z453,Z453⟩,⟨(R u7 Z1139 7),Z5288,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,Z6848,Z2216,Z2216⟩,⟨Z3388,Z7459,Z3388,Z3388⟩⟩,⟨⟨Z631,(R Z4806 u112 112),Z631,Z631⟩,⟨Z1378,Z5408,Z1378,Z1378⟩,⟨Z2461,Z6942,Z2461,Z2461⟩,⟨Z3642,Z7630,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),Z5017,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5666 u100 100),Z1788,Z1788⟩,⟨Z2662,Z7081,Z2662,Z2662⟩,⟨Z3841,Z7803,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4002 u100 100),Z7833,(R u1 Z18 1)⟩,⟨Z892,Z5069,Z892,Z892⟩,⟨Z1830,(R Z5722 u120 120),Z1830,Z1830⟩,⟨Z2719,Z7167,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4355,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1015,(R Z5205 u120 120),Z1015,Z1015⟩,⟨Z2047,(R Z6755 u75 75),Z2047,Z2047⟩,⟨Z3018,Z7348,Z3018,Z3018⟩⟩,⟨⟨(R Z492 u66 66),Z4736,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1195,Z5322,Z1195,Z1195⟩,⟨Z2255,Z6876,Z2255,Z2255⟩,⟨Z3455,Z7486,Z3455,Z3455⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4869 u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,Z5455,Z1485,Z1485⟩,⟨(R Z2556 u97 97),Z6988,(R Z2556 u97 97),(R Z2556 u97 97)⟩,⟨Z3715,Z7684,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4095 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,Z5092,Z940,Z940⟩,⟨Z1899,(R Z5769 u112 112),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7223 u75 75),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4491 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,(R Z5249 u100 100),Z1060,Z1060⟩,⟨(R u121 Z2119 121),Z6787,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z3229 63),Z7389,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z555,Z4763,Z555,Z555⟩,⟨(R u57 Z1248 57),Z5367,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,⟨Z3517,Z7548,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),Z4911,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5477,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2613,Z7022,Z2613,Z2613⟩,⟨Z3759,Z7726,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4171,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z969,Z5142,Z969,Z969⟩,⟨Z1963,Z5802,Z1963,Z1963⟩,⟨Z2863,(R Z7267 u75 75),Z2863,Z2863⟩⟩,⟨⟨(R u1 Z392 1),Z4571,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨(R (R Z2187 u110 110) u122 122),Z6814,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3353,Z7437,Z3353,Z3353⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4790,(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1322,(R Z5390 u112 112),Z1322,Z1322⟩,⟨(R u63 Z2415 63),Z6925,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3589,Z7603,Z3589,Z3589⟩⟩,⟨⟨(R u32 Z775 32),Z4958,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1726,Z5545,Z1726,Z1726⟩,⟨Z2646,(R Z7049 u75 75),Z2646,Z2646⟩,⟨Z3806,Z7789,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4278,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u28 Z985 28),Z5178,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2007 71),(R (R Z5847 u112 112) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z7298,Z2897,Z2897⟩⟩,⟨⟨Z461,(R Z4651 u112 112),Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z5294 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2226,Z6854,Z2226,Z2226⟩,⟨Z3415,Z7465,Z3415,Z3415⟩⟩,⟨⟨Z641,(R Z4810 u120 120),Z641,Z641⟩,⟨(R (R Z1390 u75 75) u92 92),Z5420,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6955,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z7636,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z840 65),(R Z5026 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,(R Z5672 u100 100),Z1808,Z1808⟩,⟨Z2666,Z7103,Z2666,Z2666⟩,⟨Z3868,Z7809,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R Z4023 u112 112),Z7843,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z899,Z5077,Z899,Z899⟩,⟨Z1834,Z5739,Z1834,Z1834⟩,⟨(R Z2745 u61 61),(R Z7189 u75 75),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4387,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1020 u92 92),Z5212,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6760 u75 75),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3032 57),Z7365,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,(R Z4748 u120 120),Z515,Z515⟩,⟨Z1201,(R Z5333 u112 112),Z1201,Z1201⟩,⟨(R u124 Z2271 124),Z6881,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3470,Z7497,Z3470,Z3470⟩⟩,⟨⟨Z689,Z4877,Z689,Z689⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5461 u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2576,Z7002,Z2576,Z2576⟩,⟨Z3722,Z7700,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z141,(R Z4111 u120 120),Z141,Z141⟩,⟨Z945,Z5096,Z945,Z945⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5776 u120 120),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7239 u75 75),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4501 u100 100) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),(R Z5254 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2131 u97 97),Z6791,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7396,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z559,Z4769,Z559,Z559⟩,⟨(R u121 Z1271 121),Z5374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6900,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3525,Z7561,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),Z4917,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1605 u127 127),Z5484,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2629,Z7027,Z2629,Z2629⟩,⟨Z3764,Z7769,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4199,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,Z5151,Z973,Z973⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5808 u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2874 u120 120),(R Z7275 u75 75),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4594 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5277,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2196,Z6818,Z2196,Z2196⟩,⟨Z3372,Z7442,Z3372,Z3372⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1341,(R Z5394 u120 120),Z1341,Z1341⟩,⟨Z2440,Z6929,Z2440,Z2440⟩,⟨Z3595,Z7614,Z3595,Z3595⟩⟩,⟨⟨Z795,(R Z4967 u100 100),Z795,Z795⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z5572,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2652,Z7064,Z2652,Z2652⟩,⟨Z3824,Z7793,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4298,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z989,(R Z5184 u120 120),Z989,Z989⟩,⟨(R u71 Z2016 71),(R Z5863 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7323,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z470,(R (R Z4663 u112 112) u120 120),Z470,Z470⟩,⟨(R u71 Z1161 71),(R Z5300 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2238 u75 75),Z6859,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3427,Z7469,Z3427,Z3427⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4842 u100 100) u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5424 u112 112),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2507,Z6968,Z2507,Z2507⟩,⟨Z3661,Z7654,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z5044 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u97 97),(R (R Z5677 u100 100) u120 120),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2676,Z7120,Z2676,Z2676⟩,⟨Z3882,Z7813,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3927 u100 100),Z7825,(R u1 Z7 1)⟩,⟨Z859,Z5062,Z859,Z859⟩,⟨Z1823,(R Z5693 u100 100),Z1823,Z1823⟩,⟨Z2689,Z7143,Z2689,Z2689⟩⟩,⟨⟨(R u7 Z314 7),Z4334,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1000,Z5198,Z1000,Z1000⟩,⟨(R u71 Z2023 71),Z6727,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7337,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z479,Z4695,Z479,Z479⟩,⟨(R u71 Z1171 71),(R Z5315 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6866,Z2243,Z2243⟩,⟨Z3445,Z7479,Z3445,Z3445⟩⟩,⟨⟨Z654,(R Z4856 u120 120),Z654,Z654⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z5444 u100 100),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2530,Z6978,Z2530,Z2530⟩,⟨Z3694,Z7663,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4051,Z7849,(R u1 Z40 1)⟩,⟨(R Z911 u66 66),Z5082,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1839,(R Z5754 u112 112),Z1839,Z1839⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7197 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4411 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1046,Z5218,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6774,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7372,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,(R Z4756 u100 100),Z547,Z547⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5354 u100 100),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4889,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u32 Z1554 32),Z5468,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2596,Z7007,Z2596,Z2596⟩,⟨Z3737,Z7707,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,Z4135,Z163,Z163⟩,⟨Z954,Z5109,Z954,Z954⟩,⟨Z1925,Z5791,Z1925,Z1925⟩,⟨(R u63 Z2827 63),(R Z7247 u75 75),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4527 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R Z5261 u112 112),Z1076,Z1076⟩,⟨(R (R Z2162 u46 46) u58 58),Z6801,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,Z7418,Z3322,Z3322⟩⟩,⟨⟨(R u28 Z566 28),Z4780,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u121 Z1280 121),(R Z5379 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2402,(R Z6911 u75 75),Z2402,Z2402⟩,⟨Z3551,Z7584,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z746 71),(R Z4934 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5494,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2638,Z7034,Z2638,Z2638⟩,⟨Z3784,Z7778,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z270,Z4231,Z270,Z270⟩,⟨(R u28 Z978 28),Z5160,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1987 7),(R Z5825 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u54 Z2882 54),(R Z7285 u75 75),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z440,(R Z4610 u120 120),Z440,Z440⟩,⟨(R u7 Z1132 7),(R Z5285 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,Z6835,Z2210,Z2210⟩,⟨Z3384,Z7456,Z3384,Z3384⟩⟩,⟨⟨Z626,Z4803,Z626,Z626⟩,⟨(R u28 Z1349 28),Z5403,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6939,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3620,Z7627,Z3620,Z3620⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5009 u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1773,(R (R Z5660 u100 100) u120 120),Z1773,Z1773⟩,⟨Z2659,Z7077,Z2659,Z2659⟩,⟨Z3833,Z7800,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3983,Z7830,(R u1 Z15 1)⟩,⟨Z885,(R Z5066 u112 112),Z885,Z885⟩,⟨Z1827,Z5713,Z1827,Z1827⟩,⟨(R u124 Z2701 124),Z7163,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4343 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1008,Z5202,Z1008,Z1008⟩,⟨Z2041,Z6744,Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z7341,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z488 u66 66),Z4733,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1182,Z5319,Z1182,Z1182⟩,⟨Z2249,Z6872,Z2249,Z2249⟩,⟨Z3451,Z7483,Z3451,Z3451⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4864,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5449 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6984,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3710,Z7674,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z916 u66 66),Z5088,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1893,(R Z5758 u120 120),Z1893,Z1893⟩,⟨(R Z2771 u125 125),(R Z7201 u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4486 u100 100) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1054,(R Z5232 u120 120),Z1054,Z1054⟩,⟨(R u57 Z2095 57),Z6784,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3105 124),Z7380,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u28 Z552 28),Z4760,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5359 u100 100),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6893,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3505,Z7535,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z4898 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1590,(R Z5474 u112 112),Z1590,Z1590⟩,⟨(R Z2610 u122 122),Z7018,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3756,Z7717,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z184,(R Z4163 u112 112),Z184,Z184⟩,⟨Z966,(R Z5133 u100 100),Z966,Z966⟩,⟨Z1951,(R Z5797 u112 112),Z1951,Z1951⟩,⟨Z2838,(R Z7263 u75 75),Z2838,Z2838⟩⟩,⟨⟨Z386,(R Z4541 u120 120),Z386,Z386⟩,⟨(R u54 Z1083 54),(R Z5265 u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2177,Z6809,Z2177,Z2177⟩,⟨Z3341,Z7433,Z3341,Z3341⟩⟩,⟨⟨Z590,(R Z4787 u100 100),Z590,Z590⟩,⟨(R u28 Z1291 28),Z5385,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2409 63),Z6920,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3570,Z7598,Z3570,Z3570⟩⟩,⟨⟨(R u32 Z770 32),Z4946,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1714,(R Z5500 u120 120),Z1714,Z1714⟩,⟨Z2643,(R Z7042 u75 75),Z2643,Z2643⟩,⟨Z3795,Z7785,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z293,Z4255,Z293,Z293⟩,⟨Z982,(R Z5172 u112 112),Z982,Z982⟩,⟨(R u7 Z1995 7),(R (R Z5840 u112 112) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u54 Z2890 54),(R Z7292 u75 75),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z456,Z4631,Z456,Z456⟩,⟨(R u7 Z1141 7),(R Z5289 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2217,Z6849,Z2217,Z2217⟩,⟨Z3390,Z7460,Z3390,Z3390⟩⟩,⟨⟨Z632,Z4807,Z632,Z632⟩,⟨Z1385,(R Z5409 u120 120),Z1385,Z1385⟩,⟨Z2463,Z6945,Z2463,Z2463⟩,⟨Z3644,Z7631,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z5018 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R Z5667 u100 100),Z1789,Z1789⟩,⟨Z2663,Z7088,Z2663,Z2663⟩,⟨Z3854,Z7804,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,Z7835,(R u65 Z25 65)⟩,⟨Z894,(R Z5070 u120 120),Z894,Z894⟩,⟨Z1831,Z5728,Z1831,Z1831⟩,⟨(R u54 Z2726 54),Z7172,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4358 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1017 u92 92),Z5208,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2053,(R Z6756 u75 75),Z2053,Z2053⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7349,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z500,Z4742,Z500,Z500⟩,⟨(R u32 Z1197 32),Z5323,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2257,Z6878,Z2257,Z2257⟩,⟨Z3456,Z7488,Z3456,Z3456⟩⟩,⟨⟨Z679,Z4870,Z679,Z679⟩,⟨Z1487,Z5456,Z1487,Z1487⟩,⟨Z2560,Z6989,Z2560,Z2560⟩,⟨Z3716,Z7697,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z941,Z5093,Z941,Z941⟩,⟨Z1900,(R Z5770 u112 112),Z1900,Z1900⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7225 u75 75),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4494 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1062,(R (R Z5251 u100 100) u112 112),Z1062,Z1062⟩,⟨(R u121 Z2121 121),Z6788,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u63 Z3231 63),Z7390,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u28 Z556 28),Z4764,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1265 121),Z5369,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,⟨Z3519,Z7549,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),Z4912,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5478 u120 120),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2619,Z7023,Z2619,Z2619⟩,⟨Z3760,Z7727,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4178 u120 120),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z970,(R Z5145 u120 120),Z970,Z970⟩,⟨(R (R Z1971 u110 110) u118 118),Z5803,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2864,(R Z7268 u75 75),Z2864,Z2864⟩⟩,⟨⟨(R u1 Z398 1),Z4575,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨(R (R Z2188 u110 110) u122 122),Z6815,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3355,Z7439,Z3355,Z3355⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4791,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5391,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2418 63),Z6926,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3591,Z7604,Z3591,Z3591⟩⟩,⟨⟨(R u32 Z777 32),Z4960,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1729,(R Z5548 u120 120),Z1729,Z1729⟩,⟨Z2647,Z7059,Z2647,Z2647⟩,⟨Z3818,Z7790,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4283,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z986,Z5179,Z986,Z986⟩,⟨(R u71 Z2010 71),Z5853,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2903 u64 64),Z7300,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z462,(R Z4654 u112 112),Z462,Z462⟩,⟨(R u7 Z1148 7),(R (R Z5295 u112 112) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2232,Z6856,Z2232,Z2232⟩,⟨Z3422,Z7466,Z3422,Z3422⟩⟩,⟨⟨Z644,(R Z4823 u120 120),Z644,Z644⟩,⟨(R (R Z1391 u75 75) u92 92),Z5421,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6962,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3651,Z7638,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z5036 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5673 u100 100) u112 112),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2667,Z7107,Z2667,Z2667⟩,⟨Z3875,Z7810,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4031,Z7844,(R u1 Z36 1)⟩,⟨Z901,Z5078,Z901,Z901⟩,⟨Z1835,(R Z5740 u120 120),Z1835,Z1835⟩,⟨Z2757,(R Z7191 u75 75),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z331 71),Z4391,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1021 u92 92),Z5213,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6761 u75 75),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7366,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨Z517,Z4751,Z517,Z517⟩,⟨Z1205,Z5336,Z1205,Z1205⟩,⟨Z2272,(R Z6884 u75 75),Z2272,Z2272⟩,⟨Z3471,Z7499,Z3471,Z3471⟩⟩,⟨⟨(R Z699 u94 94),(R Z4880 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5464,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u54 Z2579 54),Z7003,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3729,Z7701,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z156,Z4123,Z156,Z156⟩,⟨Z947,Z5097,Z947,Z947⟩,⟨(R (R Z1920 u69 69) u97 97),Z5779,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7240 u75 75),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4502 u100 100) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1072 u69 69),(R (R Z5255 u100 100) u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2136,Z6793,Z2136,Z2136⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7404,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u28 Z560 28),Z4773,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1274 121),(R Z5375 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6905 u75 75),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3545,Z7562,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R Z4918 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5485 u120 120),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2632,Z7028,Z2632,Z2632⟩,⟨Z3773,Z7771,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z974,Z5152,Z974,Z974⟩,⟨Z1977,(R Z5811 u120 120),Z1977,Z1977⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7276 u75 75),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4595 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5278 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2198,Z6825,Z2198,Z2198⟩,⟨Z3373,Z7443,Z3373,Z3373⟩⟩,⟨⟨Z609,Z4795,Z609,Z609⟩,⟨(R u28 Z1343 28),(R Z5397 u112 112),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6931,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3596,Z7615,Z3596,Z3596⟩⟩,⟨⟨(R Z805 u96 96),(R Z4994 u100 100),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R Z5574 u120 120),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2655,Z7071,Z2655,Z2655⟩,⟨Z3825,Z7794,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z4303 u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z990 28),(R Z5187 u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),Z7328,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z472,Z4674,Z472,Z472⟩,⟨(R u71 Z1163 71),Z5303,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2239 u75 75),Z6860,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3428,Z7470,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u69 69),(R Z4843 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5425,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u57 Z2509 57),Z6971,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7655,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R Z5048 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R (R Z5680 u100 100) u112 112),Z1819,Z1819⟩,⟨Z2678,Z7121,Z2678,Z2678⟩,⟨Z3883,Z7814,Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35598 ok35598)
