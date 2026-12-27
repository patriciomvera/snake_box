import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s36570 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1053936878858616876) (lf 12819095703) (lf 12819095703)) (node (lf 106115691389105) (lf 909828288926007304) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108608643239) (lf 8191264189316566958122) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9740205152083120300038) (lf 837755301926486044) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 819750800901554310) (lf 105561169920064) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 7674737324360576057356) (lf 40136939708425) (lf 40136939708425)) (lf 679987)) (node (node (lf 3288604689) (lf 918836583665713163) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 909811794976522266) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 909828289865531414) (lf 14027448523) (lf 14027448523)) (lf 3326217)) (node (node (lf 1515657) (lf 128650914381835) (lf 1515657) (lf 1515657)) (node (lf 855785096552530070) (lf 5534689829625983565832) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245066955) (lf 8191264183819008819232) (lf 122610245066955) (lf 122610245066955)) (lf 3309873))) (node (node (node (lf 1597573) (lf 3506533) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 112155823800372) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 8191291192222633558024) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 8191264192615101841456) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 102263909990440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267570048622602) (lf 981896877006602316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 7305649324896429572116) (lf 129207314784459) (lf 129207314784459)) (lf 8121147447)) (node (node (lf 1812111379) (lf 112159246352456) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 1103478676869480486) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 7305631313796454940698) (lf 6510223439) (lf 6510223439)) (lf 3162391)) (node (node (lf 120409073868947) (lf 1026906485001322524) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911276715) (lf 6272568599774962565128) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 909828290805055524) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 7527109351664846848054) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 8191020978444014092300) (lf 1613893) (lf 1613893)) (node (lf 15906726117) (lf 127556906319946) (lf 15906726117) (lf 15906726117))) (node (node (lf 385041) (lf 94564442800139) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 128650914381920) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920104460) (lf 7305793440084505690132) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1810621)) (node (node (lf 10182836931262867980292) (lf 112159515148364) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105564995960976) (lf 1103512762401538096) (lf 105564995960976) (lf 105564995960976)) (node (lf 5704933443) (lf 7453367395972985421850) (lf 5704933443) (lf 5704933443)) (lf 3490077)) (node (node (lf 86322065875085) (lf 112155286896680) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 6493974564656153624584) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 7674638259462424887334) (lf 1859683) (lf 1859683)) (lf 3195205))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 981884780768084022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026932878448541828) (lf 7453232280287582666764) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911023) (lf 8191246189211708604484) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695883) (lf 126450682724363) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 1103463281961631756) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 7305631311597431685142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3260675)) (node (node (lf 1237141) (lf 126452897726560) (lf 1237141) (lf 1237141)) (node (lf 1387172460461703188) (lf 127556905771082) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 828759099197227040) (lf 1826967) (lf 1826967)) (lf 3522857)) (node (node (lf 2214846487) (lf 819749695013699628) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309487) (lf 7231871349203642138632) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603345245797105700) (lf 1044943976341749798) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3539277)))) (node (node (node (node (lf 286727) (lf 3277151) (lf 286727) (lf 286727)) (node (lf 35736342749213) (lf 981884780365135924) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744817) (lf 1071957875511640072) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 909828291610361904) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 106507) (lf 981870490002604060) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 1053947873035288640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 8781559983183671934988) (lf 58829174317131) (lf 58829174317131)) (lf 2007219)) (node (node (lf 10805715085) (lf 1035930175722176523) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1103490771094913056) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 7453340372176197894166) (lf 13893198023) (lf 13893198023)) (lf 3260685)) (node (node (lf 50031738724379) (lf 981870486713860124) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 828743704423596040) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 7305658340891777351716) (lf 999920078253867210) (lf 999920078253867210)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 1335331) (lf 119852807913524) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 5682263784414951669772) (lf 5570617411) (lf 5570617411)) (node (lf 1630361895557480490) (lf 891817192172601406) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552868493) (lf 9060483112) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1053954471044661324) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 7305658332095684329492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 206716307161204)) (node (node (lf 10134659219) (lf 125353386082376) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 909818392046288934) (lf 3288703017) (lf 3288703017)) (node (lf 6510223433) (lf 828753601236353050) (lf 6510223433) (lf 6510223433)) (lf 3293463)) (node (node (lf 8043618172539877081226) (lf 918828887084204072) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221098) (lf 7305586267904576503816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070927) (lf 7453340379872779288612) (lf 14967070927) (lf 14967070927)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (node (lf 55528894275619) (lf 864791192066850870) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 7453160222693544607756) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676909) (lf 1071971072872398928) (lf 15906676909) (lf 15906676909))) (node (node (lf 385031) (lf 94566053412875) (lf 385031) (lf 385031)) (node (lf 1351106279510458380) (lf 666607519493423112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301387) (lf 7674737328758622568468) (lf 121510062301387) (lf 121510062301387)) (lf 17248805055)) (node (node (lf 85771907383428) (lf 126450682986507) (lf 85771907383428) (lf 85771907383428)) (node (lf 3959857203) (lf 134704134553680) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 7674755346455666966554) (lf 1728707) (lf 1728707)) (lf 3244321)) (node (node (lf 103914654638221) (lf 112155823800360) (lf 103914654638221) (lf 103914654638221)) (node (lf 34638576148511) (lf 7305631303900850290696) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024067) (lf 909828290939273254) (lf 6913024067) (lf 6913024067)) (lf 3211591))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 30239321546787) (lf 1026920778652483638) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630279) (lf 7305703363693911605260) (lf 1630279) (lf 1630279)) (node (lf 24696963120) (lf 1044949476047454278) (lf 24696963120) (lf 24696963120))) (node (node (lf 1433759) (lf 9329115188) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 1103490769752735756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898083468) (lf 7305649325995941199894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3350935)) (node (node (lf 12416376969) (lf 8053850123) (lf 12416376969) (lf 12416376969)) (node (lf 30239992635415) (lf 134706148212846) (lf 30239992635415) (lf 30239992635415)) (node (lf 122059885166742) (lf 891813892027105312) (lf 122059885166742) (lf 122059885166742)) (lf 3260715)) (node (node (lf 4228112411) (lf 819749698234925100) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 1044926382142177288) (lf 12819292335) (lf 12819292335)) (node (lf 125909316706469) (lf 8781559997477323096102) (lf 125909316706469) (lf 125909316706469)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 102262634922036) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115557105825) (lf 7674728314962298044424) (lf 106115557105825) (lf 106115557105825)) (node (lf 1071984270166999206) (lf 7453340386469849055280) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1155211) (lf 85769960259591) (lf 1155211) (lf 1155211)) (node (lf 26940786647049) (lf 1053947873974894656) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 7674521155976508391444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 134155586912434)) (node (node (lf 11879456905) (lf 105562176553024) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1103473179177041956) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 7674728322658879438870) (lf 16040714439) (lf 16040714439)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 819740902141902876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 7453151213295266594824) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 6494019616045590200356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 119853210615860) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 6272559594774731063308) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962027) (lf 909834889216999492) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 9060679720) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167022243) (lf 126451891093588) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478159274122) (lf 7305703368091958116372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105581)) (node (node (lf 10403111059) (lf 8053653515) (lf 10403111059) (lf 10403111059)) (node (lf 4362477609) (lf 134705745051690) (lf 4362477609) (lf 4362477609)) (node (lf 14027440332) (lf 7305703371390492999706) (lf 14027440332) (lf 14027440332)) (lf 3244315)) (node (node (lf 15944730714125) (lf 128649974415400) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 5903651732698609958920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967070879) (lf 7674755351953225105444) (lf 14967070879) (lf 14967070879)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 100062001168438) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042086981) (lf 7453178237092054122508) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 7674728344649111994430) (lf 7449927759) (lf 7449927759))) (node (node (lf 81605370723245044590002182) (lf 102258474123275) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 1103478674856214536) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 1044946174157078548) (lf 112713566560397) (lf 112713566560397)) (lf 17181687998)) (node (node (lf 1252030385236402182) (lf 119855827910746) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12550856883) (lf 134705745215550) (lf 12550856883) (lf 12550856883)) (node (lf 1531287650685304900) (lf 7453223284083444187168) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227941)) (node (node (lf 6936696433977169445004) (lf 8053751848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11732412989545260630046) (lf 1044923083607244808) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 3342663))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 102262635036730) (lf 56628003266595) (lf 56628003266595)) (node (lf 56630151012419) (lf 909828289194442764) (lf 56630151012419) (lf 56630151012419)) (lf 958563)) (node (node (lf 1187857) (lf 100060390408203) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 134705744871444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 7305658333195195957270) (lf 6376005711) (lf 6376005711)) (lf 3514795)) (node (node (lf 12416458901) (lf 1053967666459263076) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578646) (lf 5903588682303826657288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 7305766425083811184672) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3440941)) (node (node (lf 6375858207) (lf 918828890037256236) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028272) (lf 828759097586614280) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 909828291207708714) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 5637734452) (lf 10805829789) (lf 10805829789)) (node (lf 9445602264933595545776) (lf 1044943974328483848) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638249700) (lf 7453376415266868084784) (lf 15638249700) (lf 15638249700))) (node (node (lf 1155085) (lf 94560953106443) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 8053850184) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 7674539170375017906196) (lf 120410416455883) (lf 120410416455883)) (lf 958549)) (node (node (lf 14027202705) (lf 1026926274868150283) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 909817292534661156) (lf 16040452263) (lf 16040452263)) (node (lf 44535523156041) (lf 7674755344256643710998) (lf 44535523156041) (lf 44535523156041)) (lf 3326223)) (node (node (lf 120407194837147) (lf 918820093944234012) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414162721943142426) (lf 5682272789415183171592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 121510666272924) (lf 7453277329477995986980) (lf 121510666272924) (lf 121510666272924)) (lf 3391803))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 8053850164) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690218) (lf 936857586492899398) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046286980976582794) (lf 819749699509993516) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8633913991695749628042) (lf 1035947769116541018) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 909828289731313684) (lf 42336231399437) (lf 42336231399437)) (lf 2007261)) (node (node (lf 1220629) (lf 1026932871938015243) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 1103490772168654896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027440272) (lf 936849887898239002) (lf 14027440272) (lf 14027440272)) (lf 3375389)) (node (node (lf 1279038238836817932) (lf 1053944574500093992) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559213) (lf 7453178234893030866952) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818512) (lf 7453250308979743342630) (lf 193520556818512) (lf 193520556818512)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565667) (lf 918834385984782390) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 7453223273088327909388) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040943847) (lf 7674755366246876266558) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433745) (lf 112155286732811) (lf 1433745) (lf 1433745)) (node (lf 103915460059277) (lf 1103492968507588616) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 828747003898052630) (lf 121510062301325) (lf 121510062301325)) (lf 3187075)) (node (node (lf 100615985488019) (lf 119854821228555) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 134705745264708) (lf 12550824083) (lf 12550824083)) (node (lf 1827027) (lf 7453232291282698944544) (lf 1827027) (lf 1827027)) (lf 3260711)) (node (node (lf 8117414155484147122316) (lf 126451891093544) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575611) (lf 6272640657369000624136) (lf 12953575611) (lf 12953575611)) (node (lf 15772442819) (lf 7453367402570055188518) (lf 15772442819) (lf 15772442819)) (lf 3375437))) (node (node (node (lf 9740061023700435124228) (lf 105562176487435) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811120685952419553286) (lf 102262635233338) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736546106338197510) (lf 7305793435686459179020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974931)) (node (node (lf 5435957261) (lf 100063611633671) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1103490770423824406) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 7305703369191469744150) (lf 7449731147) (lf 7449731147)) (lf 3211529)) (node (node (lf 1515669) (lf 1053968763756265483) (lf 1515669) (lf 1515669)) (node (lf 101717107859607) (lf 7231754255613330292744) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 7453376406470775062560) (lf 122610379350219) (lf 122610379350219)) (lf 3178801)) (node (node (lf 14966595743) (lf 1053936877919010860) (lf 14966595743) (lf 14966595743)) (node (lf 175926222913568) (lf 7674638242969750470664) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808136231) (lf 7453367404769078444074) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3162463) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 100060390408244) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389089) (lf 936849886690279432) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777095) (lf 1044946175633473578) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9731907717) (lf 864776899690758172) (lf 9731907717) (lf 9731907717)) (node (lf 1035923583015338118) (lf 918839885153534016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 1044943974596919308) (lf 44535120453641) (lf 44535120453641)) (lf 13651122103079349665842)) (node (node (lf 5436088337) (lf 102263910203450) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1103492969715548186) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 936849887629803542) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 828750302433935496) (lf 128652189565034) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 828762948696850582) (lf 5903624711100845686792) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610245066907) (lf 8781559994178788212768) (lf 122610245066907) (lf 122610245066907)) (lf 3375413))) (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 981896874993221684) (lf 106113677893777) (lf 106113677893777)) (node (lf 4765294659) (lf 1044949471886704648) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1044946176036126768) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136398098442) (lf 9060286504) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 90068884532267569981440010) (lf 112158239883340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 7453223277486374420500) (lf 120410416439491) (lf 120410416439491)) (lf 7986798647)) (node (node (lf 1812127763) (lf 9060384840) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 101166210785318) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750395977) (lf 7453205266386399789082) (lf 53331750395977) (lf 53331750395977)) (lf 3211543)) (node (node (lf 6862900449933387776138) (lf 1035913684256079900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 6493929528659879837704) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393756454942) (lf 936849888569327652) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162431))) (node (node (node (lf 2483134469) (lf 3457393) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 837769594302578742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181763) (lf 1044916486805815308) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906726093) (lf 1071967774337515594) (lf 15906726093) (lf 15906726093))) (node (node (lf 647185) (lf 1026915279751708683) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1035953266674679908) (lf 26941055082509) (lf 26941055082509)) (node (lf 1495237412451287052) (lf 7453367392674450538516) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1153055660864929980)) (node (node (lf 10182981046450943836164) (lf 9060483156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105564995944592) (lf 134702926594110) (lf 105564995944592) (lf 105564995944592)) (node (lf 5704933395) (lf 7674728324857902694426) (lf 5704933395) (lf 5704933395)) (lf 3522845)) (node (node (lf 103914386186389) (lf 5637734440) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356244527) (lf 828750301493461000) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3227973))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 981884782378696758) (lf 125355399856260) (lf 125355399856260)) (node (lf 125357547602052) (lf 7674593209172499939340) (lf 125357547602052) (lf 125357547602052)) (node (lf 1076488969238724782) (lf 1044943978355015748) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302663) (lf 128649974415371) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 1103472078054785036) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 7453205264187376533526) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3293443)) (node (node (lf 10805764233) (lf 126450683084811) (lf 10805764233) (lf 10805764233)) (node (lf 11363716796102272647188) (lf 134705745313866) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1630359) (lf 7305703374689027883040) (lf 1630359) (lf 1630359)) (lf 3162411)) (node (node (lf 4228128799) (lf 7527091331768779194412) (lf 4228128799) (lf 4228128799)) (node (lf 12819325111) (lf 7305658325498614562824) (lf 12819325111) (lf 12819325111)) (node (lf 13134604253569890156580) (lf 7674755353052736733222) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 53330676293663) (lf 100062001020980) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 7453340364479616499720) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407143526567) (lf 936849889374634032) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 85770967449628) (lf 221195) (lf 221195)) (node (lf 26940786663461) (lf 105561170116672) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 1044949472155140108) (lf 58829979623499) (lf 58829979623499)) (lf 1859795)) (node (node (lf 11879456909) (lf 1053944576715079738) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 909815093511405600) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 7674701301061115166742) (lf 14966972619) (lf 14966972619)) (lf 3293453)) (node (node (lf 32437673615379) (lf 85769960357916) (lf 32437673615379) (lf 32437673615379)) (node (lf 12886417590) (lf 7010429355525432049672) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867162) (lf 7453232293481722200100) (lf 999920078253867162) (lf 999920078253867162)) (lf 3506485))) (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 2617548835) (lf 6443139124) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 5903624713299868942348) (lf 6644359235) (lf 6644359235)) (node (lf 131407546245323) (lf 909831590682116158) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293049477) (lf 126450682626059) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204227498147) (lf 119854821228628) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634004080183119200394) (lf 7453232284685629177876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 25233924212)) (node (node (lf 10403094675) (lf 126452897726536) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605713) (lf 134705745018918) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750363153) (lf 7305658335394219212826) (lf 53331750363153) (lf 53331750363153)) (lf 3326231)) (node (node (lf 1286173) (lf 1026915279751708712) (lf 1286173) (lf 1286173)) (node (lf 855787295844221082) (lf 7453160220494521352200) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1827035) (lf 7453367401470543560740) (lf 1827035) (lf 1827035)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 29140078370853) (lf 918834384642572342) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 7674521151578461880332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 130857454469230) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 94567329103916) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 675614718748180488) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912724082829) (lf 1044943975133790228) (lf 114912724082829) (lf 114912724082829)) (lf 16040845503)) (node (node (lf 1237015) (lf 128652189450324) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 16443572408) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 8191264180520473935898) (lf 1728659) (lf 1728659)) (lf 3277089)) (node (node (lf 121506840682637) (lf 1026932871938015272) (lf 121506840682637) (lf 121506840682637)) (node (lf 96111964126363120197550110) (lf 7453205256490795139080) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 936849888703545382) (lf 15504023779) (lf 15504023779)) (lf 3227975))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 1035927977907241014) (lf 30239724216359) (lf 30239724216359)) (node (lf 43435608825923) (lf 7453277316283856453644) (lf 43435608825923) (lf 43435608825923)) (node (lf 202317522141232) (lf 8191291228506517274698) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1695903) (lf 837769595577647158) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 909804098395127820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 7453223278585886048278) (lf 1695823) (lf 1695823)) (lf 3416479)) (node (node (lf 1237129) (lf 9329115232) (lf 1237129) (lf 1237129)) (node (lf 34638307581975) (lf 5460866824533992112136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 909828290536620064) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 6375596059) (lf 837764096744439852) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 7305676339897124077576) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307766132901) (lf 1044949473899970598) (lf 130307766132901) (lf 130307766132901)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 10625756950164884652048) (lf 105559559241780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115288670369) (lf 1044942874816839688) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071983720075411622) (lf 7305793455477668479024) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 85770967646236) (lf 1269899) (lf 1269899)) (node (lf 1333091880732508196) (lf 112158239719496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291179273090748661770) (lf 828747003763834900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007157)) (node (node (lf 14026940553) (lf 918839882200645643) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 1103478676735262756) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 7453376400973216923670) (lf 16040845519) (lf 16040845519)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 837755300651417628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629418) (lf 7674512142180183867400) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832853197) (lf 7453250307880231714852) (lf 14832853197) (lf 14832853197)) (lf 3424567))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1035947767908483124) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 6493920523659648335884) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 936856486981271620) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 8053391371) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6862972516324592599178) (lf 128650914381908) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 7453277320681902964756) (lf 1679437) (lf 1679437)) (lf 2105565)) (node (node (lf 12013756563) (lf 9329115208) (lf 12013756563) (lf 12013756563)) (node (lf 91880723694654925561987088) (lf 134702523875376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 114912791199888) (lf 7453277323980437848090) (lf 114912791199888) (lf 114912791199888)) (lf 3277083)) (node (node (lf 18143888187405) (lf 8053489704) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559227) (lf 6125012661583527231496) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 1044949473765752868) (lf 1827023) (lf 1827023)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1053942375476953142) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412128261) (lf 7305631306099873546252) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927727) (lf 7453376422963449479230) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187979) (lf 102263909990452) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 101164197519368) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 8781559987581718446100) (lf 121509793849485) (lf 121509793849485)) (lf 15973728446)) (node (node (lf 10256632915856606773254) (lf 1035947767908483083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388643) (lf 1103490773510832196) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650685304852) (lf 7674584212968361459744) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 119854821228584) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691405495) (lf 8781370829800298774536) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772475619) (lf 7305766428382346068006) (lf 15772475619) (lf 15772475619)) (lf 3162443))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 56628540203047) (lf 918836586618650682) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027628456416746422278) (lf 936849886958714892) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 958547)) (node (node (lf 1140957193) (lf 981884783653765174) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1103478675795738646) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 7453232285785140805654) (lf 7449747535) (lf 7449747535)) (lf 3547567)) (node (node (lf 1319061) (lf 125352379449351) (lf 1319061) (lf 1319061)) (node (lf 101717107957927) (lf 6124949611188743929864) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 7453340377673756033056) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457325)) (node (node (lf 10805829787) (lf 94566053740588) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028256) (lf 7231916385199915925512) (lf 175926223028256) (lf 175926223028256)) (node (lf 9003074083391570215076) (lf 936849888971980842) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 1138821) (lf 1138821)) (node (lf 106113677910173) (lf 119852807815220) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595545760) (lf 7674755336560062316552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908966) (lf 7674737344151785357360) (lf 1908966) (lf 1908966))) (node (node (lf 42334217805837) (lf 3489988619) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 125352379449416) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206509478091) (lf 7305631310497920057364) (lf 129206509478091) (lf 129206509478091)) (lf 958517)) (node (node (lf 7674638256168252833928) (lf 1035933474257109003) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 1103496268921569316) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412365) (lf 8191291199919214952470) (lf 53331750412365) (lf 53331750412365)) (lf 3178773)) (node (node (lf 102814874558611) (lf 85769960718364) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834533905444192282) (lf 5903633718300100444168) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1826911) (lf 7674638258362913259556) (lf 1826911) (lf 1826911)) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 125352379449396) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 7305577262904345001996) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458493610) (lf 127556637884486) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980775231620) (lf 94567060275244) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1417261) (lf 1053962167626055770) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 936849887495585812) (lf 44535388872717) (lf 44535388872717)) (lf 2007229)) (node (node (lf 46732801122323) (lf 1035940071326973963) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995961004) (lf 1103492971191943216) (lf 105564995961004) (lf 105564995961004)) (node (lf 14027423888) (lf 999900282681540634) (lf 14027423888) (lf 14027423888)) (lf 3391773)) (node (node (lf 1279039888305586188) (lf 102262634922024) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559197) (lf 7674539163777948139528) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818464) (lf 828759099599880230) (lf 193520556818464) (lf 193520556818464)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 918834387595395126) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 7674584201973245181964) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040943823) (lf 8191264200311683235902) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 119852807651339) (lf 1695889) (lf 1695889)) (node (lf 103915728511141) (lf 1103496267042521096) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 7305604289999667413014) (lf 130306155323533) (lf 130306155323533)) (lf 3195139)) (node (node (lf 10805764245) (lf 119856096542810) (lf 10805764245) (lf 10805764245)) (node (lf 837769598262853778) (lf 1103496271203270726) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1728711) (lf 7674593220167616217120) (lf 1728711) (lf 1728711)) (lf 3309863)) (node (node (lf 8117414157133615890572) (lf 128650914381864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953575607) (lf 6494001586253917896712) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 7674728331454972461094) (lf 15772442787) (lf 15772442787)) (lf 3391821))) (node (node (node (lf 9740205138888510980100) (lf 112159246352395) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 1026922977675739194) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503843527) (lf 7453367388276404027404) (lf 15503843527) (lf 15503843527)) (lf 974899)) (node (node (lf 2214731785) (lf 100063611633675) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 134705744887830) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 7453277321781414592534) (lf 6375989319) (lf 6375989319)) (lf 3227913)) (node (node (lf 12416458889) (lf 1053968765970890854) (lf 12416458889) (lf 12416458889)) (node (lf 100617327796375) (lf 7305541231908302716936) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610379350171) (lf 7674737335355692335136) (lf 122610379350171) (lf 122610379350171)) (lf 3211569)) (node (node (lf 10671579287) (lf 94566053838892) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421881) (lf 855785093397463048) (lf 106115691421881) (lf 106115691421881)) (node (lf 13208400242012121219110) (lf 7453376411968333201450) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3211615) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 918834384642424884) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 999900281473581064) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407277777063) (lf 8781559999676346351658) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 79174032212100) (lf 85770967253020) (lf 79174032212100) (lf 79174032212100)) (node (lf 1035927981061849222) (lf 105561170018368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 7674755338759085572108) (lf 44535120437257) (lf 44535120437257)) (lf 2007267)) (node (node (lf 5436219409) (lf 981886982677020730) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1103472079396962336) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 999900282413105174) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 1269787) (lf 837755296490520604) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 6124985639985762959368) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245001371) (lf 1044949473497317408) (lf 122610245001371) (lf 122610245001371)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3359079) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 112156629106740) (lf 12953329809) (lf 12953329809)) (node (lf 5033730115) (lf 8781587002582412951560) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 8781560002974881234992) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 112159246352424) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 1026932873280389196) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314800843) (lf 7674584206371291693076) (lf 129207314800843) (lf 129207314800843)) (lf 206716307161204)) (node (node (lf 5570224147) (lf 119855827861576) (lf 5570224147) (lf 5570224147)) (node (lf 4362477615) (lf 134702523793446) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 6125057707475405668378) (lf 5436448841) (lf 5436448841)) (lf 3227927)) (node (node (lf 8043492070650799079562) (lf 1053928082765594652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911211163) (lf 828744803935240200) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312652513787934) (lf 127555698196516) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3211583))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 7527136373262611120182) (lf 1351717) (lf 1351717)) (node (lf 46734143692867) (lf 8781316788803793485836) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906726061) (lf 999913478834339920) (lf 15906726061) (lf 15906726061))) (node (node (lf 253963) (lf 1035922479140667403) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 1053967665184194660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920055308) (lf 7674728321559367811092) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 17248936159)) (node (node (lf 10537312403) (lf 6443139083) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 111063023394890) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 7453376403172240179226) (lf 6107586627) (lf 6107586627)) (lf 3178785)) (node (node (lf 103914386186381) (lf 125351037042728) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356211759) (lf 7010483398720960593928) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181475939) (lf 882806693175001126) (lf 7181475939) (lf 7181475939)) (lf 3342661))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 125355869642884) (lf 1053942375477149750) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878448541828) (lf 7453250294686092181516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449747505) (lf 7674755369545411149892) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433735) (lf 8053489671) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 792710508083281932) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 7674566193072293806102) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3318163)) (node (node (lf 12416458903) (lf 128649974775819) (lf 12416458903) (lf 12416458903)) (node (lf 1387172460461588500) (lf 134705745363024) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 7453277327278972731424) (lf 14967005383) (lf 14967005383)) (lf 3195179)) (node (node (lf 6375612447) (lf 819749695819005996) (lf 6375612447) (lf 6375612447)) (node (lf 12819325103) (lf 7453232278088559411208) (lf 12819325103) (lf 12819325103)) (node (lf 1603345245796859940) (lf 8191264187117543702566) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 53330676293661) (lf 1053942375476805684) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171377) (lf 7674701293364533772296) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 127555698294832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 1035913683047514123) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1026926276210622528) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 7305586274501646270484) (lf 58829979639883) (lf 58829979639883)) (lf 1859763)) (node (node (lf 14026940557) (lf 102262634921995) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 1103492970118201376) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 7305793441184017317910) (lf 16040714443) (lf 16040714443)) (lf 3326221)) (node (node (lf 50031738740763) (lf 774704905868115996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 7231790284410349322248) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 7674593222366639472676) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522869))) (node (node (node (lf 1597579) (lf 3359083) (lf 1597579) (lf 1597579)) (node (lf 2885984291) (lf 128649974677556) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 6051198665889813790732) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307900137643) (lf 936853188446388286) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479093893) (lf 126453166161960) (lf 112710479093893) (lf 112710479093893)) (node (lf 129205167038635) (lf 8053850196) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058124478226456714) (lf 7674593213570546450452) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3113076)) (node (node (lf 12013707411) (lf 8053653511) (lf 12013707411) (lf 12013707411)) (node (lf 4362477613) (lf 909820591069544490) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 7453232287984164061210) (lf 5436416017) (lf 5436416017)) (lf 3162395)) (node (node (lf 18143888236565) (lf 1035922479140667432) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844155546) (lf 7674521149379438624776) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070879) (lf 7453376408669798318116) (lf 14967070879) (lf 14967070879)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 55528357437477) (lf 100061195862070) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530505183301) (lf 828747003226963980) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 7305793463174249873470) (lf 1957999) (lf 1957999))) (node (node (lf 647199) (lf 100059182432267) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 1103472077786349576) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793849541) (lf 7674755343157132083220) (lf 121509793849541) (lf 121509793849541)) (lf 17181819102)) (node (node (lf 10256632915856606773254) (lf 8053751819) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691405347) (lf 909831586185822270) (lf 3691405347) (lf 3691405347)) (node (lf 14698569923) (lf 1044946174559731738) (lf 14698569923) (lf 14698569923)) (lf 3326241)) (node (node (lf 103914386137229) (lf 112158239719464) (lf 103914386137229) (lf 103914386137229)) (node (lf 11732417495893935505438) (lf 7674566185375712411656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15772459235) (lf 999900283486847014) (lf 15772459235) (lf 15772459235)) (lf 3260743))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (node (lf 56628540153895) (lf 1053942376416755766) (lf 56628540153895) (lf 56628540153895)) (node (lf 56629748359235) (lf 882806691430170636) (lf 56629748359235) (lf 56629748359235)) (node (lf 24696717360) (lf 1071984268622544976) (lf 24696717360) (lf 24696717360))) (node (node (lf 1695919) (lf 100060390408199) (lf 1695919) (lf 1695919)) (node (lf 8707709976289488486540) (lf 134705744805900) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 7674584207470803320854) (lf 5436465227) (lf 5436465227)) (lf 3449251)) (node (node (lf 1515671) (lf 1035953265466703883) (lf 1515671) (lf 1515671)) (node (lf 65424633159703) (lf 5534653800828964536328) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 936849888300892192) (lf 52232909840411) (lf 52232909840411)) (lf 3375405)) (node (node (lf 4228112407) (lf 864785694508711980) (lf 4228112407) (lf 4228112407)) (node (lf 1581121) (lf 7453250292487068925960) (lf 1581121) (lf 1581121)) (node (lf 128108474179749) (lf 7305703380186586021930) (lf 128108474179749) (lf 128108474179749)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 105561169854516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695665) (lf 7453376393276635529224) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638249700) (lf 7453367408067613327408) (lf 15638249700) (lf 15638249700))) (node (node (lf 1400971) (lf 85769960259595) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 8053751880) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 7305604288900155785236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 991349)) (node (node (lf 11879587985) (lf 981890281211904064) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 134702523777060) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092566125297862) (lf 7674737329858134196246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260687)) (node (node (lf 85232590957989897410068490) (lf 864776898415689756) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 8191020976244990836744) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853149) (lf 828759099465662500) (lf 14832853149) (lf 14832853149)) (lf 3522871))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 119854821228596) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 828743704692031500) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 127556503666756) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 9329115176) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8633859947400709554314) (lf 119854821277786) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 7674638249566820237332) (lf 44535388921925) (lf 44535388921925)) (lf 2105533)) (node (node (lf 14161240211) (lf 112159246417996) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1103486374122078256) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912791199888) (lf 891813891624452122) (lf 114912791199888) (lf 114912791199888)) (lf 3293467)) (node (node (lf 1279039888305635348) (lf 837769590141796392) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107373) (lf 828747002958528520) (lf 12685107373) (lf 12685107373)) (node (lf 1826975) (lf 828755801064947750) (lf 1826975) (lf 1826975)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 100063611781174) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 7453205258689818394636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076833839) (lf 7674737351848366751806) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 9060286516) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 134702523547656) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 1044949472692011028) (lf 121510062301381) (lf 121510062301381)) (lf 2105537)) (node (node (lf 1237139) (lf 1053962168901124186) (lf 1237139) (lf 1237139)) (node (lf 12282388627) (lf 1103492972534120516) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 828753601639006240) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211559)) (node (node (lf 8117414157133615939732) (lf 8053850152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691405487) (lf 828752500516749320) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007363) (lf 7453340380972290916390) (lf 15504007363) (lf 15504007363)) (lf 3195211))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 88858040197222780681601030) (lf 102262635135034) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217785703672605851654) (lf 127555697999884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 958515)) (node (node (lf 2214731789) (lf 100064618610742) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 134702523662358) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 7674593214670058078230) (lf 5302214727) (lf 5302214727)) (lf 3383707)) (node (node (lf 12416360585) (lf 125352379449355) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 6493884492663606050824) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 7305793446681575456800) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3506477)) (node (node (lf 10805829783) (lf 981879283209945132) (lf 10805829783) (lf 10805829783)) (node (lf 1441187619047604256) (lf 7305703361494888349704) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9003074085041038983332) (lf 127555698245674) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 6443040820) (lf 12953329823) (lf 12953329823)) (node (lf 9445602264933595480224) (lf 8191264170624869285896) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1908964) (lf 1044943977012838448) (lf 1908964) (lf 1908964))) (node (node (lf 80999653353768227677749252) (lf 100059182333963) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 128650914381896) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 7453205263087864905748) (lf 120410282221763) (lf 120410282221763)) (lf 2007269)) (node (node (lf 1204243) (lf 105561169854475) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 134705745002532) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1044949472826228758) (lf 53331750412361) (lf 53331750412361)) (lf 3195157)) (node (node (lf 120407060603027) (lf 981870488727535644) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559979) (lf 6051207670890045292552) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034767) (lf 1044931881579446308) (lf 53332690034767) (lf 53332690034767)) (lf 3473723))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 126451891093556) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 7453151215494289850380) (lf 14161633475) (lf 14161633475)) (node (lf 1062978719843958954) (lf 936859785516154954) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 139275) (lf 918828887084204043) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 125352379449440) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061920104516) (lf 7305766418486741418004) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1941725)) (node (node (lf 46732801187861) (lf 1053954470104891403) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318457409680) (lf 1103496269726875696) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728595) (lf 7453340374375221149722) (lf 1728595) (lf 1728595)) (lf 3440925)) (node (node (lf 88521223397525) (lf 1053947873035026472) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 6051252706886319079432) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457250336) (lf 7305703377987562766374) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457347))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 100062001266742) (lf 94569074278532) (lf 94569074278532)) (node (lf 125358017388738) (lf 828753600296828940) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040943791) (lf 1044946176975650878) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 9060483124) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 134705744773128) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 7453178242589612261398) (lf 121509793800333) (lf 121509793800333)) (lf 3227907)) (node (node (lf 10134659209) (lf 125353386082400) (lf 10134659209) (lf 10134659209)) (node (lf 29140480991253) (lf 134705745281094) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 7305676353091263610912) (lf 1728663) (lf 1728663)) (lf 3326247)) (node (node (lf 1302559) (lf 94564442865708) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 828753600028393480) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 7453376409769309945894) (lf 1876069) (lf 1876069)) (lf 3457357))) (node (node (node (lf 79791760605864921497911300) (lf 9060483083) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 1035930176930496570) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035941177349128326) (lf 7674728317161321299980) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 811091)) (node (node (lf 3288473609) (lf 100064887242806) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1103472078994309146) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 7674638250666331865110) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 1319049) (lf 126451891093515) (lf 1319049) (lf 1319049)) (node (lf 105015642742935) (lf 7453115184498247565320) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510733439131) (lf 1044943975939096608) (lf 121510733439131) (lf 121510733439131)) (lf 3244337)) (node (node (lf 12819095707) (lf 1026915281094344748) (lf 12819095707) (lf 12819095707)) (node (lf 106115691421873) (lf 882806691161735176) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777123) (lf 7674737340853250474026) (lf 131407277777123) (lf 131407277777123)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3244383) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 100061195714612) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 127555697967112) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 891813893100847152) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1138699) (lf 85770967351324) (lf 1138699) (lf 1138699)) (node (lf 1035927981531652230) (lf 981890279936835648) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 8191264172823892541452) (lf 1663051) (lf 1663051)) (lf 2007251)) (node (node (lf 9731940489) (lf 1026922976333217803) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 891800695001890848) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 127555698081814) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 32437673631771) (lf 85766739132444) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 6493920521460625080328) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 828753601907441700) (lf 120410684874907) (lf 120410684874907)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3408231) (lf 1597575) (lf 1597575)) (node (lf 864779649745649808) (lf 112158239719476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5033746499) (lf 5534689831825006821388) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 1044949474571059248) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112710479126669) (lf 112155286634507) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 1035940072535146572) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314768067) (lf 828753600833699860) (lf 129207314768067) (lf 129207314768067)) (lf 206716307161204)) (node (node (lf 5570256915) (lf 9060483144) (lf 5570256915) (lf 5570256915)) (node (lf 35737416605737) (lf 1103490771497566246) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510223437) (lf 7453223280784909303834) (lf 6510223437) (lf 6510223437)) (lf 3277079)) (node (node (lf 8043618172539944263818) (lf 837764092583575592) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 102816351084699) (lf 7231799291609604079624) (lf 102816351084699) (lf 102816351084699)) (node (lf 1576312102422429726) (lf 7305766427282834440228) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244351))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (node (lf 29140078338083) (lf 864791189650931766) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734412128323) (lf 7305586270103599759372) (lf 46734412128323) (lf 46734412128323)) (node (lf 15906676941) (lf 127557308973136) (lf 15906676941) (lf 15906676941))) (node (node (lf 385035) (lf 1053936877918584843) (lf 385035) (lf 385035)) (node (lf 11068262641749675245580) (lf 1053968764695822438) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 7453376399873705295892) (lf 114912724082885) (lf 114912724082885)) (lf 17248936127)) (node (node (lf 10537312389) (lf 125353386082388) (lf 10537312389) (lf 10537312389)) (node (lf 3691421747) (lf 134703731900490) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 7674737332057157451802) (lf 1794259) (lf 1794259)) (lf 3211553)) (node (node (lf 88521223348365) (lf 8053653544) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211743) (lf 7231844327605877866504) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 891813892429758502) (lf 7181492323) (lf 7181492323)) (lf 3162439))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 100063611977782) (lf 1368103) (lf 1368103)) (node (lf 125358017388676) (lf 828759097855049740) (lf 125358017388676) (lf 125358017388676)) (node (lf 24696963152) (lf 1044949475913236548) (lf 24696963152) (lf 24696963152))) (node (node (lf 1695879) (lf 8053489675) (lf 1695879) (lf 1695879)) (node (lf 6936768500368374268044) (lf 1103478675124649996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854107422429315212) (lf 1044923084546768918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326211)) (node (node (lf 1319063) (lf 9060679776) (lf 1319063) (lf 1319063)) (node (lf 1499191) (lf 134705745477726) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 7674638256163890004000) (lf 14966907031) (lf 14966907031)) (lf 3244331)) (node (node (lf 2080595991) (lf 819749696624312364) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 7674593206973476683784) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425541) (lf 1044946175365038118) (lf 128108474425541) (lf 128108474425541)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 53330676293649) (lf 100063611633716) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557171361) (lf 7453367386077380771848) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 7305766433879904206896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 1053928084040663068) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 1035933475465379904) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 7453160227091591118868) (lf 58829979607107) (lf 58829979607107)) (lf 1728691)) (node (node (lf 10805715081) (lf 102263910498362) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 134705744969760) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 7453367393773962166294) (lf 14966972615) (lf 14966972615)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 85769960456220) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 7305577260705321746440) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 1044926384021225508) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3391851) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 8053751860) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 6124985642184786214924) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962059) (lf 891820490707484740) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 128652189450280) (lf 112711552835717) (lf 112711552835717)) (node (lf 129205167055019) (lf 125352379449428) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 7453250299084138692628) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2105589)) (node (node (lf 14161191059) (lf 9060679752) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 1103492970789290026) (lf 3288702993) (lf 3288702993)) (node (lf 101553310987325458780586000) (lf 7453250302382673575962) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195163)) (node (node (lf 18143888236557) (lf 94566053412904) (lf 18143888236557) (lf 18143888236557)) (node (lf 846779546229620890) (lf 1044917586049024008) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070927) (lf 7674737337554715590692) (lf 14967070927) (lf 14967070927)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3473779) (lf 10000343173) (lf 10000343173)) (node (lf 55528894308389) (lf 981884780365283382) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 7305604284502109274124) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960551) (lf 7453367415764194721854) (lf 7449960551) (lf 7449960551))) (node (node (lf 647215) (lf 100064886702132) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 1103473177297993736) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 8191264177221939052564) (lf 130305886871749) (lf 130305886871749)) (lf 17181819070)) (node (node (lf 1252017190627065862) (lf 9329115220) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3691405331) (lf 1103492972131467326) (lf 3691405331) (lf 3691405331)) (node (lf 14698569875) (lf 7305649331493499338784) (lf 14698569875) (lf 14698569875)) (lf 3195173)) (node (node (lf 121506572181645) (lf 125351037141032) (lf 121506572181645) (lf 121506572181645)) (node (lf 11732417495893667069982) (lf 8191075019440519381000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 127555698212902) (lf 15369789635) (lf 15369789635)) (lf 3293511))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (node (lf 30239724199971) (lf 864793391090106426) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630151028807) (lf 891813890684928012) (lf 56630151028807) (lf 56630151028807)) (lf 974965)) (node (node (lf 7600842271574581133446) (lf 100064618414134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709974640019669132) (lf 1103492969312894996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 828753600967917590) (lf 5436465223) (lf 5436465223)) (lf 3482023)) (node (node (lf 10805747849) (lf 1053967664244621323) (lf 10805747849) (lf 10805747849)) (node (lf 11437512784544503578662) (lf 5682227753418909384712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 127555698163744) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3391789)) (node (node (lf 6375596055) (lf 94566053642284) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 7674611221371986198536) (lf 35738356162593) (lf 35738356162593)) (node (lf 9003074085041039229124) (lf 7453277332776530870314) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 112155286896692) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197630113) (lf 7674737322161552801800) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638249700) (lf 7674728336952530599984) (lf 15638249700) (lf 15638249700))) (node (node (lf 1663115) (lf 85771236081692) (lf 1663115) (lf 1663115)) (node (lf 25841543503907) (lf 119854821228616) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291233317385788735498) (lf 7453178241490100633620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 958565)) (node (node (lf 14027071633) (lf 105562176749632) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1103490771363348516) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 1044943975268007958) (lf 1712209) (lf 1712209)) (lf 3293455)) (node (node (lf 102815008792731) (lf 85769960620060) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814563866) (lf 8781316786604770230280) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832738461) (lf 7305703376888051138596) (lf 14832738461) (lf 14832738461)) (lf 3359035))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 128649974775860) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 7010429357724455305228) (lf 13624729795) (lf 13624729795)) (node (lf 1071986469458690250) (lf 909835988728627270) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046280383705464964) (lf 94561490010123) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633913991695816810634) (lf 1026940569861783642) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 891813891221798932) (lf 44535388921869) (lf 44535388921869)) (lf 2007277)) (node (node (lf 7748434236364146507923) (lf 1026932874287022156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1103489672657010736) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912791199888) (lf 909828290133966874) (lf 114912791199888) (lf 114912791199888)) (lf 3326235)) (node (node (lf 1279039888305635340) (lf 100063611633704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107357) (lf 7305604282303086018568) (lf 12685107357) (lf 12685107357)) (node (lf 53332689952801) (lf 7305676356389798494246) (lf 53332689952801) (lf 53332689952801)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 918834385179476022) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115941660810297348) (lf 7674566187574735667212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13503516619794991923246) (lf 1044943977952362558) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302673) (lf 4832264203) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 909801899371872264) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 6051225692985136201750) (lf 114912724033677) (lf 114912724033677)) (lf 3162371)) (node (node (lf 1499287) (lf 119854821228551) (lf 1499287) (lf 1499287)) (node (lf 12550824099) (lf 1103496271069052996) (lf 12550824099) (lf 12550824099)) (node (lf 1531287650685190164) (lf 7305658338692754096160) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227943)) (node (node (lf 8117414157133615939724) (lf 125352379449384) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691405471) (lf 7453223270889304653832) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007331) (lf 7305793449980110340134) (lf 15504007331) (lf 15504007331)) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 9060024331) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 981886981401952314) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106405347334) (lf 7453340366678639755276) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 974947)) (node (node (lf 3288473613) (lf 1035927976698888203) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1103489670912180246) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 7453250300183650320406) (lf 6375989323) (lf 6375989323)) (lf 3178761)) (node (node (lf 1220745) (lf 125353654681700) (lf 1220745) (lf 1220745)) (node (lf 105015777091735) (lf 828739306377019400) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 7674728328156437577760) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3522861)) (node (node (lf 12819112095) (lf 981879284820557868) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 7453277314084833198088) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 7453340383171314171946) (lf 1892455) (lf 1892455)) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 8053653556) (lf 10805813393) (lf 10805813393)) (node (lf 9445602263833815416992) (lf 8781559980984648679432) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 7674755358550294872112) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 100064886702120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 112158239785036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 7674566191972782178324) (lf 129206375243971) (lf 129206375243971)) (lf 8121147495)) (node (node (lf 1543675923) (lf 105562445381696) (lf 1543675923) (lf 1543675923)) (node (lf 26941189365801) (lf 1103512761596231716) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465225) (lf 828750302701420570) (lf 5436465225) (lf 5436465225)) (lf 3227925)) (node (node (lf 120409073885339) (lf 85769960816668) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 6124994647185017716744) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034719) (lf 891813892295540772) (lf 53332690034719) (lf 53332690034719)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 128650914381876) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 7674512144379207122956) (lf 15235375299) (lf 15235375299)) (node (lf 1071985919098699946) (lf 999910180299456586) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 253969) (lf 94567060471852) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 126451891093600) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 7453340371076686266388) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1941693)) (node (node (lf 46732801122309) (lf 112158239719435) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 134705745100848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107603027) (lf 7305793443383040573466) (lf 6107603027) (lf 6107603027)) (lf 3473693)) (node (node (lf 88521223397517) (lf 105561169854504) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 6125039683181291503624) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 7453277330577507614758) (lf 193520556703776) (lf 193520556703776)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642914) (lf 100063611879478) (lf 125355869642914) (lf 125355869642914)) (node (lf 112163408068740) (lf 7305658327697637818380) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040911055) (lf 8781560010671462629438) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433739) (lf 125351036878859) (lf 1433739) (lf 1433739)) (node (lf 130304007577765) (lf 666609718516678668) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 7674539171474529533974) (lf 130305886822541) (lf 130305886822541)) (lf 3252619)) (node (node (lf 12416376981) (lf 125351037239307) (lf 12416376981) (lf 12416376981)) (node (lf 1387172460461703204) (lf 936859781019861066) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827015) (lf 7453250305681208459296) (lf 1827015) (lf 1827015)) (lf 3424553)) (node (node (lf 2214846491) (lf 94566053478444) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 7010510420318724866056) (lf 12953575583) (lf 12953575583)) (node (lf 1603345245797105732) (lf 7674737338654227218470) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3490125))) (node (node (node (lf 9740205152082650513412) (lf 819740903416971292) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 127005875298467) (lf 1053944575440011322) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 7453376395475658784780) (lf 44535120453701) (lf 44535120453701)) (lf 811059)) (node (node (lf 5435957257) (lf 102263641669690) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1103490770692259866) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 891813891356016662) (lf 7449862223) (lf 7449862223)) (lf 3293449)) (node (node (lf 1515681) (lf 126453166309478) (lf 1515681) (lf 1515681)) (node (lf 855785096552530086) (lf 7674476113383164837896) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 121510733373595) (lf 7674755349754201849888) (lf 121510733373595) (lf 121510733373595)) (lf 3260721)) (node (node (lf 14966579355) (lf 1035922480349102124) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421857) (lf 891813890416492552) (lf 106115691421857) (lf 106115691421857)) (node (lf 128108608643271) (lf 7674755355251759988778) (lf 128108608643271) (lf 128108608643271)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p36570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3da27fac2a30022063a7a6c0d10e26214c3e58f4c9fe700e40504ff181b60d027f7cf6f0ecd3fae2768065084e3faa7f6c0651fd7120c23a4fe79fce03427f4c065090611da7f3c7131ede01f27f2c2dd1e751c6638c80d09fc71d9c4298fe18e4a053a7efc2bb0679053e032814e9fbb035c074833c9fb7188424b4fd9878208427ebc36705013f567b787e69fa71c3c068426584ca09da7e8c065051a00f403c4fcf871e0f2a3becf6f0ef93f36032807b1e5b3cb437b4f4981f60a3c17b875a9e7f077406b80e9079e3c561f683408eb7019479f880b0eb609d400880051e293cfe03286ff0e523d2213ccf3f04f13f2e03281508f5320dc3d44f1f81a23c7c10a4fc981ae03a41a04fc787da3f1615d83389e633cc419c4fc388263f0616e83429f7f048c0f3808d071e0dac0c78fa71f7b3d0c3984f25802e034479286da9f77202c3b547c390a61f0a7dcc23305d91f463d687d09f6f10041a04f3d9e7a03427dac05705ae3ece119825c9f631c440684faf835608427b8cf7104213eb620083869f570194079809d00f63ea67b787069f4f048c0a6429d871e0a72781c0711e053e96046829c8f3321ac3cc4fa380ca03ec0f08211029a3e867a187489f3f20dc3b44f9d822a0d027cdc7eb0f5a1c327ccc09d1f2f1dac405870a9f2b03c41a04f9382160b7419c4f9186160d027c7c09102160b747b04f8d90b21eca7c5c2dd06793e2618582808d4f1a9c434c6ad10ae21ac43446f18de21fca781c30b1e053e1e14f8f179e2e1d9a3fcc86b0ff13e167a187669f070cc41f8485990b6216238bc71701a11fb643587ec9f031a6c1a483609d971d8c76583329ebb08bc7ae8f0a8f2f0fc437ac6f50f2d3dfe1a4835e9efb04247834f7b8a0e03ba374c1070dd13bae34d83491dd53de614f8f7781a23c943b24f7590c61d8a7b9c8530ead3dc63a48f6f90a61bea7b6c1ad04213d96034828f1ec93dae033814e9ed3019c36f4eeb86be3bac1ca4f6790ea1e5a77ac69b06be3bd43534f65807601e2382c8650e093a2634186ad1d12212a787c6831e1e20627b1c10d1ec3015c0594f5f811a01a41178f4f1ebb0a7c3aa8f5b90ca1d9279fcf3f0ead3d660348f4e9eaf077c0d780d1013e3cf638788630e051ba6048804d0165013e026804f03b11b963e880d10dd21c6236cc7530eb61b6437286f70f9e3cf27aac71301a13cf679e807c9ea7034423a87131ea3214c3e54f4f845e09da7a6c5f91e97109c23c4f4980f2000c0a64f4780a23aaa3bdc8650ef53d1604b850101dd3d067a080d09e87214c3924f418e4a3cfe42987128dbf034438981538dbe1c940a947818dca1e0279ec00708e93cee02b825c9e0f02440e38f069e73218c3904f1b80ce3c6a79bc067007a03ec79ac0791e13034478486f69e6720dc3994f3187da0842788cf110ea53cbe0f3814c9e5b1b64390814e9e57218c3a94f2990ca1cba3e3c8630f8d3c9e06887130dbe1f2c2394f2590ca1c42791c74504253c861f684eb0422034478fcf090e89069e04981a69e3b035c19c4f1b82463c6606887131e2f1b7c392814e8e4f1c9c41b87589e2b053403c8f138e423c4643186f68e3b219438e4f0f90ea212a786c6e50eb520be435882e84cb1d6c06886e50e2d097e12f801f04c906a604981a89e1708bc13a41a9826206a23bcc33301a21de4784c8630e1d3c1e02a80b29e0b01c418b8f0384620a02421c6690ddf1bbc4214f01804200cc12e4eff80a63a72433c8670d591e5604981a88de71bcc3ca4eeb9dd61e5a77ec23b047a1a42378c6f110bd3bee05384e89df31a7c3524ef7831206d277ac8570f0b21ac3c246ed90b21bb43d983f09de70c741f84eed8d5a16f477688688f5f3adc01a46f58dea1eba778c3f306e21ebc3c7c8750f1d3bbe3f68eed90d620423c3c78707e61bb43d94eeb90ea1e0a774c3611d731ab475c87869dcf0fcc772c7b10dd71bac43486ac909b213434147ef90b61fba771c1330d211fde43a87f69dc31bb43c983709dbf15c434187fb10b6213276ec3ab075a0d5c15a473d8e7a3b6e42d87869db3090418a82b49d271a147494ed786260aca76ac3110569204e352853b8b72216442d88128a6314c406d853a9da70074018845e9da308d411983ae9d9f0eac1d7809504660c4c15a4ea5886e3a92766c0970a1210dc2584ecb90c61de2764c3b5075d1e8e43187a29d8f1b541dc86c29d8b1f34761c8370e4d3b0623e85ff0d213afe07080e700693af634b85e51d771ab440e8eb990b621b275bc235046e1a4275ac51301dd200e43188029d67035407182269d6327b41da8a6e9d5f141429c4ead868203a4113408580da04440424eab80da0212754c11508260d02753c52f0f8e218c3f14ea5812e14242544e9b812e10c474d4ea38a063a86039842f08f93a7e28185389d3b01b408980849d37131c28084a89d331ab41f8886910d61ec274bc64b0d0e3a562cb83bd0d853a4e1dd8e918b2e1b0a747c48b1d1b15bc745c6ad0fee3a2643a8866856f0c5415b4e8784720aca742c48b0c4d206e435881a9d070b14740c6ad0ee621144374e7f891615d273ec13503491aae34a86aa8d531a5435086a89cf71a54354867b06bd39e6196866c9cef0d2c1e083929ceb08e418882889ce70cb41624e7184da0a4a352c6950d4939be29285291545) (ReplayFast.packedGroup 6 0x3d923d2c1651be11dce3c48765908a1dca3b1c1d302a63e647b187571772348c3b18c9702be34da3abc22f011a0be403781e9071e1d5c151876510ca1e94830815f209635aa830c38f03d20be48314f6385f22f946968d5901fa07a41c783ef20c232ac0af8dc88ec70fbc0f180fd045e01a404682f901223d9437b86fb10c6214c38787630e92034414f821504220aec15e85210356349c7b18d488eaf0be4046822f071e0a8c3b288650e221d9c42987570df61b740f4806902423f8c0d68bcb01fa0a3c01d80d11e9e005c03e84eb0bee1084236847d1af1418e8258c9ca0c306b482fc72f04213e6604682f903a6054c7cc822f02ca056c82e88530ece0a8c1c78d36a0bb1bec600905b9972413e07e8f649f33054c0b28dc883a7054c0e981691c11074e0a98f99209e416a0e8c1d30d82074282dc1691be1413e0b1904ea0b341640d781ad1879416662a81b119393fd617c8ff4a09f413c82bc1691a6d415632184e0a09f08bc17c904f1fc60484829c16902ba32e2827c16902ba41166b581ad19713fd608083ef06653f8e04681e9071e41140c74f9982d23722397c08d0e961d1c41b88650ed21cbc7fa477b8ef61d927c3cf990541054e0a98fe31baa384469e8df71a120bdc045822f208635cc0808f8718ee0afc0d7829f0ed6202c385809d0082413665f904782ea38aa7c3cd3d0246079c0458f87020e0af47a38da89f0f08bc17b80691f0d410e0bd8e2a9fc73f8c6998dbf1bde33ec04581e9071e048c0348303045e0dac8264fe3a046411c8218d2f19ee319407b8fe31abe0fbc0d7904983d23c1c7d08210a0870be4046822f2086337462481e9071e03dc15f82a30ed6202c38587351a0205ec67181af013a000c0c75043845e023417c81ed06d6413c8248c511a460afc1f7829f20861d92828c7670e4b214c3928f06a09f3d74824c36b03da08bc046806905f20e3c827504785f236e46968cf318c202340f4838f02460afc150876b10161cd40c781af036235640b78caaa04701340838eaa9fc705ec6f84fa782ea325a7aec17b1a6d3c1e0f4806906d63e9a399c1230e27019c78b415382a61ccc6ea8e111a7a37dc6058d090246079c07e822f01160a3c17b80691ec232fc7ae8f070e2635ca783c1091e0e0aec7c34f5d9ec232fc02a81e701fa08bc045828f05ee01a40d581c71ae61c847e8807901023d746d4803f021a029c7278e590906394c72e842f1fc317b423047218246079c37b88630e42053a7aec0fd01023d7414f876510ca1c443a380d1042613ac28e85391cb13d7607e8079007e393c0408091057602dc26b8e591e76120c7ae8e5a9ec3048c796c1e701fa01a47968f648e271c4c7af829f0bee1d9c3b2885310ca1bec38880790102034401f846f208d1c4e07e82f700d2024415d82bd1b52015c059810d1cb23cec72d8fe110a61c4c06884ef1ebb157c7294f3ba04616dc38788630e8a0cb410a473382a63d746df8db917ca34b4679808d071e07a40918733031e3cec6ac81ad19563f8c02a808d05f20a8c1508229045a0aec12e8d8a9e7706ac03282f902123c5c046809105460a8411682bb1ec2362a399c38f011a0be439988370ed20a8c1508229045a0aec79d8d8a9ebb0c0c7ae903906d6337467d8bab19ee022c0f4838f045e0a8c3b3876510a6219437d87a52092338c825c3ef0799412607e81711eca323a81fc08b0356071c0c78121191d3d76181904b177234cc66e80fd051e07b43ad4153a092054c81c8f5d1b7e36e45f28d2d18c20be4046838f01fa00e415f82a10ed6202c385809d035e06c46ac817119553d761b5903f19b9054e8248f5d2092022c0f4904b1b7e36e45f28cf318c20be41c7806502460afc0a982a0a09707a404580690606412c6f78cfb071e08bc827c123209b0a8c0a9c1530ecd412e181806903d2022c825838f045e0a8c3b388530e4a1d5c785828f1f4e2eaa825c30303d233dc5f6828f01fa1d6a824cdd51c2234f46fb8c0b1a1231dc03482f7011608bc14780fd03ce048c01c82bf053e3d7c3b387650ed617dc429886510161b7437d87110e16005c03e80d10142110c23590478a3e393c7298ea31cb13d766968bb91a663144697806906060a3c04482bf1eb941167cf82a2a08721943d283cea0830ed41d64f9f9f3e1cca81fc08b00d20c0c1b58cfb175633dc624828f01fa0e3c117803905461d9c42986fb00f140f608b85348f57202c3d54fcf860601a40f48fcf1e161d5c42987a6a07738241478c00a073372481bc36b1a0140d6431872ca067022407b82c300860272818c11f029940be177902d82160d02815c09303fe4072814c1f501dd409e11882628e2b034438a8837101216827bbcf7705450ade04a82b6a04b143c3095023820a13c406850218e2a03427dfc0691f7d407e08c850301dd407608c901b8a0a03ba80ccf3d0141405e18783409faf019406880650e26214c3928fd7029940561f78210a02702347b447cb81a21c4c42987cb1fd140463e386f68dcb019404786e51fd5403e79487c8a01b12cc29a4fdb884e3f6a13cc27901a1402e17e8f0aa013046480250078f921f5643287d4a00b025418480ee895b025c25644b1812e12c2801c071061603ba800c4850a5d3fe60f4808b1ff13ffe06d8ffd81da0cf27fdc36b0eb53fe60918ff786d6)) (q (ReplayFast.packedGroup 6 0x1c0c3848f43206a1d2c0a6818f04220d9c150c38d07da0faa004c2f50202318415f81af20da077c0468cab05420484020809d0e0e1c0c384871f206a3dd43a581430282064414f82130a7e3b2c00487830fa641ce3fb859d0add419e0839066930f40046ac898720e62f92844cf6f00f141ce8398dc8a10f148410a508583be06b401d8f62a0e741cc841c179195542062f6825ea0ff3ce40a7507d8906379c6ee907b8bda41e62178462a0ef08b401e9075853e3fbc03c507380ca04040ef8b2905ea02340d68121007601e437b86f90dfa40d43e9871d0e9606440a182130a7e41a62ce8e8c930f40046ac810103be0bd4046906918c20afc0d78dc902d205d46798cab03a2019c020809d20ce1c0c38481130fa61d2c6f1898720e31474109506f8c8a0bb2836c043045a41ae04e8f97053d41a66ac81071b92419e0ef816919e6048c8338f471b15419e17a82bd045a4196389829e8ea7023415e822d0ea5418e383905d9e863daa818c36706ee3b6467944359dce1d4a219c43508661a4280fc05705ca137c05b501983d61f4a805c0791e263b62800c17f1b913fe603c8ff38dee3fb679c8f6a8f1f0dbc3c787829fc71d443b34fdb83623dfa7ebc851102a16e27e9c7df10a13eae29f844b0aa13e263ac8ec302993e1e0b890609eff048443a4f719e163d963ac8ec31db13d7e0b88dc89eaf01c47eb4f3b820a3cea78bc1ef1e2d3d2e0f58f1a8ea70bd43a94f4981124062132c06904c909e603482789e6f03d47ab4ec180e63b02372c4f50dc91b6603586d89d5b078479b487585fe3f8a14ec08d053921ce07f900090e3023c7ed486f86063fe2436c4f71e9521ae0448faa90cb0454756486383c240c242dc073203d053e0f0814e90a707847a4484d89de3fb2422c0891fe520ee17e8f5e9073016c12e407d80ca01f203cc06500f101fe032807e80f7019403d408180ca02022f1c6970bc5063e045818e84eb01a413a40a18112028214fc08d053d06460458190832b022c0ca447580d611d204ec0890139124e047849288e701ac239447980d611e223bc06b08ed064e045819284f701a413d427780d209da0a8c06702a10536033814c8923023c2484495811e125204fc089013d028e04480a2906f149c25e43638d360d8a1b0c69b06c10d9634d83648aaf1a642ab45558d3215522a9c6990aa50d7e34d835e854702341514497811e125a2a8c6990aa1179634b85e48bbf1a5c2ef45e18d2e1782414c85b1099207642d88288f27216c3c9475f90b61d7a40bc85b10391f6e43587da8edf21ac3b7473b90d61cea36ec8530db91d4642987508e3f214c38f47d390c63f4a36bc8630dad1eee43187d28f731eec3dc47a18f761e823c6c7bb0f191dde3dd87768ec31eec3b047438f761d0a40ac81710291ffe40b87fe8fe7205c3f947df902e1f7a3a0c8170e8110b6422842c90672114419482b908a20aa3eec8450fb9207e422881e8dcf21d4373482d90ea20b2412c87510491eb63d6883a901b1eb440647eb8f5a1faa3e2c7ad0f89202e4058838901320dc404474b906e1d2a36dc8650db51f0643287c08e9f21943a746ad90e61ab2428c8710d59213e43786ac909721b4356468390a21a0a3dec84f0d051b9e4258682885b1ef421640178dce005a371c6e3002d1b8637080168dbb1b7400b46db8db6005a36bc6d7002d3d8e07d80651ee13d3e1c781e905fe0f2a797c06503be03f4147803b035a3dc2785c06920153b6609180671e5d3b5e0ef8f629dab01c47c44ecb8d363dfa743c0951db139f604a8ed49ceb025476b4e1180be3aaa3bdc1171d5d12a604b84a88177024405d40b7812202da2f8c69d0be10a0603882808957025c25544af812e12ba144c07105110a160388284850701c4141428780e20a1a15cc09505710ace04a82b2856b025415a476b812a3a1a23ec07308f902d604880b48167024405940b9812202e22f7c69d0bdd17d634e85f48be71a742f94757812639f20d2c0930349068e04981a2810b014404241d382263d1a0a9c0711ce903460a981d31baa38440688d731a7a37dc5a6876318161cb465f815f1c551d4e765829e8e5b0a3c08081df045e022c17b8069024206b401d8f650dee218c36b872d0ea6005c3ab8f628ec705a471540d182b632fc69e8163181638446fb80d103d6158472d40d180760a3c07e8121045e022c17b80690ac6158472980d11cb51d5e0c88f4f1e1617242a283910d463a22388c6470d85074e0a981d30ec61dac17c87110eae34b45dc8c511a5e348c1478089057e08bc14f877b1fe91d5e0f48f8700d21d5c5f68c651abe03f4147803907de06bc7b8cf7100f13e1e04582f91b722f946ac8c61071e03f40d78039057e3e1a388d05d0f491c3e15d825c81a313ec06882650e1e1c4443188650dee1b6c03e846d002d41760ad82f9011a417464b8d2d1772314411782bf053e1bee3b388530df6413a82ec08d02b60be40f4838f054208bc151876710a6059482e5061972206c45be42a1811a318465582bf024206c41508f9f031d1d8e0a987630ed734cc6df8def011607a41c78303045e0a8c3b5880b0e6a38240b28d651ec6057c6594f63811604840d6818e8ec7074c0a987631a5e36e45f681e90f4a357c1f78f63195e057c6f8504b8bb200d27ccc4d70a693d8e07e81ad1ee2) (q (ReplayFast.packedGroup 6 0x333e66790bd20ff41fc37b50bd81e20204241855f198d17a62f48690a11f10bc22f4f6d80661182668c7d30e321bdc3e8908e865f0cbc69146e398b208bc03482f5011a060404880d119a20a3c5dc8c1b086a077c08286e30fa61c5c3a28fbb02f20a7c5c883271ed9334662c818101a20efc6688bb9216e05e464b4cd1a17231641ae8cd100aa015c37d4cd182f23342818c1df020208bc03482f5053e42ac3b390311a3133460ef8101040e08bc03486fb16be42ac15d80b3016e165c0ea86bf09c242046688b5ea17705b46474cd180d208bc08081df215633441968f2e96bf2d7c3968ccca1730cbc0bf8d22a16f08bc17a803b209e2c6437b86f91a4e3cac7ba871d00ae09d47ac829f05461a8c15d8eeb069602cc1ca81ab0f3605043c9811f06e142ae17a808d053e1d9c7ad8f6f1f62147c040508f80fa001c23946fb96321bec0d68ca296c32d843968cd09f433e847b54c59801234b2607c7d31e45148629082128ea306ac0a4435d81a2002421a817906b91b8e27584f109de13cc60e8c15183e081403986e286bb077c11782f506ba041c0868b91183606b409090ab18b10d76048810103be08bc03482f5011a060456b8b91035a0484854835d07222f5c02b8751183640ec14f82bb016e135c6078049211e1c5c7aa82651e1a1c7c36e82750b921a8c84b508f85ea08bc5c8812103be06b48548c0f00920234034810115ae0d741c884eb211e307427f84fb183e305418d807301de08045d58f7106da42dc10987490e3e3dcc36e8f590b92425a85bc59d1f7b3dac7de8190a11f1b2c60f84fd0abe305281dc1df0ece1da47ad8f431e661d2c7d881910426167460e86cb183e13f47b58c150ace2eaa3a8c10105ea0234787829f1e76307436587509e1f3d6c82a8fb098b3035c06c810103be01a417a808d18b20fac1f682110e8a1f4c33284f11e1d31661b383771ee22eaa21ac009045e0bd4197828f086a316462a8bcb1ad60afc07b829f1f761c2c0ba82ea98b30a3c145822f18b205bc0b8903a98b30bd462c8c7119720afc07b81b1008241aa62cc2f521720a7c7dd870b211e041407b90b716fa074c62c508f82f6423a85cc2bf02f62df285bc17b183510d6147843520462f2a21ac435021240ec83ac04d1d5510d60b8828f045e05ec0b2843517553d86012825c886b2e4409082f5086a2c2e194829e886b079c389432f801208bc04680d1077e0cbc07e8f6120ea2c2c62a82bf086942d60b88c70991313c42798c89190d42ce03c803918e142c61178f2b1eea09d41518367215b0e341f550759ec20cbc07e8009045e0bd4856817118e20afc01c9074a15f408440485a499131b2c64450ad9ec20cbc004817f045e0bd46388cb9057e413c7f7829ea14b1b0c323825e9ec33d8485281791ad542ae1c690a9831e3e7c15150a7871a063a852cf61065e2c646a88057161603f4004822f00d20bd404680d1193a0484827803b0dee1be47958f750dae1c7413a8f59053e0a8c2e486a305760e4484b81ab030e02cc3e9810d214735fc27984f11b061b2c6c04f61865e3d84004509d9ede01f282dc5111d413d860b9817f1ec23c3437f905a9ec305fc7b080571632042411782f504ea3d64351822f00d20bd40468b4519720484827803b0dee1be436b8f750e3a172414f82a305760e4405981ab212f050484b81429ec32c646d08b1902e205946518f6119d52c6607e82f5057a41da37dc22f00d20bd404686fb057a328c58c8121209e00ec37b86f91e563dd436b871d04ea3d6415185c90282050c3518391212f3b2c2a086e70f051bee07e822f05ea41dc14f86fb194542561f5831b0d9911262118474865f112408280bf00120cbc5e58d7f212a074c6a85095845e0bd415e829f0ece35ac7a1817502d2327484b8ce2865f42540b7832f213a0022850c4db016d427e3638e42a13b08bc17a829f0ece3d0c05f816302f632e4680909782423daa3a9c64505d11126004822f05ea11243a98c5517960afc14f8fbb0e16425c175cc5520b20bac64e4753845e0bd43a98b7d057e0a7c3b38fbb1e861c2c847815b1756426e0f3909982463daa847cb7d20c20bac5c8475382de05ec0b18c71057e08bc17a829f0ece3d0c84742eb80820272173c2eb0d7e0b9a224c4490ea62f2c84bc1751ad51d4e0b781711801112606884490ea62f2a4dec32d137a097411b863c8ea70efc58587531aa2041c7a347539dce1d4a1aec22f05ea0af441d835d053d1126224909582fe3002849c7e30a5d415627884f31e1f30743658c1e9c233b0c7b549878c861b0a3a8c665183d0d7611782f50ece3dcc13a86a30ea21c7c7dd8069011a0d72224c44902f60aec3748221057a013408480b70396368419681d31c2241544de46e3863603ba224c009045e0bd414f87671e8605ec65c812102c6261c680435d808e1b8c12a8257028617241ae84490bbe1504787508f99723404846c121130f079c7b5400981a240046ac8009130d40c6091908c801300245f2829102020bd48185083880a0e2a818cdc92106423c6e4808d024205b4679907f1b9200ec09081df0e361d140a181410422084c1f6838b06ce40c43918f691e523b5c0c88ecb0a7e16743c190918fee15ba847cdc9035a420a846cf43029d419e09786908013372483381750011422e09181df0e0e) (ReplayFast.packedGroup 6 0x38da328c28f1632368402a8101045e023417b8069136238f44de8651016e135c718803f00f21bdc3e984eb0a7119465a3822f011a0bdc03482bb05c60a7c41d8f5b1f62194484f49b1820202348558f3b0ac238fa389c72d00aa0a3c58c81df0202368438980d901ae043471e8e410e4201e4040803f090638c483d8e368e43040404682f700d23d2a389c28f02961cb402a81df02022c2c4d882bb016e135c39087131c612c2e147814b03be040404682f700d238f481887211e76020471f84830abe38da396cb450e5a32e2290c15d1a01073606881cd0a4236fc6998def18d605fc6b28cb317ee2c2c17e822f035e00e407a8ccf03be0efc09090a90722343c79c814f16bd33ee07a86fd0e963a641084cb382ea31ac6df82fd1a6635940d780f5199e32cc0208dbf05fa077c117812121520e441df8d0f1e7205a47b58cfa999f0b048364b55807203cc8354aeb8362048401c80f3045e022c17e806900f21bdc37c8f2b1eea1b5c38e8f0b1eb20a7c15186a30b920b041c890968a430734068800905ee2d5408085211a5e314411782bf053e1d9c7b78ccf05ee34bc628822f1f4e04040d980411c2914862908aeb18ca00e40d78b2d051e077c08083bf1ec601e437b86f9206a1c7435687a11e5a32bc0af8cf70246214c73b818e9e5b048476b81411c3f0d241c94aeb85ee08bc57580391c3d2bae575872d02f230f2787d07f00f1389625d809e8a4314840c08bec9c47057c61e4e2186ce0faa290c22f05ee01a47108f0f1c4a388c2904e2596fa2eac020815f172114860ba852100823892787ce21045e0bdc70f8b7d1c4b05a46244e21845e0bdc03481811c41388e08980371d553886091808b02022df415f81af20760a7a290c20720b2077c0458101187a333415f829f0ed23d6c3a585211f61387e08081af1c2b0afc8354b5580120bdc0e68b551a5e3144691822f057e03dc14f87671ede05ec667cbb9051e2f5e01c807896ab00240e6843518ca357c0bd8bed051e03dc5aa816519ed2d5601c8cce801334b40048db8839b03441df8091030207346df8d331bde2fdc034822f05fa022c0bf8d6503be03ec5aa8e1f021a2f5c1468d991c4638547878cfb00de08040af8cb3024206b485483911a1e1f4c27580ef0636389427f84fd1c42159c70c4e1580ae00fc70a84d70bda118401982629e1f077c09180fb077e05e465981ad21520e44702cfed1a1f1c6c3a28141042231661af87850f620fc25ebc10d01f6077c04582fd045e01a404883bf17ae01e437b86f9206a3cac7ba87d30e3a3c2c7ac82a309d60d2c3518c5919f60dc4037820102be1e440778cb30ff20c6c09081ad0286389436b81910a8213fc2b74c5982463fe25ebc10d05fa08bc0348037007e385426b80b705760a7c41d87671eb617dc7b78fb11d4602042378e1896ab03ec0ef8b5516bf05b467d4b5585fa08bc0918b55051a3664711805716be3f3401f8e150bda097c5b0c2bb20c92d7e24284831c2a41ec70c4b5582463fe401d8b0b82f232ca56ccf6b0e4e09ea2f5cf6b1d861b821aec5030a650cbe084853885cb17b430e41cd830203441728db9165e34bc5f6806905ee0a3c07e832f195e01540af8cf703ce048c0b88d5f10a60d9c1ae8dff021a26f44dc8d931c06420c171825f016617ac0e686c293733fcc7e8435d82be33dc69781e700aa022c1ae84f309e238143658e0086bb1f4c75686f71b2601e4040803f090637e4701907b1bf50cbe07e8d2f01160bdc03483bf024200ec1978d5f03be06b482786f70df21bf481a87d30e3a1d2c76b81910282050c1098349072614fc2ce879f0ffe15ba197cd2f024205947968cf685cb0604068808d05ea3164034822f065e04341ae828b051e2f5c5dc8057086a04044dc89bd06520a7c5dc815f1756048c02b8ad90ece3d0c76c836721060b8c05981ab20750b8e17282e30d8526f608681cf09b202d24dcc2f517722e440d681210202023481d8b0a8df73e84108435d865e043462c822f05ea060406883bf217204041ae8b01177242dc64b805502be337442981e106d226c415d80b709ae350401f80790dee3dd485d82a286bb0cbc85c8c5901a20d7437d815f00aa077c08689b1057602cc05b81ab039a073c26b84db1372343c01f832d1ec526e6080885306ce3cbc5aa90830d8526c6080810d045e01a417a808d053e1d9c7ad8f6f1e863ec403c84eb000600fc29a84d7029e343a389c03f00f11bee103810d0df6015c5b08713057602cc05b84d909b607541dd89bc8e2720ec371c5f70c350cbe62c822f00d2060406886e301e20424197828b051e2f5c5dc8c1b1796077c4dc8b9102be2eac091815f1756015c17a8713053e0aec41c89b1005e1d424dcc1df035a26c617a808d1e1e0a7c19382110e8a41543e9432f8dc604240788c59045e01a40c080d1077e0cbc5af8b011772352485f8c9700aa057c66e81e1163242ac6938d4d057620e412f802f046a08dc2f581490c7a073476789b11dd626e285fc22f05ea0efc82786f71e563dd413a82a3217b0d2c85dc395210f3d9c4334b5f8dc604241978c5901a20d740bc8b5e9e971bdc37e87d321621d2c1f690869e5f00fc667c72100f12d7e7978b5f199e052c85d4ccf81e20bd40468c8f0246333c2788f4a9e5f035c06c82f51e5e413c1f690b10ded)))) (q (q (ReplayFast.packedGroup 6 0x3402397c1f7080e0c3417e822f03ce048c854838d07d60d9c3978ed89ab307dc186817b1a020bf4117806903ce10b4638472f8e460ce47ad859d85760a7a216c06d011a024437480ef057613ac7bc412785320bf4117808d00d2002409381110216045408c8bb918162f2c5be8cb318360e3c0d7872f21520a8c70a821300063d6c3818fb10a36027a093c299024e34f45dc8ad70b3a31447ae8d2303c62c0417e822f011a01a41b58193192e01040d98863023e1c8c3948ec30dc21c1438e8f0d2042027c0a1827b088e15042e48471085a213a2cecad71eba348c2ce8f471a4d16761b5876303561674585c2fd045e01a44318047023e1c8c394871d1eb63c340a0829f04963c2a3b1c2fd045e1ba415d829f0ece3d0c3b18ad7a0ae33723b1c06906d6218c2cecc97032705d469b412785320bf4117808d00d200242ce8b0b196634b43b18ad718162f2c1c788750e5e0a8c09382130ed23d6c7998fb110ce41cc0c94763863a35643b182fd199e32cc1178d09024642a41c890471a12048c6b98cb3197e01047024d59845e3f6c7df8dd89a5b026417e822f035e41645e58d73071e0a8c3b38f431e0e05746714b0b845e30745858c0b1fb63efc6c54b0b9616410a60fc30f06792c2e1178fdb1f7e2c2a60ec09905fa08bc0d88c15181641841c782a30ece3d0c783815b1755305682182fd045e0e3c15187671e863c1c585c16302de323a399d0391e15167614c82fd045e02340348009161634b4659873318162df45e5838f1f7e024439782a31756084c3b48f5b00de3ccc7d8819309d6167460e82030ace03bc60a830f09fa307a399c299045e356414c80091bc61d8c6f190471bc6342417e822f1c5632cc0268733053e0aec37480b70b2e07546f3c40d0685378e11788751f7e04846ecd053191e05d46804d2d96160a641178d2d181621d47df81211b172eac0ad8b909a5b2c2c14c822f1a5a356663b88751f7e0484624815d187934b6585829902f635640e38c619c5608bc43a812119712c2e004829905fa08bc5858d8b1a5a0bf41178c61068208bc17e81ab0dd20aec14f87690f5232cc1f68dd91ae606b48264dd985fa0f361c783cc9b172c2c0d5829905fa08bc04680691ab2302c5be838f03d2024415187671eb63d0c7d88f0709d62eac03790289ab30a6417e822f1ab231dc1c782a30ece3d0c78381631891356617e822f0dd20aec14f87671e86058c0bd8e2b1e0e3402679c1e903ce3422585c1ab05320bf41178b0b19e634b66058bcb071e06b41518b910ece3d0c7838bab02be3002679c2fd045e41d4630cc6118ed32ce0f481df1ae5318682c838f02ba0a8c8288c48965306ac37480b3179601540d68b90961700240748227066a104c63886e918010a660048b291a5a36e46598be519e6318401c80f316160c347af8ff31ab2077c8008d8b060237a41a080db0232378c6ec807b10d61bdc37e8299206a1d2c0c781930426049c2db8e8c9bb312142418de71bb237742178de58c0611f26c5c0091a5a36e46598be519e631845858ff31ab2077c7af80f3007201940458ccf1b163ad408c8de31bca01ec37b86f90dfa1f4c382874b013e146c1094de581e600e403284850906379c6ec8ddd00be17b42178de508c21c0c259809e9d6b002475a8b0aa00310046e44ff9823214d27f9c0091fda2c2a6f2c08b0fa613cc2788de90d9637927f6c4071bab0c347ce4cab86023d52585ccb317ca33cc63080f3007236e469680091baa0bfc1c78ff3199e38546c587030dee027404f807b057612cc7fc8cab2002378c7f681191ab22c2c1f6833901da14ca7f6ccb317ca36e46ea82ff19e631840798ff3199e362c01c8d2d1c2a1bdc03d8703013e027415d8ff9195640046f184b303d201940458009022a40c407684eb067240843d48feca063045429a500180b6121483e8dd89ff3385438d81211fb6050c114844b04ba017c6ec4ff39a5a33cc6308f5f835e06c46ac8f5f19553fb61f684131e9e056c81c4fa78daa1b3a679c009021633cc75ac30d1f6e3722679ccf31b7234b46ea8eb51a5a36e48008d591baa0bfc6798cb317ca03ec1c78b0b07da077c39782131c2a1bdc004810b011601ec7d38fc11b153e9e032822d05463d6c7d884eb0a3a3e9a7f1c30d1f9b101c1a04cf38012042c6e48d330012042c0d58d2d200235640d68cab00aa02cc15d8cb317ca3e3c6c58dc91b7208b46ea82ff053a1d9c7a18fcd024633ca7e6c14f19e7057c6794fa78a72378a7a5c20507d53cbe03290690fa53cb670a86f700f23ad6001800510e938561c782ff206a3dd46df8011054537be203830d1f2536fe1c781e9031d35961a080ed065d34ce200830d068132ce0c08dc8846f0b7c31e82370b9a098a635c30d040a40725fbc20508692d7e116829f1fc6095a58cc5d30c792c2e0ef905e9363108c23941cd8c8a0bba004c1cd001238223dec5f708f91cb6109809f0e431c143a34009839a00246f84713807206bc7b14651885a1ef221ac31b1d6903462e6863c8013073469b8009045e0bdc06882bf053e3eec38587690e9603dc0468069039a10d40ef81af04261c5c5aa80a309d612cc28d8c011c7a044c29940d1839a34dc0e68c71086a00240e680d1204630040ef872d0e260a3c0808d010402194406c810d1c7a1c8404084830ac6) (ReplayFast.packedGroup 6 0x8de0858b0305fa023403481ab1f1e349c83b8fd105761bdc05c87d3046e1da46a484db09b20d0c206c40d0d851da627784f11a8a159c6a546839a6e042c341828d1f86349a341cd3d05fa3fec28dc16519b9061e09382990012061c08581150232146c63b8d731cb206bc3288e4f045e0bf45aa82bb199e36a48408e5c8ca300e424284bb00f617267d4809e8a3732cc17e822f011a01a41c782a30ece1da47ad8f6f1e863ccc3a58fb11e0e073c6df8003024201ec28d85c902be35ac8388e3c8b93338c8388d188a3732748388ccc839f41643288c49035e338a0c3c18703d232cc67981651c55061e0938299030e0a3417e822f011a01a400481cf0a3636a472e8e2b18ee00e42e48d73035e2d5415d825f0bda393c0c587490e8e1d147b787050fa601ec04f84eb090a12cc63d45c9882638140d88b550b3b0aec1a1451b80120a640938187051a073c17e822f011a01a41c782a30ece1da47ad8fbb1ede3d0c799874b1f621c2c78384eb0a3616742e486511b7e000c03d815f18e235ac04f82130966148c2998e3c8ca3057c6618c708b9313ac6248ce3007206bc109807b013e147425985331a31167682c8dbf0006048403d8c3d193a027c10984b30a4614cc666451b85320bf4117838f05461d9c7a18f070012049c0c3828d039e0f340ad847182e234021e6c3cd02ca167463843cd98923f6c64741cf839e2d3c6d48e2b07233e3c16e8057016e165c11b8de7214908de20a8342839f0bf4117808d00d20e3c15187670ed23d6c7b78f431e661d2c3d48fb11e0e073c11b83911b7e000c03d83cd07da3f042758d510426147429c8db0872306ac7c78da11aa206b40af8ca2846f01bc275809103ea03bc1878237035636fc09081c709d6334c279832f199908de7c781651b41073e1c78ceb1f1e0b740d5903f19c6062e10883ed0685061e093829905fa08bc04680690012073c0a5847103d232cc11b8c77007201e437b86f91eea1c1438e82a3053e061c0c582c102b6027c36b8da9197e12cc2108143088e393c02f84650bda397211bc1e9169a32cc17e822f011a01a411b8f7d197e048401d80790dee1be47958f750dae1c747858f59054617243518391030e050c2a086830de60dc2238c0090532049c0e782fd045e0234034847115d60a8c1c78391169a31dc01c80790dee1be437e8f2b0fa61c1438e874b1e163d6427586a30ca232fc0ad8d73035e027c10984b30a3631ee29b8e588ca340d43284aeb85fa023403487671eb63dbc7b98fb100f202047ac84eb007e00e423785f718f63a8463f447180120a6409381cf15d638ac57582fd046e11c46b98b4d0a8a057c65f4d098c8618f22a2c2fd045e02340348121007606b403c86f70dfa40d436b874b0322084c2a28f2e88e3024403782fd045e023403481f51efa32fc090803b00f21bdc79587d30dae3d64275847101de394c1878e5f0ace13fc72d4aeb85fa08bc0468069071e3cb415181ab0ece3d6c7c78f6f1ee63ec47e8807901023d64275803f08de17dc6d58ea11b59194609081b10dae064404f81430b9211c42a284470ca116767ed8cb8839f0bf411781cf1a120e3c79682a303561d9c7b78fd100f233ac01c859c839f33cc17e831d0eb60dac5a68aeb1ae6073c63b8039035e33ec03c41cf85fa33cc3ad836b024626e46d481cf1f812bae17e8cf30eb60dac7158123137236a45a681cf1f8231dc5758e0582e232fa0e7c3ed05fa08bc0e78d09071e3cb47e782a3035640dc3b384131ede338c7e8871319d616767c78c48839f0fb417e875b06d638ac2098415081a35cc8428cbf0e2631dc0e7823785760b7483b8da8839f2d3c02a80b3016e06ac0e78f630d8600fc26f8e4e824f0a640048127046e2ee4088830d0b3a0d026f4cfe31a4516762008d36846f0bf4117823701ae0444085811502322df45e58c1b035e077c2ce8bab1802057c6438b91071a0484854459d83be0c3417e822f011a01a409190a9071a16741f583671db23b0c82a90208b3b10046004237846e16726f1cbab1802223e0af8c8717220e3415187691e663b5c0b28bca8b3b34cc600442d9f0e1cba175c59d067108de186842d01323f8c175820102d2378c0ae81d1046e077c6b5423785fa333c036822f011a01a46d080511ad637a43a2821107da0ce415d8237053e223c7ad80ef09d63ec26f4cf751bd1378e0b48cc285d73f8c17e822f00d2362c1758cc3199e02146d04dd99e723c8a661c1af1ad50bae04c830d011a10040ba833920b20aec14f87691eb63eec3a58fb10e160bac04e80a304260104022851b19863bfc6664d59877a0762594c1b102de32e2216c2fd045e3564594842d18aa077c0ae9059187a0484854838d18e2321e100830d08020ddc1f5442d840201b418682fd045e0234034809102d203bc2758d6b03be10b438b902103563eec3a582111f8e0a7a594c2fd045e01a46c58b29189231c4091830d08020ce415d829f0ece3d0c76c836702ea41648548dd9071a3d2c6434b299b1634cc5948d01012201b418682fd045e01a409190a9071a378c1028e3f1bb237a67ef829e9bc70bf4046806901de13ac7aa8f431db20d9c6f18d6a965334cc6c582fd045e2ca415d829f0ece3d0c84c8d009bc703bc79083ea9bb3048c78b4d8b83be079c6714d5982c635640d5872f02f6)) (q (ReplayFast.packedGroup 6 0x14fc2b742db861a34bc2008435051a364c7018f9309b631946ff82db195e016c2a286511bf217b4131803308c50b6e200830d086a0a346c98f9318ca00e470184db1bfe34bc0d886511bf2017c2f6847119ee0ddc28c82db0e623ca47998d5f1ede1d1c38481df00f6084c291809e88e310d41468d931c0610041868f9318ca136c6ff8d2f036219446fc85ed00be0484238808b00d2079c76c836704d60b6c6af851b0576097a16dc30d022a07dc19c83eb05b63b44131443588020c341df8d2f165a0c7421a8caf02be33dc0f381230d06319401c807920161bdc1b390350a8a063c1c68cfb07d607dc6af4683995e057c67b812303ce10041868f931372364a21ac03b00f21bdc81a8d2f086a33dc28cc165190e357c1c68ed6886b00ec03c86f71e7242320c5c1271be2049c6978df703d20a6418181cf01162cbc0348009086a0a346c98e03072231940c585450a323c1c0af8cf68a3300e43918ec30e0a1bf4810809f00f613ac25985191ff237fa2a2c1af02e2357a0c5cb2f1b260e446328d2f03d20c0c0348caf024206c42388f0719ee062c08a81191abe37fc2a282130b6e1584700451b807221ac04e872d1e79062e6978b2f1b260e446328caf0362022c0b28d5f0a360aec0c585458362048401c808b0e921d1c3a28f6f0e3e1c1479487d300f605040a1809f031e1cb4765844b097a1f7c3c5451b807221ac04e87030fa613ac39685391bfd11c601c87231d861c1438e86fd013a027c0a1807b0576112c12f85ed1bf10e460858390886b34bc6fb81e906063fec67b851b18ca00e403c86f90e0a1a0c04e847100f21be438e86f7206a0c0c0f48ffb19ee0c7409085450282063c1e0859d08691a0e0d884708a3737dc1818d2f03d23fec67b851b08e116761158fd11e2209d228dc30303d23fec67b851b024200ec03c86f7206a3cac0c78545078209d4114822b1fca364a2a2c165210a357a28dc1651abe06b4238c15f195d10d676587730589073e0938bed030f06046f841278532002411782fd024e061c18681cf086a314401c8471051a349c6a68d370802136c28d807b0dee3dd43de44db82320d02238c03900f21bdc69b822f05fa3dd414f82bb061a100478e90b0886b073c1868435051a349c69b84011f2510d60e78d3702160c342008f931a4e0c3417e8fc520ed073e18684db03be073c6b58237822a3f320e7c4db03be079c11b828d086a0c3417e822f080211c462a81cf168911c620084db03be079c11b828d086a0c3408a83390576059411782fd189211c45aa81b1191d10d62a28da11bde35aa11bc4db03d6077c17e8237086a362c62a8d81007201e437b8f2b1eb21b2c6c185f90ace35e221ac2370d06136c0ee830d05fa101c2ce42378d06136c5758237021602440f581df019a077418682fd1b1636040378769086a31ac2878d831afe35e42fc84830db23d62575c1df03ba0c3417e8fd10dee42c42038d6a8d07136c0f381df03ba0c3417e840121621bdc7e88079007200ec2a28e2318911516200830d1f2633ac0b28d5089b70bf4117808d00d2136c2a2828d0d0631c46d08e4100722bac06d8115023235ac71e81af0ca22d5471882bb00be17b41308033169a3cdc2598460969b13cc2778e431bca38da575c30d06820c342038d6b035e3f7c5aa46838d061004186808d0e2e3eec3decaeb053d1a0e699811908020c3434187bd035e2d165aa8aeb85760cea396c51d0a321cb23dec119022a428a341cc891909151626d86830a891c4e27887d28a8b15141df831d18e235ac3898b451d311a0e26d8545061a0bf420381f70b3b42c437b90b28a8b08bc17e8aeb053e0aec151838d061a1004643833901ae42c41f586f706ce01e47b880391891136e18684db0b3a1bf43a58545051a40b41f684011b4235ac7d78f8e8a8b0bf42ce86f7045e3dd414f82bb0dfa1d2c3418d6b0f7a32e45a285448f7b0c340858055016606ac798476980de080407746838b3a1bdc17e822f1eea0a7c15d810b061a100419c459d82160c347e8902d08023e2c6d044db880e0c3481642379bde36820c3c1871a7a08dc0f181ed1a460f261e48cdc88d70c3c36743c982ca34da11bc127030e002414c823718a200e469e82fd045e0f241468d271a9a34dc2358d2309b6036408c851b00f61bdc37e8f750f461d2c14f82bb06760fb410883cf03660dac64b815f19b9146e6a4848505ca350226dcd2307920a346938c5100720bf411784db00f61bdc37e8f750e960a7c15d818b035606cc64b805b107200bc0a444db9a6e05e46918c5100720bf4117808d00d2325c0d98b550576062c3a387450e0a1f4c04f84eb0966146429a8d4888d734f469b8c5100720bf41178115082605c4235807b0dee3dd42ce829e88d734dc6288039192e146c17e822f011a01a41b5811f029a1c8c3948ec30db63c34810842108d609ec27587bd1a890f26628803905fa08bc5758ffb00f20a8c66e86f71e563c2c1e08d3702ca348c7b181b309b508de69e810b046e078c69183c9051a349c7e18d368793078c69183c90dee3f4403c8d2700763e3c0e38c9687930bf41178f2b1eea3c2c1e482a2846f042c5818d3d0d06348c11b828d1a4e0e4469b42379a6e0bf47fd8cdd045e08dc3b486f70dfa3cac7ba874b1e163f64151476980f200ec26dc15f192d) (q (ReplayFast.packedGroup 6 0x16ac2c5473f8e861ab2392c089011a1c941da873f118a23843b282cb049622aa3d2c7a5011602344a448758116023443a890911c226f634d888e92932384447c86706923d9c1cc48758e72254c1ec87e18b561b4239cc3970e661ce4446808b011e1f84361869310ce25243fb86e88fc3022c04787e1111e15d23f0c08b011a19cc34088670d5a3d9c3a183990e5a24241d9891a8e730e5c399808b011e1ce437489488e73022c04688010fee1e8443386750d260e6436183b7121115e615683a8872f0e5c43a888c872f0e5c48d808b011e1cb439f87390e861f743fb87e112a615d433986ac872f022c047839712120f64368859b12da254c2c9857b0af224ec58089b99fa61d5a4b6c08b011e15cc447c7ff0f4a214243ac08b011e16542cb894912a624ec37487570fba1ff21cbc08b011e02343de839707320efc33a86d1109e219c2cd87dd0fee15cc4a987e18eae164c49d47bd8f421ab43d2c69912911d8e1a483988e8f08cc15a47338e661d1c3ab893b0c86191c4bc872112d91d5e04780890e5d1d1e047808d0fba1d1c4b6864112f218a4338884e8e8f1f843bb8089011a1c844bc86450e8e2312390c08f011a1c82399c08f011220d441987df0e66191c4b68697109d1d1e165824d11551cce49d872f8a4e1302396c08b011206da392c08b01120edc44681b7841a06da390c5c50c511ba629f85748d0701a43e78f511e1a3d5400682768b53023c27c87d28b07024408480ee8a8b164c2c7452184221c8404e451b80b202d228cc05b04c511c623a901100f910ee0fc8117203510e6033886d1d8a053221acf390e0510b60d9809c88130be41f783ca87fb1a7413143cd8ba618da1e4c2f907de1c5c3d583ca872303dc25c80451e910bae01f848108ea0b6e808807a809b013405a42998b52151c2c441c783f604c40d141938c96139a0c5c5830ead061e04e8721042505ee088817180a63aaa0b2c1ed06d605320afc0f9008a12ec05040d18c8203420aec1190679056e2ed904a824f182434840bd887610e4348407f811a0bfc1c78f768013002414c812701e2030403f80bd17da03ec07f80f31abe37fc6328d2f165e056c6c98f8f00ae11c40bd415b82be0a341158df702b61e9467b415b86d63c1c3938274817b061c03fc127017e03040788299001208bc0ae80fb01fe03cc05e8b031a463524628816500fe325c02a8f7d038e11c44de82bb039e0a7c113876703ee07d40b88f730e6634f203fc165012200ec0ad830d080e07dc42d90b11a8a1bdc03f84811a82135c298416596060a3469383911a6d056e69e83c906d6047c7c48f0a817b049c0ae80f301fe03ec0608299001202f462a8c85216a056c63b815f880e0c3426d415b845e0e3c15187671e863c1c1e640bd824e057407f80fb0532002405e815f02b605cc0c5415f851a064c7be81c705ba3684209886482b702f4093815d01f60a6411780c102b635cc1c782a30ece3d0c7838ce302be35aa0adc22f1efa0aec14f87671ee63c2c0ad8171207238aa05ec12702ba00240b280bc83272c346a883911ad5059607f80fb02ca062e6bf8d6b02df0c3420084da82cb03c47f140bd824e057407f80fb053208bc05e80bf018201a400481651ae632746bf838f024200ec15190a90ece06ac7b78f730dba3e3c2108d51051a01fc7ac846d0bee05d46bc416582ba0a641178127017e0304004816f051a05947158cb91b420e3c0908f8f035642a20b2c18b024205945a783911b510596117838f05461d9c7a18f0710ea06ac7c7816519d5062e5778391194505be093815d01fe02f40608299001205bc0c58cb9024200ec0c98e2a82f7072c0bd81cf882e10443614193845e01a41c782a30ece3dbc7b986dd00fe3d64210846d0bee05d471b418b818203fc0b7841301e235920bdc341068603b4058853682eb140c23e416f845e39641c782a30ece3d0c7838d1902ca38f20aec12701e20a64004815d177205bc69e81cf18a203d46f4416f832605bc62880f51eba348a0b7cc9701e23d74691876303560b6c6938ad706d62c2a0aec12701e20a64004817b031605740b78b7d01ea2f2c600815f085a2eaa0b7c17502de146a0aec18b02ba30040af8bab02460c34200822f017e0baa0aec15d01e203047f18175017e35ac0818e3d02ea01544de847107fa0c341178d01024610d21fec3fd08122d1c361447185c242820c5c22f018203c4238818b20c22df407a8bcb0e5e378a0c5c18b0a32146e63880f51ad514660c5816301e231c4594872f1a0111c60e78b911802030405f8121045e0c34200888f17560bae82e80c101e21d9c175443596c20ce20e7c0f120e9062e200830d1f2905ee0bd818b0532049c0608435039e300221ac1751c563efc290417b8532049c0c584711802030409c817b1a5a06ac0ae843488e303040ba81cf82be11c20bdcc1502f630020c5c299045e049c060818b039e060463042db809a3e3c16e80b70b2e07541dd8342839f302c7bf8b90831708bc28c818b071e0a8c3b38f431e0e073c16d8169208914660d58c1d02f610d40b18c00886b08bc21a847082f705940bd8471845e302c5d5838f1e0e3e14151443598e21ba415d829f0ece38ac3928d0085b72e440d68bca839f338c0d68c8e831732fc0d68d72824f0a640048127039e062c16d8df086ef) (ReplayFast.packedGroup 6 0x6e4356489f82961a5437588570d521a5444f88cf049622d675c8eca9107122c31148818fea19ba41cc48b0add19be29f85528297052c487866f107237fc44b483991fa037c01588810502220c1dd834b0122025404986bd129e1a6441c88cb05da104c0e881391dd223a241cc59512b6165c4a080970122006c04a802b01260aec41c826103a2034420189830536122c6268df6910302440498881119622d444185970b2a253c4a0895b0d322bbc66b81390442074266bc53f012e02542aa845112ee0344474898304960a6c2458d92989b33dc1b58db8923f154c1b087f58f1a1fd2441c3bb0122024c11081d691030eec048809501260b9c17784130d7a075a337c8810cde22d4474824b1dd5220633788fd01be00ac0498883050222d4440824b11d1220e15d801b00560972337c8fd0696037c01588cb077219bc14088b511d21a6c4418245120b3ae41af48838122025404982ef0c9225dc12788819a4a0dac66b466f8772024404a88b511d23bac122824f05de19244bb414b910224140a5891f189a225c47e895b069606241ca87a1110619bc35648839102247c482814b112e23f41a58c4d1106256a701c6d50da1380640a85bc8bfb17f43484dff831231344ad491f829622046ff88fd0782247a6ffc3bf0daa37a26fcc84f0dde199a6f8c3b90122006c04a802b1d8e37be1fe82ee8de7210c427414b8de6052c1df86b31bd315843684dab909e207c2ef4da99066189268fc2ed01be034c1a049158b961a4243fc01b0056098a1b8c7390c49052e482888102960dc468f887e91e7213c377866a86e3220448a8c4d02961a5437586ad0f221e841ca818906e223ca626c097012636a21b8c6a106e122262e285e09107052c6f446f3911205b40b38161120a22043798c4d10fd1bce44086f3111205b40b38161120a052c62688828de71584482888102961b5448a8dab0de621fa6d5c88102c205b44448167189924561a58349119d22260b085611b7e22040a588f311121b541a586f38de6240e1df86d08de71a8437948899102241444488f30d420d2c0a580df01ba02441f589150782240c1b88dab072a1e643c848838d420d2c34a888307820dc437587909a3f1a841a586f29927109c63b4c4d831202440498d1f189a06cc64946f386e21a9437988609bd306241ca8ee10f35379e42f86a89bcb14e42724de386923ba26dfc0970126151c2c749038d420d2c1e08ef09103240c44089058122024c0b0816703a1240e47580970126243c350855d0ac2164448189050a7e1a9442b87ed0aa604f4469488d911a212a6d8caef0aa1107e360841e9b5b1a543534dab835a06bc61b4da98a8e16ac2c84da1862208e41414d8b9e2605326c1c30b1ac9273e02c80b69393273c4e4844d1385360634d86ea9ae70a6c4338f67072535ae3578241847e09043484d6584620a0a24bc4f5084e11e480384968daf01a411586d69abf13e421385f908f1354625584b10b2625226a6c08f09ee1f4a6a5c30303e23d526a4c1fd1a830e940d14d3d822a34de0fb80ee9a5f0454696c1f901dd349e184833c9a470c241678d0184660aca67dc1f7061a101c1f54cf38a7e15c2675c5c50bc5338e64380ef01260eba49bcce31242113c49b4ce388a2112c4944cdd8d2a334e43486a8999f0cb474c4cc38dde217216dc2db08e532fe31f8643095132e628886cc9967045c0848c3e995f00e425b809e994708bc04e8f971f4932760f38123031d325e29f8e8e991f20544284c8981fe13b46324c87812a0c4c0774c8582660e8c2d5879498ff047c0918c2898f704cc3ca4c778db61be2632c0671e3131867f78fa498ab0afc628c22f1f49312602f85ed04c5307602f8034982b0cdc1dc864b01520bb2605c5f30c8e192405d4bed85ea08b415e829e97730a0c5bec01f1d552ca62848b2896c307847a08150969f07f41d2831307d50d0e1d28e7486770d0c06c833a8f673b6c3d94b4d87a60d441d44b478b2e02c40ed4b458b86178239dc73b10212cbe34b8850965b1a644274b29886e11f20dcc743037112fe22684be8fb3205c41844bf8a4a1c843ec84be88cf1a6c427445d88ba00842334b0d909e1bbc3364b0b80b21344581c43108bd2c061a3878d06bd2bbe3f9885095d7219c416862692fb055c2b44979909e20cc314496d855a3b224b1c5cd0c6d254e2c984a10b1124ee2ca893a8fb320b43ec493b833e162a484c5d1006923de3f9885f0d49231629f87fb111b1fbc2a947bd866219b21cbc7bd072d1a4e2e885cf00690e5e1cb86930b56254a349c3970b3625b21cbc69310ae0e5a349c97d0d2a1baa1cbc88d12a624ec1cb897d0d2a1ad435786a911ee1a4c348896312120f8c36983a90c9a18c44bc87391189258e045808d073219ec3524693811602341a283510d2524ee4be86950116023c29e8e8b0ae9223644689790a8e0e5c4be869512c61acc04780890b12128449d852712373f4c260488d872e25f434a89630daa246c359808b011e023442888670e8220b43968629111a19fc1cc890915af067c4a4c5470b15238632686cc918b023c046862691573e341f94875865a0b221cbc39712c51e9609e81b88e7320cc4274733877e0fca392c2ad0c711a4e1cc8908872f1ccc1cb873912a621d448d87a512121c9436186870d261cfc396888d033e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a742314b8781ca035419e4947833e0d441d54935926e24d422689469287006407d807300e201bc011848319fe38ec6e381e11f5e367c7e886fd0e961d4410948dd804e0064231864708bd179e6b684831ad114ee6ba84831aed10ae29d8967170e179c4b0869f0d4a215c3c287ed085612044a185550d020d8446e442b88562e5c30d85e7970e14ec43e842b01ce0354039807100de01b4031802700322e547db8fbd02f241b46028ba502e6118c5e185e70a72184c601852d09de414c3658bfa9f7b14ec2158b87172a039c06a806d1f7a2ff423f90729f7b05e42154fb7972a2e5e0368179180d2e5607380d509062e540bc85391c8d2e5624180e701aa01c45ca81791f5e14e44548dcb051a368a5cac48301ce0354039853902f241925c3c42b170e01cc036817917fe40dc82e48bf877a22fa5c3c53b085601cc03881791b8e38ec7d78fbd11512e161b58e54885714ec21580731f2e3324039806d171e332c5c6807119523ebc5c28ca08857039c06a842b090622c4215853b1f2e2e1a5c5c28f11512e1e2408483198a2e1c7d78ca4970f01c46568b85851a22a2135c1af04d52b2683f8fd0885714ec0368b9512ce21f40388b8500de2e045648b8900c63e5c5c984ef02fe2e0c0f0810320a60da45c586cb172d10a60368071170a039406a830305ee2e2c7db8b8686d317e41828f551ea211e4009842b08523da41b6836910ab1a94373885492bb11042e085e70bbe257229dc06d0a5214ec83590779f2e2e4a83ac7cd1ea23b0c7aa800b1ed541ce29c8c02a0d714ec07380d50a7241aa838c5cb0be141b6038806d02f22f72835c06d0a5205e460150698c3a186c2e585f2a0bf039406a861d0c920cf229dd05f02f214ea66ac3031ff514ee29480e701aa14ec458c53919a914ee29480e701aa01cc29d8539199114ee29484811f2e331430e8071195a17b4652828d116214ec355505f8a52039c06a905f0a7232ea82fc17320bd38d671a84811c75419671c9061890238ca82fc52900e201bc01380230032009482e84811f2e2d247228dcb1a0635b47198e470ab203ec0f084631f5e179c6d186911fa21bdc79c814f02a2048c1b3836b1a720d6c1d18e2ca0bb039c06a80730a7238e282cc0230032070c0a44faf8bda3eba690c5ed05ba0982135c0890072027c38387031ede3d0c3e9807904d60532627cc4f1a4206c46294c4f836606b462750579e72053282ac4a10c6d414e1b5830316c1414632580b109d11b8e3718478a09b109c2484f1b83ce3c6a825c0e3004606947488794a08f215c3c2835ea08b093c7654b6f96de2dc40d88bb096df06cc0d68b6ea08701b4044808f10f62ddc2688c00a07f40dc5ff503b80da301a777ceef0aad11c600a800508e12ebe037806d175d2f460368bd09fbf0edc7ef5039807e01ec22a87c10df13f967f28922971b01cc5c68483090a33025c6c07300da2e3c23f8b8ca06f120c2428e2ea0631bdc3e38472a053192436142739fa21bdc13987d298b30d1c62c500786620fe2175c42305d53706039807100da2f8c6c482911b793636038806d17ce36341488dc0a0032d147f9c8d306bd3fbe1df83869fcb221409e88d49fc70fb47e94b47877a2d1a7efc595033e07527edc11f18c93f662cb845e9fa7039406a83409f9f0f647e6c3b308393f1e2ca86c28feb1fd47c04fc380e201b46118deb051a36ca6cac28f051a36527e0c01508f13ef6039806d17fe0a346cf4faf803200941314f9781ce035429c4f9580e201bc1ed83849bdf1aec6f74f938dfa1f3424184731f17001c03d440983c610227c4cf1302a13e1e17b82649f0b1b6413b42438d161a3c1214f7f876a0eaa7bec59503b53de61158f77860a09da7b8c52f213a1f9a7afcebf08f93d76288847c9e97174c31f4f418c0e3592798c31105aa0cf2797c4d11e5b10c42544f23824206c40c84f2185f603dc7aa4f199dfa0a02748c3b71d213c5e2b681949e23019c0f78716887f152421f86909e1716147524f0785fa09ea77ac1ed02993bc60f38123035a3ef2455c8ab0d553bae09587949dc31434317843f09553b5e42788330c451ff641987fc9da320b43c14b4d87662d3275ac071050600ac0774e8987661b0a72fc44f1cbb17142ef491f8cf219ec48f4e5b87b6380a72cc44d0bbd393e3ef88209c87173415386389c7f213c3ee84c49c473f4c41b4df38c9e171c3114cdd877a192c05882ec9633016405d495b812e025458c48b58d3622d2482cbdd1b8a12046e348fd9b6a37243108dd091d71a6c48248cb9196243c66e88ea9197349446588fd0696052c4a786991c46256c71f898312d603840698539012a37cc29489329c7f025c04a86430c7a17042e98e890d4625fa715c3bf0d9d256e04b80930a7a14fc2a2895a9c470384069853702963494465896b1282253c04b802d003602542938df3130603444bb846508a238ca6f9c29b1be538562e186971d1138162948df89bff00ac14048fd9a4a23f26fbcc8f0b7536e63f985509b27165c2724d258d2a33de37588570d55313633c88b98d4a360442b489f9f4208520a5c14b113e313466e88b8989b313418e841508021a54375883f0cd2335e32686ce989b0ee4048809505da0b9c324887e91a7207c3c448cf868e0d8244fc14b113e23ac45086a111a6092c1a38ef48373) (ReplayFast.packedGroup 6 0xb3c6408ca31bf91b7e08f907e84d33e5c28e826b01f6038c06a807300e201bc0118019035606cc0d682691bbe34546408d4703c202cc0d182bb071a1b7c7c782d31b5e37f47e8822b05fa318236fc02301c6068c1c6806f00e634540388ddf1c361b7c827828f1ff61bdc72a8f751a9231446fe426984d606cc0d5851d01f601cc06a807100de018c00c848515fe09a457c8cff19e2311c6868d17016a02cc26e84d1057610a46898cf90dbe023c276904f051e1bdc37f87d30f0208241994269804606ac071826b0a3a121457f81a3034a06cc03980d500e2006408f81e104d22c9c6e38c5f1bae378428f80b5085213446de8ddd011e13b45748bb5074a2edc6c48dd305f23ab2574c07300e23774047851f164e10a46de8db705ea3222134c26b023e038c0d580230a3a121457f81a5036601cc1348c6f18f2320c574851f085231a45a9d07f209d147e01380190b26117a134c0e3004606947cb851d00da09ac09c80d500de006405a80b30c9609a40c185930a3e2e5420a451f80e62d4c20a42698a3e1b7c06a8019016a038c01181a503460e34242807309a2161473085b709e221f4134451f8dbe038c01181e103460e3407d807317ea147c1344bf5811a023c6fd8e19074a0a3c7fd8e528dbf01cc01182f706060bf47078d491bd909a606a801901660aec0f0811f01f600ec03980630fa63ec436f86f71eb601e48278bb704d22ed47d28dec95ff06b40d580fb00e60354038806f00c6006457f8c4f1a5634d466d8d3f016a078426e84d109be351420a808f09da34c482782f71e112fce294888a97d709ac09c8be380de01b40c141c581c603540118019038a35dc0594bc99f52413a5e3c11f029d2ede6cf80731b820a346cb4ba980323d825bdc0e501aa103419c451d80da01cc0378ba904d62ffc0bf8bc903c2047c7b58f430e923e5c60b81030a52084c0d581b316f6040c036807300de2ea40f0811f1ed63b0c0388be301aa018c00c80b3057614745f582d30a52147c5fa887d05ee408228ec10300da01cc0378ba903c2047c7b58f430e921c8c7ad807117c6038c011808d05fa08bc6328fa50a3a0e3410981a3035a2eda237c1b308dd2ed606a801905ae02ca5c9c08d045e1b6a296c04108df03d404f426b81ce035429c846f04d601cc036852d17fe2ff423f8c028a5b09ac23781790a592e46039806d178e2f3423f8bc8971f01cc0368c19182611fc6114b8d88fe2f9a5bccb7f08fe2de25c4cbf308fe2fe25c1c06f00da2e9c23f8bac8a5b01b45c68b9288df3e5c296848508de01cc71c817919912e061b5885291630b0c050452d88de09ac0398e2f02f23302237c48304d6039c06a807308de14e4832446f84d6120424181791f2e3312139c5a1101a1caa135c019004e117c139817904d510ae038806d17ce040c5df4429a0be1052135c42908562e2427d8273172a01c4037852d11623e5c6488cad03de09ac61f84dd09a2137c6668415196a023c0318fbc84d72e547cb84b308de32d482f826b082b3f4c206c415081909ae0388cad00de324425980e300c6008c2cb859302fe069464f826b193111be079803900e232b40318019004a0a3c17b846f1e92329415d85ed04c122c607380d5116114b60369076885310ac5c484fb04e601b424184290b6e05fc5c1442980da2e042968428970302240478b6b09a22e42214c06d085201bc5c081ef00c642ba5c4c273085601cc7cb8b89199214a4039806d171e332c65b806f191a07bc27880ff00e232a40318c95176a3d547b7861d0bda32ea64ac07300da2e3c6658cb709e201bc64680711952009c00c8c95193632c423085ed10fa32841468eac996301cc0378c8d00da2e3c65b81ef01fe01c46548063096632c461d84d1198e353437b8faf19773f446504cb180e601bc646806d171e32dc0f784f101fe018c044803920423d243a58f3b042a3f8c6584c958ad601cc0368b8f196e01bc64681ef09e203fc031871501aa01cc00c8089011e022c61d8cc7192a06fc26880b4996f01c40398ca905ee0c0c6588cbd178710047e94bb581ce01cc044808f18763cbc6634b8982f209ca569c29b1ced2546039806f0d1615a24a1c0e300461e541db81a484d703ec13543698f1a0d92139cf9700da10ac038806f00c6250c27d83691976300c6818dcb03de391c7d781731b4635b401e828d01f601e437b87c71e7205440a7800b002609cc23c43698856250c4a8806d09062e240b98bc3020616dc0368173178601bc5d281ef004e006422f84b3208613ec46e8b9506d21b0c82c8bb502463dac395880d0b490da6036806f174a2b4c0388bdd00c6259c1b4905318121b1c5fd4943885601cc65b8e3902e635a42db806d00e62ffc4a18d6892a32e542158073004e006435e86b308be13542c984cd209641ac82e8cb71c7238dc69a856d02e625442db8d68a0d701b435e80270032117c3598b950b26412c26684d518062e246008bb50ada05cc4a885b717854176013801908be165c26a80230906052465d46f18de21542135c12304d53ef607e828f05ee2d6e3e98c650dee000c03c4b5396b612145a94fb7845e09927acc2fd1eb11676146859c9b3f0c741478dc09aef0ed40d1446f85ee08ac1618f49014211bc3838f7304ed2f661458f86972f01c403682f705ea2f625cac0270032)) (q (ReplayFast.packedGroup 6 0x3ef47288bc31c2d105e5ca8b5686db0bdc170c10118c9073e10b826b00de01b400c802505c22e9408f8f97180611fc277903b17fa0db40f7881b17e2073c020804716ee34845ea41cf914a12cc43d806d05c209ac0378ba5023e3e5c601821709de11fc5fe836d03de206c5f884170e461c145f5903b00e22f7456a80e501aa018c46e8faf17aa08ac36d84271802133426881cf16ee03e47e280a0914b01b41708f971806085c23f870b17f921ee170806d042e3e5c601847f17fa410c259870a903701b40378ba500e22f74013801905ee041463290430bcf12cc22f436d85c201b410b8f97180611fc5fe903b00e22f74039806f180a14a41b688f5070a1b2c60483830bf21a34309896086db259c0368c0500de2e940388bdd00e60dac1b68bfb0d4a215c365881b181217e44b0895d0c25105e170806d042e3e5c601847f17fa40ec135806f174a047c0388bdd00e605945fd851d180a14a44b386cb181217e44b086130d1a25741c1881f11ea21741b686a484df0104044811f03c211bc07a87070e063d0c36e87d304de05321fbc1e120c611ba197c0e701aa3e62170c3f701f603f4079821709060b847058c67065e3582170c0e701aa14e40398217090641941fb80f318e603ec2f38b4905c11046013801909ba117a170c0e501aa00641a0833d0442105c20882e1016a137436143f7842e120c039807107ee3e5c8328dcb1c8e3f444524443898e14ca1fbc217090609ac01d80e701ca0354039807100de018c01286f70df21eec38283f71c6a373c6838e47023e14cc25984c709ae390463a84f5084e124c0508b930c3e0aec15a8df487ef1bdc79c86f9042e120c135807100de110c43d8f971a06372c08f81651c5a22a4135821709062e54382803b004e006422f80e3004612cc26784cd09a231cc04f81ab03623acc69c840b07ed22a61358217090601bc681811f00e2372c37b803b1c7a023c21386d7114b3ebc6d1487b9f2e09ac03786f71e72085c2418d6d1a06218e0f0871f823e3daa28ec1ef1ed5110e10b848109063e5c71943f79d12068a10bc44300e6085c0378cff1f2e38e40388dc70a52259c28e83f7077e0dac1c288f487ef01cc70382071c52101c48b83f71f1a1aaa28ec51d00e6110c7cb8e390a5201c45c58dc68e17009c00c845e865f039c197444585860272221c17f042d0f2e19683f884d3398c2428e68842f1474135807300e2085c6b48d5704d2358c1e58b8708860b746a7828d01aa01cc07388a50a6622a42918d7a88872e1c17080731612105426c84dd08890f2e039806f19c2047c0388d570076018c013801918a6022407983cb0e161c1c04e809f057612cc5d48d4f1fa208ac37c86db0886117c6ba470b80e6314c079806f19c2047c0388d571ede3d0c7e881651a9e35c46be8faf02de11166ba84851af50f2e0398c5301e601bc670811f00e2355c01d80e501c6035401181ab189e068c1c6870b1ae207b4181836b02ca3fec394828d0f56353c1e583ed06720aec16784451ab91c2e01180e303460e3407280d500e610046a48d5d1f8a111603880731aae08bc17e80f30112018c01380191f4a1d9c7dd8f6f0dba1c2c7e888451a9e12cc2218d7d1fc235d2134c26b00e601bc10b8ce1023e01c46ab851d01c6008c82782f70dee3dd479c81651ae209a40d5844518a6313c6a481a31aba0e3462a444584d6147410b807304d206ac0378ce1023e01c46ab904f0dee3ce40b286ff0f020bdc14780fd01aa006405982bb06660fcc3dc8073160e1ab2134c07300de338408f813900e2355c82786f71e7205946b886f90e9e1c7438280fd0076018c0a182691af61c7c6ba844b088a027c5c98c531aba3ed46a786d7011e21ec2658d788e3f01cc013801908be12cc26b809f18a509a603880731aae0a3c07e80e501aa009c00c80250a2e121429d8d7d1f5e117c2318d4f09661774115809f04ae314c15d82bd09ba02cc6ae82b306860edc0ea421784d6147401d807300e201bc07d8f9704d21c7c43181e119e2345467c84850a52413c1478d0d1a2e1be437e874f0e96085c037807300e233c401380191f5e118c67485dd04560cb412b48638a3a09ac039807100de218c6ef8d151c362ba608f8b5290c7147413580fb007601cc03884850a52084c3a48f6f00f22edc431904f1bae3ebc6f0486380e6384c7d78e1c8e3f2fac57485290a3a121438f826904d603ec0318af903c22bfc20082130e923d0c431836707152bfe135851d04d22ba4242871f164e2be408f8fe315fd2c9e0398071004e00645938dd7170a378257cc07300de009c00c8af91a1a345c5c2cfd908512bfe01d807303c23e8c7b1836b051a393472b8faf1b4d2ba61348f970a3a09ac039807100de38e46ef8d15023e3f4c1f68401170a3e8a38fc31d04d23e5c28e826b01f604e4039807100de01b4031818315d22fcc6ef8d151a8e1c7c64e838d15fe0fb420090491ca92bfe03780731a2a00ec36f806f00e634540388ddf01f6039407180d51fa236bc19c82dd1a460aec6408dfd013a3efc8458e548e3f078408f80fb00761cc481a8f6f0e3e3d0c7e8814102ca218c1a38d0e95d314741358bf30046038c0d1838d00e601c46ef8ae906060bf472a8d491bf92ba603780731a2a01c46ef80fb0076006401286df1fa236bc12e82bb05ba) (q (ReplayFast.packedGroup 6 0x1bdc3e981e303ca342c3648d1a865f039c06a8027003214cc22f82e285b3165c0ed41c980da005c0378acb1f2e2eb42948cf712cd071600b821701ce03540e28441090214e45c141c5839e05fc037806d002e085c13580e701ca03540388063004a10ac5cf8b9b05b22e9c0e28bad0a660cbc25984c716da2eac02081b309ea109c2378703206a1eec24884930ad6187c4a18b990242077c79b818f05fa0e3415c8ba0838b01b400b806f00e22e7c0e7821704d613bc5d7852902063ebc5ce8047045611145d182f708da2db40e281c917320ef40d6888a88db14a413581b3058622fc5f944458d821aec35f8414885705fc36086bb0d7e01bc038803b09063e5c1718d1d19ea3ebc676828d19ca03ec7e886f70df21c14215841519f910ae795806f00e233d411582f704ee11b41fb8c4b038a337c04581210dad0fde0d98444873f01bc5ca8af683930b6406a806f00da018c00c81c5016e02cc5cc84d1039204845d58b9b084e077c79242d981ca01bc0368025011a02240458ba116da2e6416c839f05650b8e0378b830902120c68842e1837e02d2138c53f0aa1050e1158bd8802f09ac0e7821700da009c00c817f04e2050c5ca82e105c6005c04c83f70d7a1acc28f845f2096165c5b78bf2882f1c0c21386d687ef09ac10b81cf04e20b840a182e3002e026428b80270032117c46e84e4802f085c13581cf04e2050c17082e309de145c5ca817f00e201b400b842b17ca2dcc5f48529011e10441fb842917b50fde036807102fe2efc0f0811f00463dac6328f4305f22e5c3a48bdf042606ac0d68d491765005e10b826b039e09c40a182e105c613bc0bf811f00c6005c0f081030a523dac43e89671e86414c632874905ee085437686aa802f23742778b95023e01b40318bcb16e22f44047842708223ebc20a8bbd1782011c115810505ee005c63287d103de07b46af8bcf178a1b2c5e942e382fe01b4013801905c63e5c5e685e707ed101664785be87ef010408f83f685c73e5c5ca817f00da2f345bf841105c62fe42148c2285c701b460d84f5011e01c41718be685c3050c013801908be050c5ca81cf099a133c20a814309a2105c138806d05c202245bf852910f90b860a184d1099a12cc20b8271039e05fc10b826b0272038c036802305c22f345e08b7109de2f44082840503de079c5e78bb10b0a250c0ed81a4880b01040368071177e0bdc0318f4905863ebc5de42e182861344259841704e209ac08f821700e201b42028b7f16e62dd427782e08a4316140d2440583c209ac08f8404882f131c20b44058366418c296436d8d0e15a2171c11f05c307841b6426f83c20b820a1cf97042e09c403685211712073c0bf8b9102020784135811f02862de413782e30a52227a171c53b05ee05fc5c8810103c2047c071806d00460b8c0b2836b0e523d0c3d58749081208441c681ab035a068c5dd42e380da30440248423171e05fc5c881e10a76047c60686df080a187430d85cb0df601b456d80e301aa008c00c81ab035a02cc05a8c0b17760b8c2c981a48dbf078408f806d00c621e47d082110de21b7c5f78b931f6109be03682710a42085c5c481cf02fe2e441f7826f09de1b7c606426f80da09c429082171712073c137826a8e170d9c5a7426f82fe2e4429d82f7020207841378fda8de301b401181ab035a35245dd426f866221da0a1c21704e214ec036852117120bdc0e7817f172204040f0826b023e018c044804103663e8410982110a520fbc6088c0d08461b7c3e9826f0e36112c0a146df80da13f427d8c250d963082290c271039e05fc10b826b00da3e5c5c88b8f03c2417c5c38fd320d20aec1f682dd16f201040d980f50a411b6e76284788a7701c40368b8d17c1105e07380d50a6509c67cb821709061204135803b039e05fc038841704e214ec07d86db0de237ac6ed86df00f210a47d78d8c8de303ec2408483082e2ba4385870f0dbe3f44378470f81f6120c01d811f1f863c3a385cae90902120c20b80d50e16399c80f8e2705ba2dea385c4810906105c08f8faf08522d4c70b46db8902120c36d870b18fa3ebc645470b836603ec01d8019004a2f1c39187050e1e027236dc4830076047c038881b0e1637ac36d8db2903703ec241807118c62b2462d470b81f6120424184170076047c3858f0f08523632385c4810906105c01d811f0db61b7c82786f18852366a29dc4810906105c01d811f00e601c429d8d5b1b0a1bc462b8faf0db6354a378c6f11f5e354a378c0711ab600ec031822b0e16137c26884151afe359c047842718ee413a36dc22b051a02240798fd10dee3ce479586d71ed611b4065827684e309ac10b81cf0906120401d817f023e01cc0388063004e0064138853b1ab636142088faf08be315c6a984cd011203cc7e8822b192635fa138c217090609ac08f82710822053c013801908be12cc07d803b00e21c8c76187050dfa11bc03c8c6319160a347d78c5a84e3085c241848104d6038c01182710b2e164c0d28d431de206b444988870d5614fc3784271842e120424180711bb6078407d826b0076047c0738063004e206c2ca84a91cca023c27a8427029e3194391872b0db61f4413884789037073c10b8481090601c46ed81e101f609ac06a8063003202d463e80890366222c44986ab10be20542dc84fb20a6) (ReplayFast.packedGroup 6 0x2e8e0c283ac974300bc15a4b9f84a62dd2373c3470d461b9a484c5f50be2116c4844b9d877e3bca5cdc5870d212e6634c8db0972f299c46889fa96e32dc43544b95863a3a625c9c20707f1234612984d9868e0d7a261c4510d32214442588d10fbe205c26182c109b10da61b486ac8d0f1a1c3614b0196021ab25c8c3b306a20f4c1d542cb9d020b2a5c7c13d11b12e3602b80b497170d1c5c1491f841a3b9a411c82110461e343f98b8906c5236648f88d897131a042aa4b8781320bba5c2ced10c512e0e122835e96ff093c5a24b7b8a0212aa5bcc3e30da1235e46b855495df2bbc2ab4b77886e14242554b758b8a2dce75d85e096e30d1c8234b6f8b8a3b5a5b6c5010a712d8634d8cf689d312c428084e896af00c42584b538d2a1a5c51d492f802e24ba488c01712212d2618482b8964f00bc01882b901da12c256dc0e901d62b6a3b1c1850ec52c1e0138b06907b20b441e4b09843203ba583c0e709612bfe1f186d295f31b543664af78b96184a575c69b1bc520be3f988208ce720bc33886730c521ff42ba482f90ce25e43fb882e95d319347154adb857200cc2584ad79f06276a56ac1fb0262069246cc6a510ae1e143f688d89597091422085f29593045c29c46aba08e1aaa4e0c787119d25be1ec8e0292cf04f410681ba92cb170c6d5496395de1552414c6a31051258676d836492bf00d41ac895d8a961a4209bc54b026d1ece3d983f8901f1fdc40749498042098a4a2c33705e1250e77283f4927b08cc2f9483188b6096c2f94829905220c249cc6950d3228ba48dc1f301dd246622d84e8922f019c5b048d5802e2352489c3311619241e1848340910b005c4424901802e248a47ac69711a1238e10681b491bf14a4586473b841a16fc39d81b491bb08e418882b891b704ac0a448d98aa6235e340836091a317144bc48cd841a1012463c0ff1ee1061e07a818680ff07a403f44178a1a105a1fbc10107ed230e35b8dee918303fc7c948bf81123c8245ec0691a9510e60f784388dcb03fc37242698a2e09a2171c64505c522c602188b0916f07ac78b48a981f23892453c30d1a7910b6020842c8ca303e4328429d85fe0a72438c4f510e121b6035886c90d700e4435446d80be11b2215c4ed08550e7e185839e8a4307fc290446f808211ba452c59720a1227e3228e429137165456b484581e62112449c6d5112522663208962842f180410b418b83fe062a445c6311d0d1dae188876a90b317e42eb482f8cfa15d23bac58b0d1e0eba3b7c08b011a1d8a25fc51307370c5407742c98a4e16e2163c2c705920e6c25f87570fba119a33cc253059512fe1cd808f011202344b286450c8223044af825305961dd43ef84c308a22512164c39b05921a6c25f87210cf2213c3ee875712bd19e6324884f0fba1d5c460462784620a0225fc69b0e710b2634d808f011a2bac0478089011a3a04164866512350e6e34d86b1011e022404684bf0c821924323893d117a1ce431386290c9a19fc367839b0c5b3a04164439b877e0cb44898d73073512fe25f869b0d62022404689390c96190c461896f1d020b2419689190e72022c047808d0c4e18a4326867f10ce3d9c367839907b2241a25fc6790c5a1914325893d0e4217144188817097e229a33cc08d0112094c16586778eee1a6c356462d917a190c46387210b8a20c440b84bf113115de1a8837e897f093c2f0439b87b22402163c2c70736235c04780890c92191432588df11c612fc46c439b916e0ca444d42c791ce226c358808b011e02342bb862d058e193433c88cd0d421a9442b876f0f3219dc47186290cfe1b3c1df83d90736234233bc089011a19da163c08f0112023444586690c4e22dc41f88e30ede190416346798d62224a33bc6450c8222dc163c8df049a0b1a316c83110b2227c35286a1119915de358808b011e18b44718677106220d441788590ffe20fc35286690cf2193436685ab0b3615dc46d4677811e022404687210c52237c33b86490d4a22dc42b876f0591227e358882f107e19a4326889387b61b3a316c89b011e02343228641067622dc46f825f049a36443168d989117192432288df11c61c84417883f0cd1221e185828690fb08c4142487b801e11ca43cc5cd0c8217c240dccbf0c711c3e3368cc30d551bee07e85d68de33c4c03d46df857a3fd236bc50d062a18cc33145d788e23e1229dc22f1e0d14b62d589488a3f016c0a444df9c82392c3108df489b311446754269890609a2267c111068113361d782cf1d9d1246228844f13810136083804c88db0b3c2f6826184660982222c5d7006910ae21284b5092110a63018f5c882f18cc6a84411847239f21cfc605050d0cbe32185d9093e18da171c2ad05d109ae11083bb0daa106a10bc6850d163bf40e7c30b050507263a78754838b3d4423940638bf23dda00bc06f00da005c0e7821700c607140bf8b9a838b039c06a8539090601bc0bf8ce480c707140378017039e085c1358071039200ec2408483073e0cbc259806305c63e5c67a8d1d189610a42378bc919f90b8e1cf86bd0d66164c8258f97096601c403782e319ea34746258cdf099a3ebc044846f0242346420b8cec80c70cbc031841109b20b8a031c0e701aa14e4240839f01f6120c037807100c60b8c67a84df09a210543618d1919fa023c27a82f7209e)))) (q (q (ReplayFast.packedGroup 6 0x1a5c67b46a784a61a9a529c59b0c9a1b4a528c69713e62acc5cf8a2e949f0a5473948558d422152526cc0501dd292e8488818948f1a5c2718b6e948b1a5c66742d9815a0b62519c817168928b60c281d48987122c2614a2b8a4e1012271c487065a1a5c3568777059a0264739884f103e33ac310844109c623ca514c6eb0f620f2a469c5c50c49123e127848e918b2314679448f89b2234c444448d891a123c7924a259fe62222511c69b04a628864258edb102e0d7c33f85e0943b1ed41f844e38a2e138a50dc84f0b8a36a2506c5c70d46193c2fdc26d0bf5282628986d0940f1ff431147338b361ccc3684a05891612f2501c697173d279634b8b7493c717bc02f825c8f6b1bbc3da433f9ff20464076833e93c30ca433449578a921a42498c32d0de523ce19688f2925b01640ec49158a4e19aa47bc345170523c61ba83a886570cac190902091db0f6460b48df8a8e1a4245cc50b0955111e44d844690bb217441585fa90d3314467947f1868e3082387c23318351bb62b884538b361b42223c8df088e1bb43878453144e287c5178a350b3e28fa229c44711be1bb438789390fe2114c6698a0888a724e4434845319a6280a229c53f0896114c138848b0fe6379c506486999a62812407cc510add1fc622386ed127221a43548a068e1f289450e8a0b147228ac47b8a30888f1bb446f84468b3f14fc24584538896148c2a884bd0fba1fc2223c1ab0e1e203c34d84530dd6214435688110fbe1fcc3c68447152e298c55d895712b227dc550844b0a462e642ab84050b7212f42a08543027e079424485a711da201a223c69b0d5a1e3442887ff0fe606ac45c853f0d360e342a98ba7027604fc225844714aa24c449689ef153a3a3c73f859f031e1cc4476c6dd048e136245cc69b0dd620fc40889f1152639bc2dc859b12de39e454144538d36245422986eb10ae1aa434d8a4f10a2112c3f98c4d0aa1114e48a853f0d360e343758ba710a21ab445c885708a6112c22387f30ffe1e3447888ed14a627842a98e7f1d1e04ec2cf818f0e6239ec12386dc922b1a6c428884f1172205437789e3149614a473c85b918a2291247bc44b0d4223da407c80f18011c3e48a870f152a27cc54f852315561a6c4288a9f1566122c3ef84c10132297c1a386ad0f1a101410384d918420b0409c8673030a0742387ca1b0d36214440a88b9149a279429185b90b3625bc523832d0e1d286e45c8a56922b1a6c5568cd314b923de47b8270901f1a6c42887f3117229645288fab14c11bb646f8b6112720d441db8be117be0614376859b101e286451a8869122928667458cf2901f288450c8a29145a203c51549159446286c2258ef9173224545194b6191be2d845ff869b076e2f845ef818510a21ffc40a8c6f0dda166c6798aa1176e2a5a376cb7915fe1ac418a86ec98df2a8c6308ab51cfe2b0205bc1d503b2042405b4c6382ae0e1a600caa315322b042258c0097ff0edc5558ab3153e122c5f08bf597ea2f7a2bbc3d30aed2eee29f8e7e8ddb1bb415a8af7803e00cc22f49158a7a1a7448a46a78d5a1e341af867b0d4d226e2d5889a91bf2fcc36a8b070d322bdc6318a15143e28e44ef832d11bd2bde583859715ee14b46318bbb088231ba5ddc3b70d32212c76d8bbb0c8e2ffc2f94c7988b217ca57bc19f15ee11045838c6318de2e9c51a4c6f8d32212c76d8b99174e1a044e98bf913ed318e583869919ed2c1e6928c6e8823055c2084af7833e191c2cb8b07033e31dc3238af70bde17d42e8825c95ef067c63b8197076e165c5f986470c3641a412e8c6300660d5c11883e50d8e13a457b80a708f6338a48cc5970c8e02b448c4c6f98de28ba63bc5970c8e0084056845b09d131be34d89d1155a2a544f9852918d30ca45864c6786520b12631cfb304ba0d5c1d44bbb8d1a17445dd4c61956a14fc5564c5f8122025c06980e11bc9316e62583a89757045c5d54b0781aa039c583853909c1285e2938529142d203e2458523101d31662e3864f0c49203e2dc880f0ae53156293866698a70eac1d68095189531462cd896e989f024c04a83ac9803300455a4c4b86ae0d6401a4c47812602440ec4c25811e322260bc3ad012a305a610c69b1dd113a627484e698370c2415a4c178daa0f6476e83ad18230c54367441186a20f8c2088386981b1ac4367488b8752222c3484c0b90ce1fdc73f4c098a4e3f5a600c69b1546300454c4c0584461072600c84f09161f7429284bc97ff09147678bfb868a0d7a5fcc24b06bd2fd60c282950ce52fce34e86471d212fbe5c185f297d706142ba4be7813207625f2c18517c30d441f183aa97bf0d441f183a8975f094c5d78dac97b7092c26c48b98d4222e25ecc6eb0f620fe25e9c20d178e06ea5e8c527013613025e7c52716192f361618364895f10c42574bcb865a094c62c49038d66240a5e4c3bf0d4916ee10685ba978f1a6c39f4bc591a62d125e1c9f711a2298a5e0c25312792efe1298bbd849e26ba208c41107512eee1d783ab06260ad25dbc5230b712ed66e5828f18052ece1d6829512f12ec634683a8975f19ec35543e186a20f841d4493d8d362c02376c93d05691a9637686a4975b0d441d84b93863a2e4a410c44f1cbe36e44104bab8b2e3bea5d4cebb1cb924f62e8893c974f14fc5cc4855868e21525d2c29505dd) (ReplayFast.packedGroup 6 0x346612082b29a2f142c2c28f2c9a2b15ac2858f2c9a2715ac0d24d118efa0cca687c2f91e3d343614880789a1700e403d49f9806600c44fc4d07835e010c04f47c58f8a1c32681c6490bdd33fe11c8311050133f6007801504c933e621888b89993190466445458942151267bc6cd0b5633d628584a899e3017c5d74a1b8d2e286a676c5f91c751bee17b86fa99d70abc152813a99d301947f34ce58c0e3a82670c1ef0e3d337e089806d040a406a66dc4f5084e11ca669c12103be0642666c1310a41102e20583ff0d85332e0f7814c9993173431c4cc78a4e3bb265dccbb0f61331607e807c9987093c8004cc187860fc265fc5d30e4932f631984aa99771e6465a4cb7827a233a65ac34907290dbe1a5836e996312047334cad8f320e52654c07300de151c2d585688af30ed42bc4ca587123e52651c3d91f4d328639282ad17611c963228724924f005c49343f780820fda460c4ef1181064e05881928ffb16543fe48318c9620c2171c3b505c522c607b88b0885b03d421648698b2a21a2608c64918212d4e34d8b52993f0c1c79f4c9d8d2e37da1e4c1e30791326e03390749933121401f807a8eb31d6437e8079000a09da16dc8c109063b0c0a7801300060b6a64ac08b1e351ece3d98f80979b1bac42587b11db62f341fc4aef8d322bba649c337066a03ba648c6610d9d323e09e8f80991b017422f4c8b822e3dea644cef70e7b1cf47c04c838d9e0c5422383ad02660692640c32d07e931f61878d2e87bf0f7c1ee80ee98df0bc4177833505712516052894498a3024404b84e6989b0d4c4ae49dd8b2a277260bcf290df127764ee858f053207fc0774c118ba209642f84c05833a05140ec4c0183ee07425ffc0350336314a352cfef0d49223e14d888e97e30a6c1624bd5852a387a5e1c093012a0eba5e0c6b503b501860a38060975f025c5d74869833a21a25dec309061e18e2528c5cd0be2294402f85ee915303a478e4045808a22a24f1c68d046a278a5dbc1fd0f292ebe2188034973f0c4c15c4b978c420a7a5c1c43d09511e1e3c3835e92731a6c49c4b75862e0a0a5b0c50f08f92d160cc858a965f005c50588a296130d4c3484a0b94162f546ca8d869577092c7654a518b9a18f47d985f086a70d4c55d4a0b94a2282a55dc35500692a26282853294cb005c4514a5d86320a0a52cc0691f79295e29185be94a30a441458bdc948b301c7068a37851e373a518c54b06aa1a42509c0b11b25282e6dd8d9517e127e61ad843293eb04b483349e7843e2c220c9c597032527762ca858892e727541368abe91c302940eb48698a9e162a3bac3bd0b9a1914156863910d2067c2ca87750d960eb2434c5cd0c8a0ab431c863d0a1a21a425484310bde196430d46f386621bca468ca15066226ca434c8690b9a1914156863d012e18e41de80b10b2e20c466e849f05de0c3c12c834101aa045401a819b03ad21a6322869d11a2238415685cd0c8a18f431c850d10aa0ef404b84a9004e21a2470c69d0c8a165c76348d18b2a3b1a434c65d07b203bc0cb83ac90ab0ef4052833705d9175614a85d48ffb067c2c746a7954e122c55c45d5890e18a22b9c5c50c451236228848c89c7081c5ec44c3876e0f9c0cb83aa891b113c549444787ca30441d444458c461ff42b944118d220f1e2ea8444878b166c470413b9a4a130c22383b7155e1a6409d88ed030a067c55b8e8b10d104ee2238a3b157a0edc20889fd158a1a6444d8ab709c61bac3d8884b1db621443ff8a8d12ea25cc4bb8a69068e13646108251048e04e409d832d199e0fe41e283c7040e083c3538185091a1ba2353c3b703aa3b741d686b31821138e54683bf1d320c9c4eb44c3876e1a5c44d84c309c6294435388ed07b225bc7d381850b36296446889f913ba27d44f385c50a7e1a8442a48d194ba291242ac3471dbd1a9e52884e31136130c34b83b70d4e27e44ee89f50b8a14fc208885513cd1a9e2618a5109c6226c34b83b7142623443538a3691a3171434b86eb10ae2ebc518853f11a21aa45054a45946e2f045324a138986284c1df8a4494271a5c5448b9f1425291e7cd852e89c7226c2618ab518c2138c56083b71472171434b884b1db62e5c468cbe117be061414a885110ce1ffc416857114a61892271c4c30d2e0f8c51c8eb9172d130e52b8697076e130c4ef884b1db610445c189e889872d145288697076e2d845978bb710963b6c2618a3f11a2104453644c38d2e213c3b2884b1db614fc1db84c3148e094c739829517be2dd42cb84e2948f130c19686970dd61ec41db8a2707f2165c34b88510ffe212c3f786eb107e14fc103855302722aec73c44e38d2e21443ff8a4709c619342b7859b0da52cbe5288b610a7e0edc476896f030a166c2b887ff165d2ede1db8a1504a61a5c4258edb082213645244b6191360edc2088b6094bb193452e4b458d2e0f8c5a289df13d2212c76d8b83977a13625a2ca5107c60edc44d83bf07b22d125b0c697146a3ae45e14b458d2e2d145b08a3f15222f2c5364b618a7e1a5c5b0832d10a21bac42584c30fe61ffc3d88edb07ea081c5ba85970aa604e45868abb83aa16dc55d4b75944e234452d4b618d2e2e7c50a4b45999e2a1a55dc18519e529862d986cc94bb1a5c375886716ea20fc4168669057a234a528ca5714a129661db841094af)) (q (ReplayFast.packedGroup 6 0x181c3028c3b188a13f47748f6f1a56120c7cbc539187d38ae6218b6b01f630dc0748ae1189230b41488c33039a31141838f951876181c1418da1186238ac0468c4109fe245a0e6c0eb01ae03a43028c1f0682198c6d083b903993e560ee830709fa326c48b808d001e30c423c85f71b4131266218b6b01f603a41188f411aca30ec2fb8605188a13f41758c4918713e4e6868c2c9f1f33fc0468c309f1b0b3c19e4f578246022c0ee80e91ead3e1e1b382809f0b03fc67442a18602311417a8c331e120a82740ce8118613dde17c83071866311408c850720053dc62fb8fe89edb33fc6184f658a1631027b0c30b1b060a1c76f8c2c9e9713b421284928db70c5c089817d1856078477f8eab1872007c21182830bee1b6c0a84f3f8016053279dc1ed00ce0dac56c8f551ed23dcc008827a95b3002c0068ad89e6f023411781431f0e30b41478f4716d53c86179830b061a30bc61b822f06d63d9413d4f1f988a036427984ff187e3c767578c409e330fbc3e987450e2e1eac1b3837908123d3c613838d18523da4714811d1de53c5e0f081e31e1f309c1be8c36854304445b581151856046461f80f101b20a846178f0f1c6e0a0a78acf131f953c3e078811116d6046461f811518560a8461780d91e2a30ec78782829e2b0454615811116d6046461f80f105b53c3e078811116d6046461f811518560a8411e8c2e9c6f2b8427784f1187638ac62042a1811a078417e828d1d5a335427884f3186e38dc620416385ea0af468882a11f4904160f781e5184e30ac0b1810516d53c263028c429e0f18343484efd802209da77dc06d022203ba77bc38d1de706ac0d14ef183c60be43e94ee9811a0bfc7aa4ee585ee0bf4619900918613b7e1468c3506f230ba60ec43318393b5e0388ae11a1a01e46168037046200fc01a843318713b266208d6d8cca38da5bdcf150429041674a8c33020a0a4401e807d0dee1f1c1cf8c450a1a336c61e439f8cca30ca14cc2bd186109f60878cb316d63a54148803d1d6508de13e823b047208c417383b5075208dc11c8231076a0bbc322864b0d7a08ec76482e704fa09fc019802f00e2076c0d2839f187e04645bd82991a610e7e11c83b504620bbc324864b057630c42fb838d045213bc1cf8c4506023b5c23f8d6d18710e7e11c823105ce09fc1cf8c429dbb100461a4ed79f4a391c3b3423d95c208f411d8e2c99bf13ec66f8c409da3199461f4ecf9f3a3aee2098c349d6703fc03e4e9589063a3e0be8b6a9d1313f423b4e878c4e30b2740ccff1cff0dd461a4e7d811a3eda73dc3671cc730c45a78c289cc315846134e5f85160a3c6168b6b03a719940e98c3e9caf060461a4e55820a0c1414788598906216266fc4f509de30f461f809719bd394e2c28ecc9ca3309c2b38c409c9b0a446164e479ea211da721c16d186939063658cb31c7719946224e378d9631120b4c169186938d62fc842309fa11e2717c3bd014a076a716c55b0d2138ae2b28efc9c5303ec1084e27950a265409e8a14968b16545a244e18b2e1382712c7071e86218a70ec69d204d386e02a81489b37016434e8d9a9c3301740a44d9b8862366a70bc1e71c21384e6d08d8305dd383e1c58b4a9b1301646c44e0798ca326c701c01308e537fe0ff857b034d37f612282e29bf704cc0d14c13890611fc6094b89827a2e2461048ed876623b26fbc13d18411e5e1968796940f122c503856e96df1a5c5b74def8c963a526f6c097012a3d2a6f3c20d17b137963838de39ea2336a62fc64718bd378604a809307c62eb26efc1af0425377604a80931bad376e04a80932081375e1d983ac90db21b480788b69213191c4844dd3965205d4272435b806600c41ad4dc18c8e17ba6bbc5cb1aed29361de8a4c98a70ed462982a918b5314e01a81a118a536f62e68031055a0d6439280d11d9214340d084a89b73025404b80d0816b0ab41da82e305de042c05a4db7874e1a426d9c5ab0d9936be56e8daf16c936c67d488449197232c5174da3890612146d18b5c9b5f120c5ae48cb88a2289a461c6890d7600ac04a801b01222f0c46188ca9b5b1a7430e8b4a8bcb131472785e49b571a7430e4a4d992629326d4d01119b5369e265810d0a0214d26d1cb5900be36226cfc22b05ee09da6cdc4d108c9366626b851a9b2f07b438f4d95822a0bc26c8c0ff193136364cf813d1559362634e9078888b122c2224d8586920a6c1cc4d7f8c3a18426bec5d30c7117ee35185fa9af70e9c0c5888a904b20943c14d798ba6196431c4d7799fe184a6bac2a91d9135c632686669adb007c7b64d698cb2224a6b3c6490be1358e292866c989b313401a4c7d8a2631f26b0c5b50da13576289850b0799356e32c861086df09b41b74be985162fa26abc06501fa0bd4810455d8aba3c626a9c6bd0d7e075a6a8c0330056009400f83b718b5344668682911a21292e29f85c508a2177c2458a4a97372e6c1d74d4f8c8a0ab41d683a90d1a04cc290863c8beb191c2fa412f825604bc2c5485989fa21626a5c413202d351e079807c941328243314d45862a0ae23cbce7707821e5a6a1c6d507be1b4269fc6990dd534f64eb89b304a626ba69ac24b049a28ea698cdff01dd343601e8d0c9a5700f403d477f8e961dfa691c28f0eb1348601c809c8a333adc28c4d1d8246064268dc3bb03ad) (q (ReplayFast.packedGroup 6 0x30c40638efb16d603241c68c4b074a0e746148201099a30b43658663188217f42a784b1187a3f4460b88b68bfb2b842fe8c42840330bc17e8c31019200c40148023003a0c14622802f15c218c44af40c9985e0bdc619807700520bcc0638303186e008c07782fd18620c14622802f15c20ae473a8631066e28c41f540c7985e0c14622850d187a144461d84270a2631040118e2b187e0bf461882f718660c0c61b80cf0196032406382f3023a00bc32d82b505720b3c1c683a5185a30a4115856d116e1cc439b86dd101a00f42d18b6b0b6e0802715c305188a01dc2838ee49bab13cc27e84f9187e30ec61e809710b5360e18780ef0682144c72d43cf985607841b380f101a630cc18c807700ea046c61a8375186e3ddc1f783cf18861e9c3028f6f1a9735947c94c7f83c204740018c7f1de63d8a695c1ed1ede019c0b48ee918621bdc00587d3060630bc7848da0999707b40038f15109b05a4570807b090630ec62182171c59001e0f6806702d200040038003007a0534616872b1e86360c3e885f7109a30ec3078c45198b13cc1838f5480d301a4618808d0dee1f4c61a8c9f986e07b464dc16d184d0576184815c98df0a3c6624c499d9e30aa5cbc52f09663a943e7c56b0b411f2e1878f7a80fb01f40f881e5186e30ac76e8dd480fb120c0b484fd00d60c0404690210fa61c6476186f70fa21f3c3e585f9185e360c4438c2d06ce00f403e8f61184e380c66547cb811a0c0427e806b02d21f2a3e7c06b02d21c643e88f7080ff0c2c19e834109de142c03f8c3d1fd61f3c4058b9718620c045dcc6210cad2e5e18582bb0a1630f47f587c91eb62e5c3e8870109060ee40b482cf19fe08e416a8c2d1aba31bc01e83d300fa30dc76f8307184e07b43724b979b420a0c5becc31045220261808b9680ff17dc03f8c2f06160d0419e83b91c26192430b407f8bee13bc0b4806b00ee17e46228513061e198c365861f186e1bc480280ef1862024c117807f18511bc6181806f184e07b41b58fd307da0f3c3d387a91e863cfc810437b993611ca0fac6cb186d0596786853a80ef1b6c0b2837b187e05a40fa8c3b00ee30bc07584851872310c750855f0bee180c2b18c41188a309c1d883051e76325461b81fd185105961bd8c3f02ca13c462081f50407157c61d41658db60dec61f816900ee30bc101808b0002002c61481fb03fa309c61b86f102c9080e62181f51876080c62282418c06186a101c37b187e05a40fa8c3b00ee30bc03481dd060a3d547b7807b00063194120416981fe040c0b4420182fa30aa0fbc5dd0c3907d603b8c2f03ee309c1008c37060607740fd8c2901160dec61f81f51856040c1018c4100d213bc8108809134f16dc2d2498588fe26c20fbc37b187e07dc61584ef02060b6c36dce5716d507de1bd8c3f09de01dc617817d03e607dc5b58c29186e03fc43743b189f60ec461d455d9d86053a1d8c4ff09ee311461e843708510dee07580d70a7109fe1f683ce82bb0b3c0ae42418ac6309a11ec241057107362e986330c2106ee08080fd02d33a3c61540dd81fa343203bc07701d22b842ae8c3480ef037403b8c4282b339fc61b407782b201dc6228c2701ae03a40b48c3b04fe17dc5dc416981d2038e11e8607050503766138b6b02d2037203bcfb501ae007c755807702d2309a03bc231047230c411d807701ae30ac0f981f718520ec461b8c35071e352c6188c2d18660b9c15e89a681bb30ac0fb8c3703f231040f98c2901d203741408fb506ce311476c84ff060e1ca47ab87ab01fa327a06ecc2b03ee30dc0f98c2900ee03ac07480e301ba2b7c11d823918620ec41c789e7130a1cfc0dd416996d601dc07d8169188a3ed41188239185a30c401e80790dee1bfc79c878106f630dc36f81cc86f7077436d416996d63eac0b4803d189230b20b4c0771c5603ec0ee816900f2002c6c5416980ca01dc0ee80fb1c56402c79a8c29060e07f461b415981d20a0406b8b7c80ef0564613816900ed05661bd815900ed1b6e7b581fd18fd0dee0748281003e035c755807682b305642fb8c430c0a181c6228c3b04ff13f406b817118720d9c0be8c2b01d209fc61f86db186e3e540808c3518660e2426d427f89fa108c081847f1f2a11d461b87cd03fa08147618c7f199631020acc0d701d22ee20a8c4fd188901de0ee80e916d601dc6b282831b420a1c6168faf18620d9c1488edf188a02341808c33184e30d40a8837509b634ac61f8c2b1c6e03fc0f98c7f1ed101de6218b6b00ca077406b80e90bee18143038c45187613f403b8c27040207ec0fa8c37185230ac183808b01f60bac7d88c391eb605641408cff045230c414e82bb06520cf4619415981c60374570827f1dbe0dec0ac8c1d185901de6218605188a181c61d84fd16d601dc5b580d701d20a041188c2d052230cc1a0815196d630d41488c33082610046958c2a80ef30ec62285f703ba0d9c0a8872b0fa211dc23c8077001e004c7b4830706023a0461b4fb581d23ece78482829f5f30b414881cd98860734619455d86f215727d5c4fd09fe3e8661d8f998abe3102756c5631875327e64f8c329c570d9c67f8c31060202340748281046230b400f828701ae3aac5b58ead188613f43038c3a9a57310c5b580fb186e077407580d701d2019471583670c4e33fc1438c2d1862) (ReplayFast.packedGroup 6 0x1cda0acc143185204d4018801d004600a40178ae105020a0c0ac8b088a0b008c014807701e205a40778505187d152e0aa81370b36050c61481350ad105be0b78c3687f73cec61b8c3508023e720d0c143185200c4017808d011e30c40d08c3c870318cc6a241d38bf2397c0e741a18a1a18cc15c81a10961073e3418cfd08f1050e0e78143188a0554613808b026e30ec0638023005201dc18785fd03a603bc08c8c3f09de3c6a0e9c143188a055461381e7011604dc61d8067018e13ac28685070e3230f461f87d103a5073e0a18c4502aa309c0f3808b026e30ec03380c7186606ec2a587190fa2073c2868507187a30fc0e9c427073a11ca0e7cc330376055461381e7018e022c033854b0e3220347d88f5b039e30bc1c08c3506d630dc1b381d3028631143658c410c0230c40e78c2f045e05546138143188a079c063803100ee2b8436385a70b4a15ac2b68c3d096212a430f862b05460e341f5840307f630ac36185b7099230fa300c155184e050c6228c330702073c617836b186e1b2c62081bb03ce031c04580670a961c6440680310b4e15ac2b68c3d0c6612c22a5c155184e073c617838106d630dc0a18c45026e30ec27d84398d9631021c0cc3303a6073c6178137187605546138023005201dc1c08c37087213ac2778cdf01de32cc5b58853185510e661981bb0a950e060e981bb039e30bc0aa8c2710de04dc61d8155184e008c014807709d613bc0778c3f022632cc5b58b811855074e0dd8143188a073c6178155184e079c09b8c3b018e047401880ed06360c5461b8c3106d60e3c0e9854b032a13d42b58c3d0cba12c20a1c1cf185e055461381e7011604dc61d80c70bf213f41c08439186606ec0a1860116d60dac7408c3688730e0409b8c3b039e30bc2fc8155184e0c247908c30870304dc61d81cf185e17e40aa8c27023a008c0148077087218c4078816903760e040778c3f18660dac2828501186e30d46208c3d080242b44364631826e30ec27e81cf185e17e40aa8c2703ce022c03380c70e2e1c6478687d10cae30cc72f86308caf055461381cf185e180461a836b186e04dc61d84fd03ce031c04580670e321f4438b880b1f623ca421c85f9023a00c403b840107d60e3432b81950c3e15ac2678b6b0682136c06d8c3f09621b6e7f58c3c8c0304dc3938c3a887304dc61d84fd039e30bc2fc8155184e079c04580c7023a0d9c7b48381826e30ec0aa8c27023a008c014807701e205a40778c3f0a0a140462084391879073e01783810c0206ec0e78c328c0306141c08601005e1cd42a54601826e30ec0aa802f09fa311418c86db05110e060178381062e133673f82808703055401784cd02d206ec61f8c331daa0c2c72b84db06aa0e045b5841301f630aa266c5f7186e310c3008605099a04dc61d8c450e4f13f42a5c155184e022c0f3811d018e3da2266c1371876311427e8155184e079c0458067018e0474018802f06ce22dc61981bb050233fc7d8871901da30c479487d1071e06542b5881b096230f42138478826f05546138a3102aa309c2a58e75185e30d41b58c371cae2dac63587270bee0d9c03380c700620074011802900ee2b8474087591866216c2008c3f07d605a46258137051a310c61685ff0c061a4462281351852022c38b880b0cae187c19d83b5099904de0188029004600740aa8c270a960dac61b80c70e4e17dc6358e5716d63a041b38077186a1d64619840107d6312c42d8c3f02d239f46188b4f026d1d660aa8c271cae2dac39385f7018e04740dd828f1c221d62740c30d062630cc61881bb051e39f273ac727192b181c6214c6b992a31ac61b4c958e4e152c1b38155184e00bc1b58c2f0c1e3c7c1404c6b98d62dac2758023005201dc64a80ef06363c7a64ac1130abe30fc2788c4098d731ac393854b02aa309c62186070c0630bc622836b051e13cc61b8c3302de30fa635c0c3019a1c9c2fb8155184e031c08e8f6b1d861d64617860f1f56311256cc155184e008c014807715b11c9e018872708f92b666358119186e400c1b58c2e8e4f055461380c7023a13ac28785090a06310461e8c3f03de023c0b48c648a97055461380c7023a152c275850f0a12140c6208c3d187e07bc04781691ed1152e00e8ad9187e152c74e8b6a8a971c9c61980310a9611f40aa8c27023a157c62081ef029a3b0c0dd85f702aa309c0638ae11a4630bc783860f0266311461484ff19291c9e56c8c3f004600a403b87270232216c3e58f1e95b33e640b4803108fa17dc2a58155184e031c08e8ae103de13c47b4808b15b230a461781331e0d38de6728c42946307bc7cc472782aa309c08e803114620c2c1868309185e30dc618847d0bee3bd4393853a9463055461380c7023a00c4011802900ee2b8407780f1022a30ac0f08f69011630a409981351d82310a45bc30b005e3e1a39bc0c7023a00bc7b4873586ce0a1236dc355026d074e39a87ab1f761cc47b9822f06d60a7413a83271e9d050e0dd85f90286074c61646319f82018a0b7c16f1869182e31786908bfb008c014807701e205a40778507187d0806570869102b3180462140c7818e0bcc0178281018e0804622830702b10e7624186da8403031c179802f1f6503263058690818f0304179811d00620074011802900ee30bc182830305ee0bf46228c371866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd047fe84eb0622395c5b5807f185e3aec61580fb01ce30fc03e8c450a26143409b8c41187a3d4404788bd03933b7461b407d9cae2dac1828165051a30b461a82cf080230c464f807d0dca1052073ce5716d63aec61580fb09d603b407380e100ca01dc0d0901d0a0238ac6228c41187a07940478f4c82cb395c5b5816910b104de72b8b6b0342143436d8c3e80ff3ff436086bd062213ac0768c431c261814622807f187e04dc624415d99fe3c0c17741379cae2dac07d82eb18721354298407f9886395c5b5807f188201f4618829919fd018e61d80ed00c60cf427580ed1cae2dac032802300ee0aec0ae86bf06820b5416f8c31185a0234116828d185e30d475484011856076c61b80fb03c604dc17f8717110e3b547dd8237053a10220aec0ed06822b840e44063862230ec72b8b6b15c2057461f8063183e405c2868c3d1fd61f44380854b007a30b416f81c880c713ac61d8e5716d60c440ae8c3f02d2120c36c847101da2b846228063185e059461e850b188201f46188f31068207262068c3482cb13ac61d83111cae2dac0ae8c3f090605a423886d9188a018c6178c43090e01fc28a415d862213ac07680e701c2310c72b8b6b00ee068480e8501188a0cf46208c3d02ba00fc01e8c3905ca30b20aec2bb02ca30bc0e48c2d02ba30c4310883a83933de40e481f682cb109c72b8b6b08f21f243e68f5b1d861ea41158367071e05947e58c2684573b5467f8b7c82cb0e3c0b2837d060e30da0fbc2bb045607dc12b454b89063aca266c4cd186d14162ee8618862317dc1884277861609da266c407185513266198c2d092f0c247c64449867a0aec40444159eca30f21fdc3fb034510260d18c28879f13bc23f8448873b30ec61782f700d605a42758665188a14342898c3d1882023c213839d1e4e0794615817d16d6336c3e8870101010ec60f28c2a820b0c74622850d187a144c620839d084e023c035816909d608c411c8c2d18620bd40828f26871f07bc0f88f0e84ef038c6214137986a0e3c61982ff011a03ec1b3837904ee309c61f891702320c2c03b84eb1baa400c09b8c44871f0bfc14a808d1e2e03ec1b3807100ca008c03b831d071e0a4461a8c43185a3c6411884eb079e105403d83b11872017c204441589d601c40118037007e30e4204cbaf19ca30f427a8c3a879f0fbc37b83cf0f460fee1c68408876312041d88fa0879f008c03b86f70dfa1e8c3a58f4f1c523bcc614438f9e2e0d9c61981bb004601dc73f8c3707de0e3c1e78c3506f20dcc6138ed718fe362a1c7cc371862024c6148bad071e22821e7c3670376008c1c6835108121e9c7b78ed6853330d413bc36706f20dd41b98c27199630da0fac5cd0be506860fa811316d606846198c43186a080414c8c2f051e0bdc0dd83110bee180c61d861d079e175c2408c390bda30b411582771e561bdc68643cf876231040148e608623186c621429981b218141438379079e309a13fc3190c0a3ad2100c11703eb141c29c41cf885e10a20d0c50702df046429c416586ce0df426d827f186d056618584cc82ab191417841438f2a30a2063c1e51a99030e08c87ca805330ac5b58029018e30cc0b78073187613d461e80c3019e01c46178c3501ca03542758ae106d61674616833d05be10542648536805304dc03b8029061e407209bc0230056006c0168097187a310c27a8c3b0c063d7a063c071018e30ba014cc2b16d630cc01484eb00ee03bc0638c2f0d960f3c61b83ef16d600a406180cf0c4e310c61686051a22054c14c40c7970207d2014c319063630bc5c08c3680472b8401881371876050c6148133026a008c27584fd09f613d46228c41187a161430584b08047050c6148155184e031c08e8023005201dc2a58c4102ca073c62281a10a2603bc0ac8c3f196640ac615826f186505660ac82011855056609b8c3b1d2a073c622854b188205640be8b6b02aa309c063806702ca14140d08cd103da07d20acc1cf188a0564617854b1882008c0148201185605f463e8b6b051e30ca100c165039e31140d0854b188214140aa8c27018e04740f08c64839f152c62081650a0a050c61481371876055461380c7023a008c0148077039e30cc8158c3f040230ac0f082db16d63bec2858c3d011e3192100c1650a9631040e78c3302aa309c0ac8c2f0a0a031c09b8c3b0bf20fea0e7c1371876056461785f90a9631040b2850502aa309c06380230052397c0e781e1185605f421d8b6b1caa30fa0b2c159185e04dc61d8155184e031c1008165062231142fc8f3b186e0c341898c331862397c3328f59187e1d743e88d5f1c6a30f474d8c3882cb03b40ac8c2f0a96310409b8c3b02aa309c08e80bf02d206ec61f8c3315b20c3c184814d188a30c439485f902c90c460ac8c2f02aa309c063811d06360c5461b8c3103da0dac809420182b230bc2a58c41028630a40aa8c27018e04742c28c3d011e08041888c45063630dc0f68ff6862308040a18c290a9631042c28c3d0ad6056461781371876055461380c70bf23cec24b8c370c420c4c618420181da152c6208155184e047405f8169037630fc6198ad9061e0c240a68c4518621c8c3ea831082b305640a18c29026a04cc1004311828630a409b8c3b0ad616144388c3c82b305641858c33037605546138317186e07b41888c31011a) (ReplayFast.packedGroup 6 0x1ca40d587ab07f501f6621807d1b4105a61b38e43184e07b400280f101b2395c5b580650fa63d5437b87451ea23d0c0ba816502d230cc61c81430522310c6168f411aca30ec2fb83ce82eb390c61381ed000a03c472b8b6b00ca008c03b8c3f196604646158c331db20fbc1e48c291dee38a20b4ce43184e07b472b8b6b00ca001407887d30dee036c06a80d300462b8428b81651866046c61a837302d230b40b6c27d1c6e30ea0b4c2311839059672b829916d5039e1b38e43184e30dc0f6800501e2036c72b8b6b00ca33542ce828f185a310c6198119187e038e03487d31eaa3da437b8f730006004464c807b04f630e424185f71d4230ea034c005023230fc7218c2701e2395c5b5808d001630c40a6846d1d8630e437e8c9880c70b3c19d400581c630dc0348005187e018c0738c2703de3b22071c06901c605b461d406980d230c404a8005187e038c61d807300c601dc0b280ef062a38ea0b2c06301c630ec0028c3f0a2238ea034c005187e05940718c3b00c601a461782f71cae2dac14781bb00ca023473e8f550bee3dbc0a18c39085e3d7471d4143807e121475940058342038c61d8e5716d6018c0348c2f051e06ec0a185f71d4630e401f800521121f5a002c0e31876140c0a185f708fa10840b48c3d188a01dc039800502ea321c618862102ca4034249418d83c230aa0a1c169187a31140718c3b0a0601dc039800502ea321c618862100d230bc117816500c60bdc72b8b6b051e008c7ac87551eb61f54151838d0a6a12cc24a856b031a050a002c169187a023c002806300d230bc17b81bb02d230f40478e5716d601940b280e318760a3c2fb8ea3187200fc79a400582ca018c0348c2f05ee395c5b5828f0376019413280051e6905d661b816d83da07c4728416981c630ec59485f700d2038c61d806302d230dc0b28c2f05ee06ec79d8c270ace1b4a0b4c0e31876140c0b2807300c601a461781bb00ee321c6188b290bee3cdc2b1855f184e07bc620416589d6059462084f11f2d0596071820281cf3ab4071c0e701c6309c2b0816707623102071c0e703c2038a09bc501088504160d08c4481cf018c0348c2f05ee06ec0738c4509fa074a073c0e7034230fa073c46900c601a461782f71cae2dac14781bb00ee39541ce848309de31140738c31012a0c54077806f184e04dc43b8104826f07b40b28c3681cf01a46178e5716d6018c1478e55188a11a41ce80e7186e0c6c09b8165184e1da40498c2903d610e20b2c1ef087104de0348c2f011a13bc72b8b6b0906018c17b828f037604160328cd081cf01a4617808d09de395c5b5848300c60bdc14781bb00ca33440f6816480d3018c0348319188a3b4403480ed0a71038e615807f82fe30d2034c07100ee01a461f8f45187a038c03f8c3a81c701a461f807100ee140c077802d1886181c0ba407f80d230fc78e8069187e018c0d08c4500fe07940f78c2b02ce309a03fc2fb084e13d404781bb1cae2dac0328f551ea211e417d81bb1cae2dac03285a90dee17dc6a540699886018c034807d8c0a38ea034c0e31876018c18e8077073e0a0c0828eb480c730cc031806904ee30ba034c069187e30cc031807300ee01fc03e84f309da311461e830f012e03ba03ec0e700fe01f461882fd011a395c5b58c3500d230fc0b48c3300c601cc188806500ee3d547b9853b06ce04dc622830f202e03bc0a584011bb904de619831100fa30c417e8069187e05a472b8b6b00ca039c0468f551ee614ec03f8c3500c601cc03b8137187a025c077830d186e0dac64d4137862201f461882fd00d230fc0b48e5716d60194073808d0e321eb45dc40e7986a30cc6998c9e80ff01f4618822f05fa395c5b58c3500d230fc0b48c3300c6019407684eb0a1e14242888c41187a311403f816d03de309a03fc08d0e2e3eec224407d9cae2dac03e828d099101f60348c3f02d230cc0318073062201dc61a807f200a01f4275850f0a1214446168c41187a31140478f79060a3c3409b407f986a01a461f81691866018c0398311188601dc618808d05fa3d647b98f0d01ce01fc07784eb0a1e310409bc16d1e22309a03fcc31012e22b403f8c3c81cf30c404681691cae2dac032830f061a311461b8c9f198901fe2ff86030c7e311431088ae80fb125c619406998663a7c031c06900c614e2034c06318760c4403b8c3f00d230f403e8c31012a40148018c2f00fe01bc6138e5716d6039c37283030391039e0f081ed099901f661d8311187e039c09b8c2f00fa05967218c26826f039c14a8c3b0622395c5b58c3f00d230f47f587c90faa018c621807700e2085c1858d3104fe400c31f8b4d188a024c180862110e230a4372818d1215039e0348c3d187630fc0738f91185d039e1888e5716d63fac3e48f5b045e0bf43729017186a311464f8809061a3f12034cc3b187e13bc72b8b6b090605a4031831100ca01a403f8c31068230d41868c37193e391c774407f80ee3f4c802406980c601dc04b9003185e30ec27781690622395c5b5806500d2311418780ef004a01bc613807d186218cc15c83d90de230da03ec4ef1cae2dac0b48065186a100461b8c9f06d63ba47b9853a80d313bc72b8b6b090605a41888065060a05941468c2d186a104c2008c2b186e078c24b8c3100d23ba47a88f8b08e9018e61d80ed00c6)) (q (ReplayFast.packedGroup 6 0x75c02a81d483ef016c02b81d883e7019414782f71e69074e09581a4839304ac0f981a4837718f4177850d1e5d06e632190548343191415683b505dd063634d8e9882eb2e445a683d3026236841c3416d852a0e4a0b4c3bd03a9059650e866882c727ec29389f082b3025c2858d2c82a7297431c41518d36223a0a6c5d912ad046e3fa8556820b026c16540e78c9217ca071ceb917b5033e32282ad0c7903162508d0880ff03545d5811719e2139203ec6430c9604ea03bc699143101a63258a1280c713c40f887d280530c6c69b402387761072006c6b31781002e0fe8c00800f040c389400582160b4c6934003800e0d9c0068c2f1c86309c001800500163c0c61682a11ed9002e72b807f0006002c00240079cae01fc0018005000e002e619811b05f60412003c00d185e000c7218c27000a001c61b800b18620a84616823102b1002e0038c37001a30bc0058e43184e395c5b5807f000a03c40118077047200a4614900b006e00f461682cf04b9001e0028119187e0034617800b1c86309c72b8b6b0006033c06580f1060e001c62280790dee34ac82b4029874a35241a187950b2a38ba006cc351c86309c72b8b6b00fe0014078800d185a00f40018303186e0bdc619840105fa30c4005802300ee0cec168838b06ce402c61483a51a923df43ca400d80060c0c61b82f71866100417e80631861002e0018e5716d6002c61782f706060bf41468c33186e30c46168c350802018a005c003019e00140698e5716d601dc0058c3705f23ddc6198c3f05320592005c003019e01f2001c005001601a461d800d00060314659400d829a30cc72b8b6b051e003461740038016395c0a68005023600a461e8c2b00d230ec7218c2716d6038c61780030dee3ce47958b290bee3bf40a740299c86309c72b84f909ee00a2001cc2b01c630bc7218c271cae2dac0a68005023630cc0058069187603c403c80e7000630e475185f70aba348a071c151000a03647438e5716d605346198151000a03c406c80771a1a1bdc37f8f750f02054c61886df01c630da0a9c151001601a461d8c9502a500360a68c330016395c5b5800d1c99053600580050232053461f415180160d9c0a88c2f029a390c61380051cae2dac61f8cb3023230ac4298c3282a30d9c0668e43184e00140788e5716d60034616814d187e04646198f891a1905360348c3b018b13c47cc40699c86309c0028e5709de13f427d8c3f196600a6622802918810036118800501b20a0c6218f410c0a054461d400b801a01a4617800b00fb39fc7218c27000a03c406c8e5716d60a1c7828c2d052230cc6218119022a181c61f8c2b05b630ea005ce43184e03140c680c51c86309c0f78c41001a01a4617800b00fa30cc720800481c708b40b140c5801a01a4617800b1c86309c00280f11cae2dac0328f35000600f47b48c2d06ce05d2005ce43184e001407880d91cae2dac011807715c20234047808b018a00040058c31187a30a403c8239074a352437b834311ba1e5479c86450afe0534717840b1c4101a60068e43184e00140788e5716d6019456f80e307da01a437b86fd02d21d2c61581e11c521f4c04581b880d301a400280f11cae2dac03c81a1000205b20b4c4031869038e0718c3300d200340b4816d000a390c61381e1185632cc0f78c411ada00320d0c0051c86309c0f08c2b196607bc62080f11cae2dac0408e95040505b60718c331c86309c72b8a5916d505a67218c27000a03c472b8b6b011a022c0628c3118521c2c3ad40e380d200347218c27000a03c472b8b6b022a30ac0f0875b186a0d9c200807d011a022c731407d9c86309c0028115185607840788e5716d601945ad4069801a390c613800501e2395c5b58065051e0a346198c43185a30d408c8115080230fc61581e100d21f4c37b807d00063192034ce43184e001408a8c2b03c202340458e7b00d101f600280f11cae2dac64c807b1872120c2f6805f20f230ea006ce43184e001407880db1cae2dac0328c3703da00346198119187e01f4617836b0b3a310c0718c2c80fb0034619807d186e059672b8b6b1e0630b401e80051c86309c08c8c3f03da03c40328ed519fe08ec6188ee91ede2132006c07d1cae2dac0068291051e05a46168231185d003600280f11cae2dac0328e43184e30dc0f6800d1eaa3dcc7a18165185e0dac0b680111de9059603e8e5716d6059401e8c2d02eb08c400280d9050105967218c27186e07b472b8b6b00ca0014078800d1e69039e72b8b6b007e0592006c07d186e390c613800501b20234000800d1862039c616823302d2059437b8f2b02da189c617416d86d609d20b4c00501b2395c5b5828f050230ba0b2c00501e2395c03c8b6a81cf01f47218c27186e395c5b5829101ce30bc1b5889c81cf3e3c03ece43184e30dc0f6800501e2035472b8b6b00460d9c0738c2f02d20234047800b186230f411c807d187233c46168165187e04640ba8c3282cb008c0468c310472023c61e800501aa33c4616800b06ce390c6138e570a2e0594619811b02da1bdc79c8ef482db001406d816c82eb05347898d0c80fb05a4005800106ce390c61381ed000a03c472b8b6b00fa30cc08c8c3f090a362c03d407d82d2022c614808d1862002c1b38e43184e07b40028e5716d6008c03b807d196630ac1f7814d1f46) (q (ReplayFast.packedGroup 6 0x2d1c2a8845f10e2039c1228ecb12de23fa1bec025124e23545c7888504420eec35488570ff21fb435080170b36204c65489250a7e09c41be856f0b2e12d449043858d52215c3f68901002e0e14337888c870b005c012813917c608847f242c985923154145c59b0c9a2be2072c28b159d03561db894680e313bc239406d8ad612a2012c385002e244407280d500e601c403780251146235433d82450496093c45d89290c9201b42e583410c260cc43268567077e0e1c1a8886f0572206a2b3c165122101b61c2892f002e228c46a867b0c36005c1278929049622ec3248245122201c4037806d0ace359c838868d12560e1c34f8bc88cf724441c288d5125e005c45183310d5601c403783450cf61a92430c3bd0162192c17840bf817e01ea1c2c38b070917ee0f28212870b0e145f18139125e235446c8900870b24bc4888207002e0e1443088ee870b01c403785fb0709218646a86a910c21ee45b883f9048a0c7443b488d9952249243bc07100da2cba438c937126a248a42ec5c310b921be03980710ba61964309486d8446238242dc2b1075d216602e892c90a71914156896d075a1a2434686c30d8e1c92426c69712c920ee34883a71a3116961ef825684d309a46118cb11cd10c4e18985a484d309a46098c1888e311c41b0868112c5207625b88448fb339743ec8572903706dc1744815831226f2405c0931235202627984ff09f239aa3fac46308be191c83843eb95f20faa1bdce07001e0dea2c0c5810a162e0a3acc5b70eb11f2e27684b70a5e3e6c05047ad88461eb23d7c95718991eb603584fd1ea51eae2a7854d00691ea64d7832d137d0146028826282df136c076816e8a3f147c70c85f289bb137428d47a7819e1434392479b80ae098a3c3c31d1bf91dfe2648c1700f1176e32285db055618e23b5c3b5055a41ba3b4c69b027a0da23aec50d197912fe04a84be8eb7022c80c475989da040c06390928eab07f41d18dfa8df7120c37d473f87b20ecc1d4473d83ca07bc67347379c9633b46e747358d9e31f436847298e52074203cc03b01f601e2399c33b1c151ca67be81a88e4f023417a8f548ddb1b541ec80228dbf1cfc47144e98162192c2744683849e2f1482246758a1a3cb232bc5c31cb1114e0c286de87eb09143c343e98d2e2ea20dbcd2507d20ed41dc86b50e4e06dc51c8a15146a2844106818908a6166c36883bf0cae250c1fa8675195a1ec232bc3b911a1114e69283b5036e1c9c1f48a11146a062403b8a2e836f34941de83e90e4e0ee435a82bb036e3ac454383490312389c5428657072a0efc22988c48caf1e6c3f7866e8b7714fc44641b7836e34941f48727076a16ec53c8a7714ea083432b87b107f20cc44dd46578fda19ba2ddc6b51f021e0c3c587f71ece1d0432b81890b762ad232bccb511c60efc55a8c610dd906de34d8d25077a0fa439383b5027a2ab432b8683036d1c9e69283bd133e0ee41de8d25132a263c34d89970a521a545864439885e10e423e45bb9f021e143d8878b102a1ad410685ba8e33149c3364717890e0f3632c83cc8e27170436d470b841a401a378c5cb01cd189e07c86268dbf32ec1f941b79bce22d435689bd063a09143a1829505ce02640db46db8882039a2ddc7330b751b66220824501cd195e508865713251afe243863a8d2b0cc44c5468383122aac09e8a348cd30624300c13d0c01195e09e8a748c630404199877f042918ae0798bd68c4f12dc2768f488c1717fc75045fb877e22aa2ebcbc7062116b61a4824f14490fa61de83b50bae151c36086bb0d6a16ac6d9852d0da216b41f485890a1a071c31785fb0ad1175e1da83b90d821ad42d585d70a59180639e83108bfb083409e89c08bf7182433145d78da207f410b430386060bfc6da45ad8a8e16ac29686d10d2207f46fd45a58d121a3c11e44398b6632e21fdc1df08710b6e2e982da86ab0a8c1fd417586aa05d22cec1e11f9515fe1da8d4e8acf0a445f4455d811a355a2abc0f51a0d14ee1dd89448a6b13d48264515896a3d2a288c4ef1309143e2e98d5a89ab03cc68544cd8072351a264c1ad19a507260de81c8835307ec0d4449d821a366224bc3e5190512461db8bfe88eb151c4ee44718d323ae2236c503207909ce139871e873718dc31e8511073511a6084851a88931a5434d8a3485c30424170444380b61eba21cc0f51bbd106e15f8d20862b0c543198746882b168c4018744881b40fc71c4287862e0a1a101c53f10a22e9c3ff82030add102e6928a3e88131a5c4278b99103e19f42ef43fb876204ea1e4c6ef1cf10f162c9852c8763192c748439f8dd614a44088df9078a16e212bc6d504ad0dbe351836e873b2be43268c54871f36841d4437d8a7e19bc2b88373827228b218dc69d20510c661f486ce862304f40da42eb8b26191c24e845909cd0b7e2d68b4485b719641e6863f0c8a1daa16ac05d08c50b461a4836285130c5c14442cb8d32223212bc2570da10a8e3218e9085430efc36941f58c8207d214ec5ab12dd09de127827682db3e9c31c83bf02d90a662d5854712a509fe420827d903a17ea13dc64d1f4d09de34d8a2084eb13bc16d42658cbe1b3212bc6d50836106463e86ce845708ac11b89ca847700bc0198af71212118a11bc9c90456112c4e2422b8922272210bd0950da1080e25a8fd680ab) (ReplayFast.packedGroup 6 0xa3456e4c1387763f1a451c3b717bd1eae45187aa80c302ac03047cb81f21f2a4b2c14712c90e3e1f1838e981b18dc2c086d29807186c6b3492b92562e42600c6490d3a3b1a5e6c26517992ffe10e822517d106ee1da82ad03752ff66d8862a8c630be41f78630816b02d402c81a097ef121c3268898925b24b47bf48f19b4223c2139c1ef04e52f166648899056603b4796458789b6161c03447a9978a1ea25f5c64d14352fa66dc87ec97c700340e883a50d9d2f161988bc491132a9455b848b1589206640c888897af11642fa47ed8cba196c07742c98fda0b225e6c923116d2f2614d8d7315d20dc2164c811107e0b221eec6d507ba32425e2c32913d92f0614a848701a1151625085930a8a163434586c503712ee655e89a1041a2a325d8caad08a22a8a274c59709d12ebe3278370975b10fc2734ba98a7e3a32519ca331095007e00f80b2891b0cb4741444f889e1232339c48b0ce52df65be8ac4974b0f044f541fd834e07f40ff86d09727196c31b454b807a152a5c6ca9d1526122c54b4b81875207f41d74b7d94f60a6c4fe4b6d96da139a5b9c19f0b2a1534253858e96132acc5848a74855f0abc251444f96e62abc225844f15492dce226844f153d2d3e7378b4e96e31a5c5b94a618cb62982306c1ef1a75128e24f8d0888231834208447585be128c23a4613893e03421e3c3c70c252dae2ff8e2c88232574208803496b72ca47ae8898969f2a4c2938a988947128c0774b1996322f725a4c05f08c12d167c28ce901e631ca597c68d0c712c666e384831b9509a613486a48e1f361c62e82c11b690b3e167870e8b771a642dd4003807600e40014ae181f60852206c40d15c241846014b09853627ca570d03708fe2ff256fc30f0cc5177e34c884f103e113c2ef867d173109fe13f8c5495b3067401a4acf90c2337445280690466025402f843111ba12444348b26953702540488d1e8d5719f42aa466f8cde09c409c86aa94ef025404882ee94cb408c5ee4a5d87823e0a2fac64720d217d252cc24f09b1295e4308019042d29461778b4905e1293645288a300d1248e2da892293c70294077486d877221b220dc0f3083508ee015823a934f13c44d3427581f609d244ec5cf113900960fe802489530ed425445cf8b9e278a189c3a10625292e34d8bcc837706ec31c4a3f8d2e212a24bc0651e6901fe053807e83e703f40f941238246385a074c0e9092d08de25982368477007c11d410182023bc2003c1e5000d269e0f289a6816b191405a4a3181fa3442373c69b0dcd28b63208a50918b376c46248af989e22ba2eac2170baa064a512c59b054128862198c8c911b0f9c1f2888c943b3e9c50cc5b307bd1aae22086aa94271ac435a82e8907314fc41c4a0980b600d24e0c9c105d127e608482ec93cf27e422f49e388b2370202bc05700b6076a4eec8a703b5272e0588d5892af00d434989568f571eac2c449c98d66075a0a9cda102a527161068a5693832e3417645f18d1a278c2f84985827a0b2a1c7c351071e318a16fc54705bd259602c81da92c70ba43cd82ec8c1b1a2c306856892bf0efc48f4179871205e24a8c3e301a9251e28988d48cc3198432f80ee84af0f6c12b4945876a3282208c549082124de1228ba4926b0ef4497c0b10b2e075a355c5970d5524b656a8386817b02f4760492b87b20ecc72d88931af62d3212bc38904ad234e50486ce9033206441688d29253149c6fc49278cb21b4a492c1971159248e2d980ee92431b5420387349223244448dc91b096e12d4636491b9c6212ec638491198e638f425c8e3284cb16cc132490989b2233c122890782721a865a38b9310c1085e1de86a08017003410b800b0da1240681782e891ff16ac2cc46a59a4a2a6c3528a1e8173042c05c44bf877e063200bc017097d202e00b880a8b4b005c2d247ab802e1eaa3d7c0170f5d110e00b84428e6b005c39a439b802e0e6a12bc01704ad056600b81588477005c11d43c7802e0f1a208c017082123be00b8f4491c3005c60e48dd802e33c2061c0170185236600b8d828053005c01448d5802e2932462c01718a522f600b8b088d27005c34948bb802e257a45bc0171a8522be00b8c5a915b005c64943df802e0f7a455c0171915124600b8490914f005c4f34475802e11d2451c017175d0d4e00b83529143005c625489d802e2422447c0171a5d223600b8ce2910b005c4534583802e160a21dc017087521de00b8bf690e3005c815486f802e4072077c01701dd00d600b80348dbf061436f44e390963b6c26c88cf048a04e44308b47063a138a392c15b0e49215e1068a2a90a7192c763481b87e20a5418e8cdc8543193415048138b56396a3ecc3bf19691aae1de80b1032607642438bea8d4b09dc4e346a18c9602c4177467b8a4e38f2145c48b08a2292c14587d88c7f174c32c863e8adf196460683cc8acf14fc1a4869f1c2915461da885289530ab45d880ce817702ec58c805703e9123654a848d1535056e00b815a870b196465f437d87ca1974367426b8cb21b320bcc3db04d501ce32286c280df1b4436683bf0c9a0e4c33f8624804f0dd467f4025874a069a00cc115120d005e532892f004a005c00c8ca511dd00664808017004a01cc037802700321aa442b87850fda0e1446a8b8f17b6221445d822106fa25442b481790a7a)))) (q (q (ReplayFast.packedGroup 6 0x2afc2bf8a7d076e2a3c3ba86410b9a27fc19681bb01a23324243864d065e2a9c293866b107e21243c287db0f7220dc1f88441077e17cc1d4824517f628f2197c1bb199219342bf8a7d0eea27fc1db8023151e2fcc2518a3d0d361b1c47988af0a2e24620ddcab1052a28f434d857f14fa0ac40118a8f0eea27fc19685cd0d3a25fc1e48aa7094224c4741864d048a0cbc0dd88ba879315fc53e877513fe008c5478abf0a4e0f245964625866227622bfc6250afe28f41a4869b00462a3c3b688b50d5a308412287b9120d1db60118a8f0afe0ef451e869b116a1ab4122878d0f421db4773818d1c3e081c18e829506e61af4174476d90262b1c5538a3d00462a3c34d86eb107e1ab43dc8abf0a4e2354469876c91ab0efc36886cf0b36193477683ef0cd51db651e8349184204e423387dd0afe1ac4359800d02d202640c2872f137a188414a876c91a7081c80389d890371acc35883bd014a365471748138c4a234c1df8a3d0d3622d435682450f422f54409445388a604e47c087830f0a3d9c3d8881b1c3d114e2cb80b1077a2d1c0ec820708a5234e31288d3157e1b4c2cd8023151e15fc51e83490d3622d43568c21048a1ee409c86a118122a9a469c6250afe19340118a8f147a0d2434d88b50d5a1bac61082450f7220fc09c86a1154e315455f48138afe0ef43228a3d0d36008c5478b9505d11db62bf83bd147a1a6c45a86eb048a20fc10b82e9154e0c7448a457f93fe1db451e44718d3211c2011ca3d004623c20bac6d50afd008e110881302ea0cd401186ed14f905d60ba802314fa204c4bf86d511aa1b540cb8dd7055a234a46ac8d501b630ac469417580460f6453e4023947a008c4d1817514d60d2c6fb8ab0804728f451f869b0daa1c445538abf044229641df8023063a2f3a52cc17514d6204c51f864915620ee455f82210e222a9c34d834b10a2149c59686ad116a30843ef86ef0f42091409c8cb51c3e061414a81d105d2026418e84c10cd6121c31080d1158d28fe5618a3f1db628f40ba8a6b14b227624a3c69b147923c661b817510471fc453546ab86c6208c3c585e30fe61aaa409c9ff147a1a6c0ba8a6b10963b6c5ed89d88ee3081c515417582f205d23b6c2c5116905d60ba8a7d0c4b28f41a48c3718410e1e561827713b10dfe1258c66858b092c4ec427b8d360dc433f8c2082eb2d3413d82a9054a0d441e9817505060dfa0bac17506a22e441e983b311e20e1c0fd82c510260692162c27b06a225fc4a3427b8aee2b1c5a6829507a627fc4ec8a3d0652092c16287710eda3b6c4168bf90cfe09ec3124c8781f6303a641c5ed08b921764c8813d14bd0cae4e68a27049627c214bc58519e9091e38484f7011e03d421690210422091c14b832b1d051a7e34f885d1df131fe0468caa98fb195424949f9827615de6b483b3169a0ac41a889f9071215da63cc25f163a2efe5df8d3c98e7015c12e40c5837603125dfcc711a6a2efc4ef4c7193ae34d44fe471187761a7436a871098db0edc1f18be117be25440cd81bb018a0ac4154813a92af1a744ab41bb88b607d463b40c58c8e1a4c63c8490816b19242e68775055a07d40dd80c501692fc646987750afd1dce1258bf10ee62aea635c25b04b200d2001c00300f5316e3488eb702662372629c0fb01013146035808f09ea3d52282c4bb08fe1c1c3e18f5108460f3c22a85f70a09279602f805914a11396048809709c912a636a83d9095215fa2eac69707d227944278441048a20cc2ea4c4d8c4219aa126c24d136d0da634d8368904b283441288ce989712ec75383ce81ef03dc3934873848a22d2276c4ed096a21ca1d1c3a318f513ee79c87c709f6380c28e4c4981da3fc2173ccff110e0b9a20fc6b3083d311e2899024988b371c27d8dcc8b7f08342df4c4385de006417849f99b422dd41d4489d982200d412d889c8ba319242e882590be527064fc89c098832b144448df2987f171c1b84c3d80be00d21cdc5090735054e11881528e23165c3884c3b876a2f8261cc33b0c3a36724a1c31d128530de558813d13451f660c287d8986b04f44e84c3393e604f44c64c31849e27925b6cb6d0a6130be0c48cb4893f127c0c94bb784a62dc22bcc35107c615e2343c09501220bb2231c2a91aa100b600d802d08c631422a2c01d033a051405b42d988c60b5416c42ab8556085a250c6430b2e0edc2a28687094115160cf854496af066c0a281d489c3190c24d850709c1254e5ab87948ed7165c3258df107761b544298689128e3a4c74b80b1168e346c09589530ed610724a9cbb703721b2c4a949478daa0eec1ec84c3088e25bc4a386ce8c1b30bc3068cd8985f079c0f58d048ed71b4436781ff061e21bc3ca858509c912a6254876a985b051c16c44a189421ff24a4c033129130ae3f6894486e73e041b98cb4984f309c2484b818d2e22361298e82815f190c1da82ad034202bc05484a3012222844578b81111a1fb424d863a85c70d1412282e29853170c3734c27856222ba611c03103492e761df8bd48aab11442aa42e38af22e741714c1f924625ba23ac02d08e91bee14786fa855f176415744a38bb2128a4eecc4713b901fe2cb807e8df713bc37d4c1d8daa29822bfc57f0da126d61a3834913692496112841c89530ab42548dd7128a14344924c199776102a60bcb1d1656) (ReplayFast.packedGroup 6 0x3d24080874b1b861b2c6e685b7064a0852008c0f1023204340898dbb18ba2f7401c801101ba01ec3158d87146e08241728904841308246e881191b76044c5ee810d18ba00443158241146d00461048dd102262f7408b8d55021a317408c8dbb0a2e03c406d80d901a62c9437b86f91ede1eec3828011065e0c8465383271b9a0f1c1e48dc51b9e180c2148b290cc610846e4861f097213dc24943c99d4610bc0e7805d0c121fd42ad83c8878f2f74032803901122414622805d020203dc6e78dc31b6a0f1c6c388b1206612cc0d581af1da6352469443c7990617b4259826105760282193cbdd0072157c482805d1b9e14c425988b10142361c15d82bf0bda09846da42ab9b9a09563658dc2818f0c546da4011822e355419782ab002237240638390802303c428b81191b76043462e81171aaa044c5ee82091ba20cbc1908ca70556158c67786f90e9e1c1437b8f390072034c5928437165210a42ad8127148a3dac09680110886361c4e189c720660b0c5c78254818f045c6aa82091ba20cbc0788517023236ec0868c5d02262f741908ca70dfa1d2c37b806501ae031c17c82f51b8636d41938211035606bc694812b1a810c9e08c83251b750c8637e874b0df21c1437b8065164606cc1fb842d0426084420d8d8705760c846da83151fae031c6e442ab9b8e1bf43a586f71e7208246e8811317ba019408b8d55021a317408c8dbb01e20aac27a8c451b921584677909b1ed634a408e85210d9606ac80a8dc285571bdc3e38f6f01ee36d423989b119b610846e28dc9098e1d72104c11317ba043462e803901e20aac1e3890500f60f1c6e384fd064e373408c8dbb05f6044c5ee8065021a317404481171aaa03c437b82090fa6077c69443c7864e0e462af8dcc864f04646dd82fb02262f74032810d18ba00e404481171aaa03c427f81e51f621f4c3828745092e0e4465381b3085a0c9c1084391822e35540f2810d18ba02240898bdd09fe03c408c8dbb05f60aac6e28065117e3dbc2298905078e034c592805b0ac633bc2ad826f1d6e047401a84371b920e4415d8f0088a713545ee42098df21c1437b82ab1b8a04646dd82fb02262f74032810d18ba00e404481171aaa03c410481010fa6370c0f08cef0262114c25c8dc90b0a33340d481ab083611661d28db488a7028404f82bf035635246da420981e20464089810d18ba045c6aa82ab1b8a082437c870501a62c9427e84f91b8e372421b8f0b1ca612cc2378b29194e159428785ff079327d422142098dfe1e0437c87051ede36ec17d8bdd00ca282c6c383f7116240cc1618ca7097206ac0d783331b9234a4104812b117e148427f8dcc878f02245ee80391416125a155c1171aaa0aac197c1e5061307846e682eb8ac233ba155c2ab1b8e13f408c8dbb05f619340898bdd00ca043462e8039011203c47d88705092e044c5ee810d18ba045c6aa81191b76034c51b8a0b0bda017c16a8031078e186216ac46105aa12cc162c46f194d0aae08c8dbb05f6044c5ee810d18ba00e404481171aaa03c40698b25085e157c2b1855b1b9a33bc27f81e5092e09bc505811d1d6e30f2111cbdd1b962c642428ea11b89086e57886c28373192c3b588531be2088c10d86850fda06e2034c159087601a211ec1d9052a1d8a0c9cf810f063d9c1a483bd042e218414a831d07321ecc0c28207125d05be1e08452826b0fc43da866a815b02b422d84e681ab171c5d7402180422d1c1de892f0256035409a821719ba096c12c816f149904d60108b47077a24bc0958135012602c434e823d18d611641758193087e0e9c56d8c7a847b00845a383bd125e04ac09a809301aa218411e8c770d26039c22c803505520aaa11ec86106120ef4010892f168e04ac09a80d50d3a067c2c3823c85573f243ca4021858a008409a869d0b9a27d209ac1350b9a20c46dc8c6b055600d209ac459093d008601083bd0b2e02c40ec82c51b721a742e6832f026a3b8a162c0d50162165c1de864904320f2448c88a51b26139422c84a103b2295c12c8c6b033606741628b2701da3e7466e44a18c920f2445284590b2e13940a2832e87930f24250859718be02c41de86490d3a304444e814503b206740cd8133026a13a42f48a50894303542cb8c5f0792295c0588597077a17b46358c0509d10f2610f80b10b2e192422c8b6c870f34945488a6d078229fa010c0b10b2e19240198031004211645268bab16d90cbe06a8c6b14ad0b164a982eb15b103562cb869d10a5008e0118a8f0afe29f406a89a3058a2ac455f820d147a30dc2eb81851876208a162c9ff01aa268c5588a3d058a1da20ddc595033e154206aca3d070e2afc1e48aa70a4e03542bf8a7d037604ec1978295128e2b1c250889b1571128642887df091628143898978879303542bf8a7d037604ec4a38023151e25fc51e86eb0d5a31b43d8878d121229aa06ac023151e15fc53e81bb027627641988a3d048a0cbc14a8947158e063437586ad10ce0efc3d8878d105a0fe426c836506be081c53581390cfe03545a386a70c510cbe2bf8a7d037604ec4a38a3d065e085c12288a3160229aa197c023147a0f2454784bf065d0f260118625151d0cbe553857f14fa06ec09d8947158e2afc1db83a9075a28f43468351033e21443568a6b15721f7c3c684d909161b6441b41bb8046)) (q (ReplayFast.packedGroup 6 0x446e584b70232036415d82c3057e361c6da87470c3e124c3eb8f6f06521332000c0111b96373427881190002371c0078c5d000e3554087811517ba36ec01c80151b9212dc17287cb063e231a00ac10f17ba00e408a8dbb004a00446e584f1023203c400a852f118e1f945058705108a0aec15f80c6802b04546dd810f17ba00446e584f10232036c25984bb065e37146da84310956187c00a82610ecd005615f82f500d60a7c5f68229002a361c46e81c501ee07ac0f78d29026233ba003c025011201ac0088dcb09e2046407880db03ca028c0038f551f621f8c1848f5b0a5e2f7425984b7097604446e48dc51b76014c1208dce814700940088dcb09e204641938bdd022236ec17c82f51b8636d416287e70fca3d4438280a319b63722051c0111b9603c406c8633065e22c46c382330e8e0e0415d83a50642028a197c4b309761d742188dc4858b04640088dcb01e22c9429784b3096e0b146e4432783ca00446e584f1023203c406d83090fce201c29784b3096e12ec6e48dc50f9e3cb2184c11904c33dbc26a402580d600446e584f1023203c46e883091b7604546aa80251b92109c25b852f0eb21f9c3f282610faa31f2012cdd1061236ec088811500d600941848dbb022a35540f280111b9613c408c80f101b6194c6258dc504c21f9c403852f0b4612cc2b58f2c84c304647a88e88804b2f746aa80890022372c08c80070dee1352007c0011b8e37340088dcb021636ec00782231b92109c0848d55021636ec0838bdd00d600446e58dcd0232193413080251b890986278803f09da12d446387e70fca1d6414887c30faa0bd422a88190a2900966e48427021235540f2810b1b7601ac0088dcb09e2046407880251b6a0714393402580b2372408581070022372c06c8025025e0b5c3a382610bda28b2097cbdd1416152c6c34025884e00446e584f1023240c2007c1091aaa07940858dbb00d600446e584f1023203c400786f70e023dbc3e387eb0e4e04bc29786651b6a1084259875d1ba1003e0848d5503ca042c6dd806b0022372c278811901e22c94012852f0cca12cc6e78dd1058a36d417a8727001e3d4409742c5887e1d72007c10b1b7601ac07880db001e108c7d88dc51eb60164120412f823200446e584f108e500960848d5500d600446e584f102321f9c3f18f51004a21ec0034025821636ec06d8b2505f60bd46e88db50c66009421f84aa804b042c6dd82f51b6a0bec6e8810717ba00441628dca800300446e58dcd09e200040128dc9086e04bc62e810702162f746dd82fb05ea0c9c6e88db50fce1d747b782c58152134418a8dc51416050a097cdcd000200946e480111b9613c409787070e1a3dbc3f583271b7604441628bdc825f373400080251b9210dc069832f17ba04440878dbb1aaa0bec17a8dd11b6a1d7431984b31d9a22c423785931b0e329c097823314110cbe0128dc9019600446e584f1023203c416286f70e02200c3f58b96864306bc69442c582321352012c0111b9613c408c83210fce1f947b787c30faa1c140128dbb021604442298c5c804b04640088dcb164a0be417d82f51b8637446da832f18ba12dc4588d87046600946e281cf00be0d4c5ee810f078e0b146aa4025885601142b5856d0356009469443c781b6034c217803508fa18244fa4353946e1332197c10717ba373c6e881190022372c0e78dc5007e12d40a184250a2a11541488818864304640088dcb01e214bc25b84b518ba37140858dbb05f60c82000c0111b963734278820918ba041c085810917ba36ec0008665064e37446e78dc9039e13b46e2400197ba35540088dcb023203c40004327823200446e580f10a5e12cc193400180ca1f9c3f18f6f000e000403d43279d4a00446e58b250cca374477088de841300446e58dcd09e2046407880890ac633bc03381ef04110c866e881cf1b9d0b965ee803900ca36ec04480111b9613c408c80f101b212dc3e5852f118e0aec15f87e3141636d43ad80631a0234a41d28dc284131f4c38a87e30ad614bc25984b704110aae6dd82238cca374208cc1191b9d08267528dc8823304640088dcb01b608240e786030abe088c5948dcd020e043c48d8c5d1aaa044c3818803134d082608c80111b9603c406d8b251ba213cc1558dcd05ca3714750842f0c162dac2b18cef00ce07bc1048bdd064236ec085811518ba355404485b7065e329c02e89f5064e38646e181ab060e321a197c1b31bb2218a193c0d701b2034c450835307d50c866e88309802219946e542098022372c27980f10222041c0878dbb18ba355417d80891e7a0822172c0111b9612145ee811105ab19946dd42ab8abe04660088dcb01e22c646e38111020e043c03584ef08fe36ec62e8d551b8a373c04482090e061c140218dd105f63ec40038308808704446dd806b0022372c277810f1aaa041c62e808904121c0c0808dc30232043c6aa81e500850906218875d095611846da861f0bda2fb46c3420980a6044c25984b716063722089c46f02ee329a021c053020e3174044810f1aaa04446dd80111b9613bc03580431b9210c40bb816b194e33bc08f81130e0e1c0c7a181010a3a0aaa08cc6cb1b99044e16a83f70bda361a021c0111b9613bc035810718ba00446e584b70112043c6aa81111b7603c41728d87008622c416187030e12) (q (ReplayFast.packedGroup 6 0x3e259845c800f158c58c4001801e31740838bdd00ca042c6dd80251b9a00546aa81e50022372c2db800709e2000408c80f101ae02846da804305760b5c5058c530c621bdc37e8dc30e960e8c10a8d29064a1d6a050c06503ca16dc278855d0e4e1d2c7b782150662314a021c00f18ba041c5ee8065021636ec0128dcd002a35540f280111b9616dc27880010d1a1a3c07880d9164a08fc159883b074234a46e1808b07de343a007c0251b9a00546aa81e50022372c2db84f1023203c4021852f0fd21d2c10980a1194e00546aa800701ae06ac0d7800e808700446e584bb00863712050c0111b9600946e680151aaa16dc278811901e201040d9812f1b8a010c523809e8087001c0088dcb01b612cc25b8f2d1b9100560128dcd0002036c06b80d90b06045462e8dbb002a329c05e873101420aec15f80431b6a34a40f5823f056606c409090a6814302f438380d701b2036c2c18c5d021e2f7401c80070022372c078815f103a02846e28dc909663cb205ec0d701b2036c2c18c5d021e0c245ee401581ae036406d858318ba043c5ee8039022a001c0128dcd00021a3c08c80111b96034c592812d039234a40f58015017a08d4221842101962914131825d0bba17b415d8dc50976057c3e284548197000405e823501ae036406d858318ba02240878bdd007204546dd80111b9600946e684f1023213345a286f905f20bec17a87051b8637446da831307420acc31982bb103a372205ec0d701b2036c2c18c5d0112043c5ee8039022a36ec0088dcb004a3734278811901e2282c6c384cd168a0b0c37c82fb05ea1c146e88db5103a02841978dc8802b04546dd80d701b2036c2c18c5d021e2f7408c80111b96016c02e8a0b1b0e371426682c31f52057a003c02500021a3c0088dcb0ad6001c00a8d290b161af43608593017a31740d781b11aaa329c08781151b76032c02d805d1416361c1788dc5058612ec4d440cb800215ac00380151a5202f462e81b1194e04b43a840bd800215ac00a8d29000e06ac0848d55035a329c0968e1a802b001c0d580111b9600946e684f10002035c09987550346370c1d381f11b6a005462e8107021604245ee8dbb1aaa15742db83ef0e962b8200ac001000e06ac3aa8dc30266035c0d183a71b6a00946e681f10022372c27880f1002a36ec0888bdd00ca0c2477440158002001c0d5813301ae068c1d38db5011a1d546e18303004a37340f880111b9603c418e82bf002a2f740878d550b6e03dc1f78214802b00446e580251b9a13c4000868d0d1e04640788b2500ea019401c8f850c4e3d245058dc90976316c6e240078022372c0128dcd09e2046407880bd18ba044c6aa810f022a2f746dd8015000e371c065856319de074c68e81c51a51074e01c806501121cc47998f6f0e124084266831f0139071608a8dbb021e2f7408c804310d5032e01280071b8e37340f7856319dd00560898d55022a043c05e8c5d004a37340e280cb04120b946e380151b91071607880111b9604640128dcd09e202f462e81131aaa043c5ee81151b76168401c8807100a3dbc38284cd06520272097c4bb148e0112089c0251b9a07940088dcb0b6e03c410980f7804a37340f280111b9616dc2788414817b00446e580251b9a13c407881091aaa16dc0f285a1101a1d34109404380021a3434780d9164a0aec15f8042804b00446e5802509de028e2af8dc6808720ec6da4025800200446e580d70086157c2b08dc719de00945ee88c11d86028a012cdc7023203c4088810f1b7635540f0837b05f60092051d09b190a34a2021cdc301a6036c06c80431aaa223c6dd82f9023203c42af85611b8e33bc0f6837a8087370c08c80f103c6010c5ee81111b760be42af85611b8e0dec67740438022372c2af80a31b8d00963658dd0801f074c6944001800200946e380bd18ba003c0218dc50022372c0888dbb044601ac0088dcb09de12ec07b82548203098429740f7821e35540888dbb0112040438181128087003c0888dbb0022372c0128dc70cca37440218dce801f02f462e80111b9600946e380010232036c06c80d317ba03dc6aa888f001e373c0978233038a3712119cd550022372c277859b023203c42118233099a0a5c120c2410e0d0a5e06980db01b2223c6dd8329108909863f382419ea21442119c0390df21c043e087eb08aa3274297412f9b76361c0978fa9116107162f686a4801f034c06d800101b200946e380bd01ee35544478dbb17ba317408c80111b9612cc25b84bb1b92371421881c51ede0d4c007812e838b12cc00080bd18ba00446e584b71b9212ec6e28431052e34a467c858101a6036c06c80251b8e03dc6aa888f1b7613bc0358b250ac21a44677862f03ce22fc6e840f797ba00440518dca818f34a468b8dc8817b00446e58001004a371c0838bdd02123554051c56104ea33ba012c55f0003036c5928001000e371c6e7855b0179001e0088dcb1b9a149c003400f8bda2d22003c0071b92035c06c80db0022372c2db8d550b06317408a8dbb001e0aec16182bf1b0e36d418a8222801f035c06c80db0022372c2db8d550b0631740878bdd022a36ec2788119108a1c1c7a88f6f06a604bc28884771b8a17dc2f68618800f00446e585b71aaa04546dd80d701b2036c2c18c5d021e2f742788119084e001c6f2881c800f) (ReplayFast.packedGroup 6 0x7e0018d55004a132c6e584b3002a329c0038dc5164602f4694808b0242077c0d680cd0202018c020809700020bcc07782051b860c1c18182f91ba236ec31982d3003e0ad2080c015194e000c6aa80bd1a5206b40ef81210116018c02080250996372c26984b3000e371404b8001164622940ea83b7019a0bcc07782051b860c1c1818dd10c660ada066c47f09de108c035810300921f4c7aa8f250e361efc7a8814108aa0f3c1248a32817b018c02080250996372c0038dc508fe13bc0018d550206025c00081ff01de0bcc2b08cef03c20dea031c0250996372c0038dc508fe13bc0018d55020612cc6e685b70201010601284cb1b96001c6e2847f09de000c6aa810309660054653850b0932373402081e50b6e084c29781ab035a1f8c69484fb15aa33ba012c0cb1b96000c6aa80071b8a005465380250abe15846e38cef09de11fc4d880539d8a218a012c0031aaa032c6e58103000e37146e681e50b6e010410981ab009a2f746c880250ded01060128744800700040018c5d008214042658536808301046e540458ad612c2020c0071b8a009437b8d91007305f45ee4025800e37143e38f390a2200e46e3400382fa02640448015194e00045ee80f3004a06c469480030a1210dc2af85631016373467782f3023e07bc63284ff1ba210a46e7400397ba001c6e28015194e371c48280030dee1f1c79c89b1019a311438f82ea804b2f740798015194e001c6e28049000200a42808025120a403402e40258052005465380071b8a0124236855f09663734012809e800f2c2c0038c5c805f36a403d40299b9603e400a8ca7008200a45ee802f1b9212dc657805d0e0e2c647a180398abe004c6e6402f800e00ba014c02f1b960054653817d1aaa05ac677802901f2010401c402f9b9637143288bdd008a00bc6e340458482011201cc4b710c610d404f402f81f2005465380410abe373400987230e0a011404f8dc50966014c8474029800e3722012c7071e86004e00a8ca70ac602f2003c431002a329c00980070abe158c6e68cef03de1c7c3918ec30e0a1bf426a8bdd00a605f46aa85e708dd004e0098dcb098e032a009c01300722f72009c0f9004a371c2778015194e0104460807b1e661bdc37c87c70e0a11cc009811319de15846e6802f1aaa00a469481eb03623c8c04f886b031e15ac25982bb071a12bc57b845d0cea2f12017c015194e06cc2db802e8053371c01280f9002a329c020807b09de1bdc3e384730026044c67781fb0ac237340358089012e000408c850d01de00a417980631b8504666e38015194e010407c807b0dee01ac0448dd10232370c183806282333fb416a411391823b0c04b8015194e000413a8d970a3a35546e18dcd02b221dc18682aa80732c2c62e80250862371c277805308be12cc00a8ca702fa05ac6aa8cef08de078401c8702804b10c428b8015194e2c640298b0b02fa117c62e8d5502d612cc2378e2519dd001e2af80011b9a001c0b88024800f142400080071d4a15ac08981371b95044e00a8ca7000213c42b18cef04e614ac2db85230226355462e81bf0a35001e28480010966131c2688dcb18ba03e4278811319de05c40034113811200546538001023e07bc632871f05e61c8c405870508de3552012cbdd002a329c01d8d29022612cc26384d11b96001c62e80f919de06c4012809e822700041ae8dcb022334945a7410f83c20054653811f00ce06cc020808f00022c8c43187231e863b0c382871d0e9211bc0a084b309723714029845f151210846e682470dc103de00a8ca70996031c62e87070e0a022407a8f43021e34a407b8563020d043e84d810982d633ba07bc015194e03dc2b0810790c633ba07bcdc700d6005465380011b9a31140f28fb10e3e0bcc67781fb11dd032e28080010a65031e00a8ca70966132c2378c5c817b338467740a19b223f54276402f81e6135401786fd1b9a1d2c2fd405d89aa03cc2e4403f8a2603ba01cc7c71e7211cc0098f6a805f040c01c84d50df21bf4382874b013e32bc1fd84b3018d009621a909a802b00946e2817717ba00fc0b98d5501f605846778139002a01ec37b86f91e721f042ce814f0026049401785dd2072115c25985530a621fcc6e5885f0d522d3a00ac0251b8a000400a890500873a7c6e5402f8c3a373a012c0251b8e05dc5ee802f02e605846aa8cef04ea14c46e5402f804a371c5ee802f1b96010c0b98d548087135c62e84c71b92373c27a84270dc62f740798039096601743e48705013e06ac0d788db1a5100be0128dc702e6355413a816119dd009602e8b2520f210bc22f84b3004a34a40218e19005e0474096812919de02842e5895c8143079c2178b2908fa2d8482d8b5b1b9203b42758dcd213615b43918f290faa065424a838d057223f2021c05d085e117c83c859718be051402e9079085e00d4349805d20f210bc22f8021004a34a4592855f02ee05840b9860d17ba33bc6aa8123008608d471640438dfa1c2407d8065011612cc0008d870476155c06e81cf18ba36ec6e884d716160cf440482f32041009602e9079085e117c3238001164a024c09580350d2600946aa855f02ee37345ee81e5029206ac2cb81c1038631746e986c30072156c23d8d6b08861c3c29c81870b6e372a012c12b037a147a00ac48502ee2f72008c2c317f9))))) (q (q (q (ReplayFast.packedGroup 6 0xba20d8c53b000d06b612784510d55052e627814a8353221439a41a38ec221220cac5270d322cb474c86ef11a906460cd84a30546056c32188af0d8e18e20c7c3470f1e233a0c3c5c3176d05f66b8889882f70cc438c41779db62e2a0b9c24b116905c634d818d116a1ab418e82450f422f54174416b8b8a17520b0c6b1188600320acc881119d053e4e2844b1ddd02b62cb80ac829321f41734141876e2d5a09bc899002904c63258647002904be5278cc8825b34944e3412b95020cb44f741298d36212c1258960824b0d5c4b1412392e6299a090c5c71105047e1228a32823b349451c41198d36138a089c67704a60cb4166869b1d720d940d98a28821f215435e886c82130d6c0a6410782b20b6c6234103831636da03ac3d300e904062e7889c81f7349453c40f78662358a079c9e9174a27b2071cadd019b2d742408b588197149432b844d1c9e1312063c253116903063f88a66817f1fb4392406380c627a205ec3b900e502ce36a8fce81472ef481640a18cce37e4420867104f901ee34e85cd016a20c412c82ad0c2622ea03cc13d08e101d61a8892c80e32174507406b87ae3f32033cbbf1b49018e1268a6880bb0a64531405987660a941ea83ac80a709b400040498d2e3a32009cfff0025010e29f866e8083165c1de80b1047a085a01dc84308cd00e612d8956805f19145c940258d36038a00fcd251559005669287a904be2efc61c40138daa0cf41ef846a800f287457c40039bd639b42fc8e688003001c6e680031b8a00945ee801f0002004c76186fd1b22010a003c55f003d000e00a8ca7004a2f74032801f000e35540018dc9011e00046e781cf1ba213e40178dcb01fe157c2b18dcd19de004c08f81ef0e463d0c6128cc518fe1c1417982fb1b8636d46dd840706720aec169881d18b900be0008e9f003f001c6aa8167004a007a014c3a5173d007e6778dc70006372400a8ca717ba00ec00f802919b5007e00a8ca717ba00ec00f8cef023e000c6e48dc7084e13d403580071aaa023c58c82011ba201046e681ef0a3a17ac391872b04521f543e8849308f2187c47e865518ca03f40798dbb18ba0b4c60d40298f9a1f447618701017e1c7a012c00702fa355200fccef003e031c6e5401f8966000c6e480071aaa000425b84b518ba371402c8469139e0b840d58d29003e03fc01c401f83ce0054653811f1b8e001c6aa80031b92007c3918f431e5231440c882f30ada37340fc85830a26374417d83011b760b4c6da401f83ce005438f8ca6800f007c0128c5d000e01945324007800e007c6e585b70206000c6e484f703ca023c00a8ca7005e3d547d88c0f1eb606ac0d68d290052014c02e4029803e00a46e28dcb0206000c6e4800709ee07940478015194e10bc024805d9fb633ba024c001003e009462e80291b8a016405982bb012204c456a81c7006a23141c683a504523e946da402f805e33bc024856300a7007c6e3805302d62c62029c0031b92109c7a8801f00e2372a024c01f004a31740148dc500b202440038dcb0b6e040c0f2859b0006005465380010e92084c10a81ab035a0c9405984dd1a5236ec16982dd02622b543d582430b1100be179801f000e372c2db810303ca00040178dbb00923d0c3a48b7a809300544318ca6805f0054653811f000e007c6e585b70206079419282150e923d0c28e4029803e009462e80071b9616dc0018dc90142299200fc0531b8a001c0018dc9002a329c00f8c5d097211bc38387051e8601240098dc6803f00a4029800703ca000c6e48015194e00bc6e3801f18a2018c7a1805d120900be01480031b92001c27b81e5011e158c0098cef1d86019c017902080c700a400381e50006372400f8de318a1012601480031b92001c27b81e5011e01ac00f8fb0805f03ec53240298182005465380531b8a01240018dc9005233bc0318bdd0ac6371c482802e80c70424014c0031b920054653886300c62f74087802880c73b0c37e80c1002a329c0298dc50092000403a807b1d3e2412029c00703ca00546538053014633bc4318f431d861d2437e80bd05e6030410883ed1dfe2f740318078817b001c0518cef002a329c08f80031b9213dc0f2808f18ca09bc07d8dbb02f62f72051c0031b92001c27b81e51dfe2f7407d80a31a5207ec6e78563017a371c2b584270352032c6288f510dc5032e049800105e603bc2838dd1060e0c0422c8dc2817b158c6e38eff014634a410380bd0006372477f8bdd01f6019400384f703ca023c7d887d50a6a031e2598530817b04c40fd8093002a000417980ef0a0e374417d8307060236ec6e18db509b60e946a483bb000a1ca2051cbdd01f60054653806500a6000c6e4800709ee0794047856d0efe1324799903520421d14179821107da018e19184db1b7501760b5810680a7005465381ab0366127462e40079b9a157c0038053004a00a458c40539b9a01060008eae8053408c62e4007800e3732012c015194e06cc014401f81ea03ec5328c5c800f157c6e380031b920054653856119b6014c6774003800600941c84003803e31740018d55002a329c0d98029000e371402480cb096603dc5ee890500b900960018d55003e317400a8ca7036600a4280800100261c8c38280c70a65007e01284cb1b96000c6aa80411b9a007c6e380130e5620344d340418146) (ReplayFast.packedGroup 6 0x25c06f80e11b7e2f0c31e8b3116c6198c5b4862112f6260c4a5840b121625542b3897082572d9456e80751b5e416c2428b58808304e402040c98a623922062c64d048501d66928a1f0d3601d4540884f0dde0314549812d02f62a62062c155132e01d4540869b1266032453886ad0f721ddc352802113de04ac66783cb077e081c062813904e60da2062c3b70b2e076c0ea8fdf0132066c43a82cd052a09146a880c4819305544cb86a5004203244f740898d3602220aac07515021a6c37587b102aa2a6203aca1f0362265c54a813d15d6119c3f88a710eca01d452a40c982e604b203ac07513de287c5a6829506fe04b2044c873041101d650f81b1132e1a6c356878d00ea29c46478a9480eb06c450f869b0d5a1e341dc86a50daa30041ec869d040a29541a88b911126396c04481bf0316032403a4205943e06c44cb8cb7152906c635281b114e22a6450f869b040a2a742bb8a5502ee1c445494205836229c454c861f027600845a7821d042a1fe436a83d90da21b3c2cd864d040908760d8829d14e1085630f81b114e22a5c5c6880f0a7e2a520d8ca99143e24cc09682150d4a00843248a93048622d43268245036108560b989ee8403349455741bf876a111c5f8419187c6318a0aac70b0259054e1ab885a8297165c321819b01260edc0c882b1074e0acc01a40bf876e024405280ab0402066c0cb80be820f047470f80fa811719042e6869d11460ac41db8be103360d442618de107c6165c63688e1011603bc0538bab056630b414b40e9807e02ca065cacb173102064db89db02ee273202ec05d14d900fe36a83d90fc2089411083d91bba0ecc36a896f0d9e03a401f4067976a382a026c6051125000e00182250daa1964367840307fe0f646f6826b0ba60f7408385a480073494001814b02a6019c15d80030296054c16183d907b633ec143821d1a4a008c36a83ed1696085400080bd04da0a7c4e689d7136a400412281550ea602640df804d01960202161c21d1a4a1b5420c8b4b00ce02f400d8920843b34941dc806784be019a0a9c0030c2d052e2018fa7081e100c1c4821d044a052c3f640038a6217343208d250daa008c5a7861b10f217bc0a9843917fe000a15fc61b0be10ae60eb8eeb03b50ade45682b58da2144c36742b388662eb2155c4d91d96290214fca0f04da26ca0e5c1cb0046048c1368a49041a264214bc3b7184d09f66928a8484f3308434082ca80c325940304275830a2f9a139c24b025907161df8cd71261069e0d38a2f04e628bc49c86ad0f1a0714427876511460a5413a41c584f228ba0d3c1a7150a007c4cd89390465069e49c82bb109e1d940e2827d034b1b541d9896f11da0f6414e813b01d216d40d28ba1034d09f651782bb161209d61bf89d0838b0714517827504f329d455d89d084eb28bc2bb827394be00944e841c58f1a0712137c98d131e264c4d287731315021e04387ac83e7021c0f94263810e3c92130c087122d0976043902084ab021c7d8424d810e1b72124c08704f1091e0438778837f0b4c0df41ad88a2093c0d6867f0d02178c417855484871a6c49442418a4e08420d9c87d036504be29388f3109e08243268765048a04ba0bbc84b02ee082211fc3491791026e04d8966847b349454b423b866e248a102c811107e08142de42118dd63bb441f8205840e0844335417587b208140ba404180821bd4350423593f224aa119c20d145101460e98050810329140008e0d05ee383460380fd06661df404042298816093c5624223986a26ca10ac02314d226dc5078683148507865cc8b2d18c21f7441b41a7834e069400e81e0842720f462a4211863a02ca104c52703ea11047118bf71bf108161ec83bb0daa12a415686d1128a02941d681ff0fd907ee6fb82e30ed106e609c8040811f20fc0bd408d944e263c04d89de8117190c24d84e10c6d021e692808681132f842bd8b78810f021c48e8089112a023442887410115023634d88e681171cb44b4408991ce02244ac869b1d16022c04786e91299022604488fb011a2544486408d91ce1a6c843876e8113239c4b4808911921a6c047808d0372260447a8975004226e449f41b9837224341a38775037625d44ac8385072e1a8c70a853f129906e6043891d0d36022c1e090bc8113021c48e8089011a07ec0dc8788840325b41568359075a0f9c05f41b98eca21d2043c0870116023c04481b912b2253437487fb10023b6c3a18201121a0ecc12b88e711f61e9444a82210dda22cc5ed88c9066e0cd460f4201811e022c0dc8959129a1ba440087a10ede239a0fdcbdb116506e6045808912d2239c14e890d0ede1e7c3a081b9112a1e944a641b991ce0a74486876f0f3a20cc3ee8765011202342ca81fb12ea19e439088c9130206e43ab893e83f70eec36a869d058e3f1a0f8c66714a616e20f5c59310a50306060811c80b32664541820d154500ae436805908e9006e00d802a83cf06dc36a896f07b216ac2da85b3189e03a44568923044a02ca0f0c8af18460eb20e9cfb905e100ae0158db903a5077e01a88a11ae9074e35e826314ed073e44781d6839726fc4c5820d13a907263568c210f1a0d241b289bb049627aa0e2c9390d59070e231813a8383307445b80070cba248a0dfc1cb083d00fe0fc803e82bf14140af41bd84621e6a0d9ccff110e)) (q (ReplayFast.packedGroup 6 0x1ec441f8edb0eee04ac53d81a1052a0ab41d283a713fa05341e588f310ea0a5c103864d0132051c5f141a1876e28ec5a98bdf14d21364122815b13fa333c47983bf11aa19341d486b1165d056e05f81a082571bac41f88671ece21443ef85270c3e22d44de8aeb196a011c17f88d50d6204ac0bd8b5e82570a5416088f30982193435f403d807a2a3451d8b530dd61ec40958a7b069206e2095cb530dd61ec44bb83b7033606f44fe83cb199e081c1df8c2d052e056c15785490256128a0deca3b023206f2014c029048a3b2c3c1878b0fee1fcc02141bd8af229a201eca8d157a28ec5a989a1177208cc4fe8aaf037a00f43f085ab0a8e1acc2c581850bad00f64d08a3b155e04f4009803d0af2056453441bd93422a3455e8b5312bd06e661088eb02720914350801483631a6c37941a983522bdc4f241af9d963e0412281b8801f003c159414b801e052a0d4c00f13cd064e00781ea8317003c11a4109801e0422081c00f020502f600780bc80e7003c0394181801e304a0bfc00f1441059e007843e82bf003c208415d801e261a0a6c00f0299050e00788528257003c41d4127801e1eba08bc00f0545043600783548217003c1d840ff801e049a07ec00f117903c600788ba81cb003c5cd40e3801e146206ec00f1bdd033600789f48187003c4454087801e3a42032c00f0865017e0078ec680b7003c3614041801e1a4201ec9a1177228ec6448a7a806f164c009cd25002500ce38282548027274c224801315421bac41f8033150e08f436a839f156900ce1988d63047900b61c58732805301040c94013847a2ad42948aab0892004c2ef8ab700421c444fb8a87199e23cc5128fd68027349455a8d25002600a422486ea8053204411e8529005216fc4c44029907e14a43de4013950e349411e8013112619342248e051569004e6928a3514c62674555813d0fe1004604c8874801f003c0c08dac801f003c34e802900221a7400980e3005a18745b2402d80ea1a7430e8da28053187459f40279a4a088a009c69d01e2004c34e80270c3a2caa013c029002600cc01b803d0bee004434e8d9f1e561bdc63780270c3a2d9401681431b122d6201bc5f7002600445668b1116361bec3328b17163a180c58f4033806600dc566828f162100de14880e48067003c5688b13051a2c82014c011001e1a7430b8b3f16ca19940958b6880270044007869d0d761adc13380130c2e368456e8b3f16ca00cc0148b1d05d20a445df89ad1356199434f4029801e1a7435d86b7046200a2019c69d0576097c0078b3f163a0af4598402780221a7430e8dae80271a7400980110c3a009a009c0130022181c3078b650cca2da2013cdaf00e9004e2fb8011001e1aec35b8b3f167a2b44303860501fe2ce45a084830066004c573803705d233fc599802706f22cd4579830703da021c372805b166d00de0078011167e181c59c8b3d00662c4c34e81548027003c59f8b3d00662c4c34e86bb0d6e02640094033801e1a740198e1d037a097c59b803715ce0aec0af405b9b362cea019c05f1c3900b658e800f0d3a1aec35b801385e20552008c07500b6004c00786b90d3a1adc06180e300ca187459f8b1d052203f401e8011019a2d641158237006600b406e85f70a06003c59f86f70df23cac3828d9f11622cac57683170c1e04346d38b6901de2d8c17d81dd0b5100ce281800f167e157c23e8b290ac62d9c0198b630e7a2dd427b81f3165500460078b3f05221a7422e84d70966004457640f18c3a2b72061c1670185016e02d80e39b562b7202dc05b1b562d2c0078b3f16a20be434e86bb0d5e05fc20e8b0f002a0fbc15d8a308187045c3bd85390a060db202dc0130d3a187458e401380b6004a014c96304bd004e03a8dab01c636b46d5800f0d3a1aec35786b70a062b7459f806501fa097c4a482bb08fa17dc2af856316ce2bec0f780130c1e2cac14780c309ee2d8c6d382ed03a6073420b80290da1030e17b8249048e0d9c1f6838a802707bc0078b3f01fa019435c86850d761abc35b8b690c220bec27f801304ba086c761871e80b7017c007869d0d761adc12f894907fa119426b81d2809b24f44db401380b63872007c01302ae0134009800f0d123eb41c1404d8026003c061804d0026003c1c48b4a8027003c46180c300260cd419b86af1799004e007869d04be34945df8b150802104c34e825f177e2c147ee800f1186030c18e86b90d761abc7d387e10026196408581a515c60ae40fe826f035e2bf2007c0f10d3a003c0d48d25141e26dc13b8a68801f03c40c58c490d6e1aec54d8fc9061a3bec26d902d02ba003a0d4c0f103161adc35d838b01861abc5a186d1192240b40ae800106d6158457a418b87161a7412f8b1502ab34945df40f18d1203c4186830b18c503c67ce83670186136c1a0902d099e03c400780751b562c3c5b28daf1696183c1ba837916d22d4457d84f3060e0982007c69d002a0aec03a861d16ca2bb456e84851b462d6460b800f17f9030e34e8617018504b608a82268187030c5a584010d5e35840618d2502aa2d2c200812d0d5e0ada0aac69d18f1030e09686af18923f247078b4b02ae2bec0d48b0f02aa0c3c06184cf025505561b386af16d21b3c366831906ea21bc4918b2b16ca03c418284f304c104b635c869d0d0a1a2435d86b7012a) (q (ReplayFast.packedGroup 6 0x349446542a39a4a2ec214bcd25089d0a466928b08851f34943d4428d9a4a1a520b1cd2502c50a1e6928e26850b349446842759a4a2502139cd2511d109be69288e484db349447c42619a4a224212ecd25112d0956692896a849b34944a742499a4a29ba123cd25151509066928a9e847b349452d42379a4a27c211acd25144d08ce6928a8284633494551422b9a4a262a114cd251331089e692899e844b34944c642239a4a2852110cd25142108766928a0e8437349451742159a4a2922108cd2514bd081669289d4840334944f941fd9a4a27ea0f9cd2513d907be6928a6683db349453941eb9a4a27aa0eecd251485074e6928a7483a3349448741cd9a4a27a20e1cd25132906fe6928992837b34944dd41bb9a4a27320dacd2513bd069669289ae82bf34944c741579a4a26ca0a0cd25137d031e69289b6818b34944c8409b9a4a2742041cd251335018642588671db63d9c0d740299a4a0184548808314fe069469280611522020c53f802903cd020e692802908162acc1a48df713490186692840b00c2026c1f18351018a3dfc0c28029134a2b041068ab306221d043db8082818b349401489a51582102c34d82331401026e6928ac11a4a102c01489a514da2acc65b87850f62020e38589da80c334945608d2514fe102c01489a5041a2acc64786690c021e1400981850f6214b42d5890307e500a6692809b1522102c0418a7f069206d4475838700c200a204dcd2513b634940628ac101362aa436a840b010629fc4c188b504860914114864d0c922be4367853b14310316692808302ad026e69286d5010629fc205871101ba00440638a0081073494041810d15522b04293840b0d36026c54883d912de1b3c2cd864d0421026e692840b0d362b04375883f0f62020c0868aa90a4e235456b40839a4a2b0409d840b0d36260c36a8083152201840108a6d15521bac1a385270f6230844758139048a026c103900713b5026e359800d028202640558e3f0d261b6a041cd2500223494205827713b50186041801300c2026a041cd250816254453f81bb077e020c6928ac10816008455485ab018a1b4a04dcd2502be008455483bd057629fc0dd83c31582177420583490d36149c4758aeb0dd6011c09c883f013606f44de8b5f01ef03dc03a41bd90a21f7c1de818503b205a404c82070e5e15b4663415f9a4a055e53f840b010728040b989da80c334944a88013076e2f840c2835109860f8c4c1813b03862acc03b859b02ae0e3c63186d10da619840af86b30106087c02b806083770e3420581b59a4a29fc34d8ccf1dce06d43568a01040e3d9c3c683bd02e21af41b940c99a4a2d3c06441b990d2004a0c0c3510081021667f8285050e3542028d023010a0142072c0410f4e033c5c183b5019e0ab407240a38c8a0ba405182ee82bb051c526414f8776165c0ae414d8302004a095c487022f16240094043864a330201ec24d0ecd00ae2258074805308a44ed401180522a9455e803d14762a345578011134204f40a7807480232abc0148aa5157a00ac009804314f600440dc8ac4808700f40148aa5155e28ec546802b00262cb43778b53157a21443ef853f00860ef42938aeb0272026c0e6812b030a1dc40b4409b8d7a1acc46a81708087010c4d081170375010e51d8029154a2af401e8a8d13fa2f1c04d4029805200ac0a6402996a6004c014814d022e212c43387ef0fee010c100414d934228ec557813d04f1042e5258bd28053004c01e8a3b14f600a44d08bb90cd22aba014ca7b002600f451d8a8d029a00a4557403d821606ec01e810b837a0a7436a81bd002625dc0ba83b914762d4c42588671db61fdc557853f101e222412b810b14d232dc4d041bd957a28ec53d8349037a00ac4d08df7155d06f653d81bd134228ec5a9884b1db6323c55741bd802629ec51d86d516a625dc06e8aa50a4e214423386ad0fbe1ffc41987a1037a2b1462088890046130404c8265155e06fc5dd859b030a01bc45b82251aa60a5442a41bd94f628ec4bb8645116a091429d81c080570b7c0158a8d14762d4c2ca8977113616ac2968a7b030a0d240de81d1184222d44de83bf078204e412282950fc21b4c534881b11b2284a0e8c3491d3222d40da86ad1dce3d9c3c6820707260dcc15e83bd13f900ae0e8802b0299074601583bb0b2a25dc0de8a7b033e04ec5b981530442151402a8034837706f453d402b805616540a1402b8b2a28ec5a98aa50a8e074453d819f12761ff40dd802b117107462ca88670d5a3d9c3c68221157a0eec36a824315d20dca0e6caa50ad62b144448c0b04ea13020dfcaaf16a62ea20deca3b18e222d20dcc59f00e906d634d88668343166c604414d93fa28ec5a9814d1342045c53d834910963b6c5fc89d6829b28ec5578b53035604f40a68bb9007a1b5453d85bb08ce219c00988331ece0a642d58ac516fa01ba0a6caaf147604f45a986ad0e8606d40c281498b760f140094117802204ea01eca3b13fa062c534802513ad004601e801113f900f64bb8385017e15e42548023029229a41c5805313ad00465a980110daa25bc1ec8abd0d9e045c2cd864d04822a92008ca8d076e28ec5a9803d17c229a437586ad199e1fc43d88777077e04e41e583ad040e0a5400881d0807b2a3455e8a3b16a625dc0c2803d154a149c375884b0d5a) (ReplayFast.packedGroup 6 0x5d41c580011bea31d417e822f16aa0144603403f80ce0b1a009c1b900260abc0ef403984ee081200cc07704810016324800500be0a1401c896e800b0edc04780210eea025c01c803f009a00141a88b7911462bfc26182950032008c378866100ca323440d40198c9a1a6c61f8028800b0e2c02683b7012e00e401f8649011e1dd4014800501b603ac62482e905e20a5405580530032008a033c233066206ea029c0210de219848478d7680331a6c06a4005809a0edc3248019000a0bc200cc649012e00e402680530eea008418483b7007e029429b80ef032e04441908e3c800b0edc324804d012e00e402989010eea0084184808f00520c747fc8005003201ac1df806680d71a6c163818d091619ec123406780421b44369816115be05fc3784019800a00641db809700720e841d389c90da1014e1db8ceb07ca0ba418786d2809b025c1db80210eea00a4047805301da33ac1f083090099014e12d8259076e025c01c803f011e1dd4014802100ce036c18480530b9601341a88126809b09141c5804d127a08f410a81ef0a4e122c1988e3d1ff23822029c259048a1dd4014808f00460a0c069838b009a014c10a864f0361019e12c8245076e025c01c803f00421dd4014808f00ce008c14180d30716013403580530479034e1a8819080cf019c1a88aff09861982033c341048a0e2c02682810a6204447a3806680d70484011403f8c92034c06f868712de0d0201cc0390882166c047869b0eea00a4010803f174e090201fc48b192e388c00f40398eea0edc01c86d507b203a401f8ddb056a1b3c4568adf00d61bc201cc77500520bb424580210072026408884c10fba0b7201cc2ed0eea0084192803903b10bb6010808f0d3608cc0dd8111122500e62e883b70c922a6c1c582ed06a22f84378819b00710bb61c7838a83b314c44884097811e1dd40148021076e067c1428c3b0636025c16c82ed0d921b146ed83ad07560a54152868f068a1a340778305014a121c5bb8cf903b235dc0738139004609141b185c71709025e142819f076e0c1c0dc8013012e1a2c21e833882431a6c327873902410ce632481df18d621642f94307833e0a1418342cf848e3154119406b87ae07fc03582cf0759038607580db01c20e6a199cc6b18050cbe1dc875285b70b6c1b0432b818a30bc0ee4329907200a2193c02b1731009e013822a864b142c184432384360804125809a864339142b68d38863f0b6c1af43158a0201b2179c15f03c30bcc0da415f82be07841898315109e1bbc11a811d05ae0e7218cc023141a055a18bce5b043a1b5413580230daa023c11086d1077e0dbc0ab4315811e08840af81890daa0c4c11a88670fee0c2c10d80bd18310c4e047822102be219c3fb83110daa050c01b821b031233cc2cd8e5b0da208741df90bc8623057c0f0c6eb0f620474111820d03c10c3610982d700250c2e2b58598861315ac25640138b16004a183c58d00250c162c780128607164400942fb894a004a0ccc19900250be6253801285ef15f400942ed8b62004a16cc5af0025067e0cf8012855f1534009429d8a9e004a142c5950025084e2a3801280370ee400d40ad8c8e02b20c9c6971465047e16c845c81931a2c606407b9b7201ea047c08f023a03240c982230436047c0af820d1a7e1ec40f0d00702ad047e44d80c9823a032408f80758a5201d208fc15f1272047446681e70445032610d808f023e004c29f8029004200444108074811f047c0478011019208d401480130916086c15781e08193084c3268ca3044604740478b53019208d211dc85702bd084e11a811d023e00a40478011042615cc41a87df055e20da109c235023a023c5a9811f0052122c009829d0446032642b889b02bd02ce1068cc6811f0474059864d046a086c69f8ca30446023c0ab40b3846a084c08e82f7004609cc064803f12de0f7411d80b2819308d429382f70046055c2e58649023e00a41da82850cd620fc42487db0f720be444d801309163a14502872f052a110404c88a31a060bb41c58075019214c4301830f099e103217cc2230e16057a17bc23502ae047c014864f0b8e0bdc10e827f02390bde32783b517be0a5462c82138426047208fc939023e09cc0ba8579043a0e14011884b0ebe0bd405a824502ae0a1473842f580460bd4008411f84e60e14011807b015e00445a9811e85eb0abc42642998532004a179c11d00ea14a41798223065a24e458642f380ea047436a8939073d0bbe194815685d724e449842e7907e27840ab412d8cb2328a05cc8a902be0234111820d017204b419f8c56805b14c4088828f0059030606082bd02390b9634d86eb0f620a1c385802685c7092c10242df85be08ca170c7f10479016611a8231045208cc02c810a85bf08c411486df18750b7649c884e85b70d241a381dc847f08fc0d242d78b56004a155c2ab04690b560aa8b70858f3a6411942c5923e020a092c3b502490b0e3cc87851d9624dc70f42c188a2026a0cec19d00250af66928d8c80233494008404d9a4a013202ecd2500b9072e69281ca853f349414f40819a4a02020d3cd25034d0236692808c83c334940f040719a4a01c202ccd2500b1072669281c88183349406040639a4a018a079cd2501e5048e69281228573349442e40239a4a008a15bcd2506550ace6928c32855f)))) (q (q (ReplayFast.packedGroup 6 0x6fc09e81d280c7173407288f70169016e3598dff05ee1b443aa804080af089c044822880a717340514051803e0224120404b92721ab43dc884f0dde1acc029804b04fa007c04d88d51f05012e142805100a624e40258203048e244c1024053850a24e443387f7009601440298377096a2e9a02aca170239014e293801e80a31af400485970d821acc11a81ed046601440b883bf0d9e19340d881ba80a3165c11a86bd001207b4027c2b71169012e2cd86bd0012165c36086b30da224e41df804b046a07b41198ccf02e208da025c6b30b361b441df82850096012435e80090d82074c10d817104f9012e583804980562e9a022c4511099004e02a8005027604b400289f9010a008c0aa825f0022004c30b8d8f030e0a7a01fcc29004500b6320800880270014004807d046e04ec320801102c606d434d86bd0d620804228837d08e204e453083b713ba026471f4009807e0024002802d0026008c00885c305a9004e002802d057d002602780e9000a0edc09d8053052a00242438051005a24e4009884f0dd6219c37787b100b60eac1df80450c9a1b1c0438057009201ac02580691262012e02581b4808b008c44c863700221704032806d00ce064c0318c29008a06d2036c1f3030e088a02dc939076e21443ff80050276014c15884c3178600242438051030a0d0c2b8859b0da61b4432d87ed0d66016c053814b1b26139c00780ad1592047a035c1fd1262091a02dc00512720144029813b05620d0c42887ff030a15c42cd86d30c9a213c377805b03e601a64f0814080b7001449c893100b501260e6804903dd014e0048487000a01440168023076e24e4009813b01a218f431d873f07520ebc00885c10d8e0efc0c28065021a213c375885110ce1bbc3d887ff05ea01a42b8404f800a0cec1db800507b2328c4b7855901850026027800500a200b41db8939002604ec30f8e8d109e1bac356885110ce166c37787b10f1a1ffc4b78575030a054c1d683af077e0a241a2868d001218e432d86c7010e01b402981b5023a088c11a812f05e9014e01180530022170c03280699852019c10a405388622fba027c00500a224e409d8e8d10a2166c3ff896f0aea061402780530bb218dc32680551e022f5c0888df880ab001400a40539272001402883b71d1a166c42887ff0aea06140278ceb012a04ec029868d0742228431b86d10cb61acc453805480a724e40028051076e3a342cd88510ffe15d40c2804f12de1bac3d8884f0dde219c0168023002604ec1d583bf00a6021c36388990c6e00442e0806500ce0854373822280cf0044011819300ce018c37381b480cf32042db8e7880cb07f40c3811c80a70edc0028051127221443ff8575030a0eac746859b009e25bc09d80530d661b343268939109e1bbc02d82eb059d016e0b18df880af219c011801105ea30a40e68063091a0852029c05b0d8e04da027c02d000a0edc09d82b119d6025436b86350da61b341f383a10d66059c02b806d062a038402981f7009e21640fa861704d1015e24d80ef014e229c0eb40539d7e033405b40518a7e2c1a016c005027604b400a8005027635e41588659079a04b40098d77005a10dc09d85d301c2256c1db859701e2116c48c81f5159231ca026c0751cf1012e0bb823680930854097823c808b008c351832d04de00445a98e15109a064c0248bd912620d3c1a68425009613e4107820b0ca6098a009c00507c6004c09d8927076e0e3a009c3b7127200144fc801300b62f840cf88a319d60a540c2813b0b361b14022808b002201dc100827d04360cb4446404587c6032403b81810402086c2e68a230021004e00283b717c2067c0c286b316f2166c03b8b06800b013400983b717c206140cf88a3052a0014029864d15fe166c02b401380260016026800502d60042009c01307b20efc002804d011e006401fc19f050a0c32018c09113c500660088697007e1a5c425881700320a8c72e401989161a5c13b82c11c45004e009896f01d20cd419b8ddb1245004e0268019052a0a94154801305a600c4022859b00a206140cf805780ee19cc1204051876e00640098ddb052a0a9416982a9006201140028011009a1714047869700a22ecc2458c310375014614282d9039d011602886d28063376c0028011009a00c45f586d2806303740188935001a066c438815c80630454034401380320aa41528ddb009a187c032864b01622184009804500ce16cc0188922808b165c058864b0552376c1db893500ae0e9c0078490806310ec03f8d9300620112033cacf054a376c36982191155004e2cb864b05520a946ed83b7033e0eac49a81f706b201fc034801280cb006415282951bb60134047800500220edc02886d30d9e248c16b86b1014a0bc4122893d11ea122c11e4051800a004402685c500320a54326805080a700140088a1b0099014634b837080330014008804d0b8a0edc1d683a9030a067c0288cdd00321ac409240198da21b3c2cd864d088a0062028c3b7075a067c0c28005002201342e2808f00a21ac432586d10d9e166c3268445047a123c0dd40519aa23b541db83a90d1a1a3c1d68005009a01441c5902d1202133c7ce80e3001a37a40c140518c3e0c3c369838b1afe008c30b84df1ca61cda026c00505760edc0d580290c8a0e140ad8579055a02fc0d9861710fe) (q (ReplayFast.packedGroup 6 0x219c7b3845d052e399c7118615090e15bc5ce863e803b00c402f8039000204741a4869b005e00a411880410046193c2e3801f003a122c29f8a0700b6166c72d81ee803b192408e86d50052053416b82bd1cb600740f7404180be00c41dc825500020e3408e8039180208c400f82570c921b54017802904ca14c4088802b02360af4142848b061206a47324039800204740178029002216b41024031823a091c23386ef046203dc102402f823a00bc01c8010805f0474018800115d604e402b825500be1734020802f00c601c402c40638002047415e8aea80af0474018805f00ae017c0188001048e047434d88671ece2bac09c88b5048a018c01186450d6a05c41df820500020d2466181b1002219342e680e7113234543694063800204741a4838d0c8a19646be8295054e041c1cc8815077e06140db8227124e1b3c025816903f235742c1816080af06dc02b807280631b5402f864500020e3401886591ad20f340848cf68063017c08e86d5017a006c00183b90c8a00040e08c1d01b2035c19b841d077e0f6c01181ef0d460814091836f031e1e4415e80310585017e08e81fd05c622d4000404582e6050200ac0670469000600080130029006601280c4802b00040f680150a4e03ea00ac22103d606f434d8c688003000400a81ed04421a6c00c8249011603ea00cc001002a07b401480fb0032011401185c70c9e05e40ee827f037901160008029002a07b400c80fb03a61b5413283dd0a4e0ee402283b90daa0c6c14282c9012901160de82210022114412781ad0516179409c82850132277200cc2210d36214435687f30f1a074c032802b11ad005600c8014803b20941024019800a079a00ac005011e1a6c0148019109e1bbc00a801d057a024417282870a4e0b5c57f864d051a19aa00ec3b517be0a541f1808f04f6193416b86d2802b0014047869b00321ab43c6801d01820054243804500be1fc442b821480bf233c0624045800a023c34d82e51c4600ac0414015800a0304047869b0d5a1e344288741002a0b9414382b901060b5c49e82450426045c18183b50d7a1acc0ca86d1063a0e941744015800a023c1da8045002a070c10a834704260b5c1b181170606091435986d10d7a06141d28b870f49005646780c511c6084c16b8014808b233c1084019811e1a6c00280290032122c04882df00390066002808f0d36213c419830b076a0064008831b00c6007402f804480c70ed45fa8c3a80bf193436386231d0a19f414a8ba318150116002808f0d3601142cd86d3077e012400f82c504f9011642887ff06ee030413e80b3010500662ee8b6f11ea193414a8019077e0ea41d686d306b207fc689401d81220b82000c0010c8a0024047838500461a6c2bc884f0d5a207c3c6806300222dfc0dd80230b86023c34d884f0182149c00e40018c8a00040f6808d03a6017c07d8045061502560158270808b088434d86451096011476d8011041209140bc831e811b03ec110869b03da0924045c527122606f2022c451008a388c38b8022803b207c37785e10f0e19b2000c645003a022c0048579076a0e1415681b30c2e02341c58001039635bc43289c0811b19140ba801b00bd022e008822100a709dc0de401d80a607b411080fb0a4e1a6c00e82f9113219346fc401d80a603ec0f68527037a36e42e6864501160f3444c80230c9a0ccc00e829d01fa02840ee408b80a6088434d80fb03da36e42e6808b003a0a7407e817703b9022e24381ed0a4e06f46dc8c6b03ea110425e87df108e05ec62a82490c9a1b5467b40539b7217340294087830a0c3202cc3bd00b100be17d802e80e3087c10c88a717d2227a02cc1691c5e076c0ce819917d202ac44c85db05f200d2013c037028500560c2830280270054009813a802b021c0388351011602341f181a7051e318c1338015050e009c15e824b00ea0a4c0d18e78802b00542388441005601642fa824506d102360c58071810e01c434d808d05663ae4467408d868e069c6fb8025045501c6043808d042a07bc062820d039a01c4085408d811a021c04a8097040205640e6409782521fc4063409585ae25ba048c241027a08a2046c08700e20acc01280268117021c15982790401021e04281b51272328c32686eb05cd021649c831080ff01d40fe4077839a01b612580c680d71b54366865f116d01a617781b4805b0c9c10d4013805a004a033c23b0445016e2e388291be5015e02080110096007c15e82a308e101060258041038608cc11182470d361ab410480510f1a07cc03188730491014642782090fba09145e88bc1020901060258041046a047402a8051017606d404680b9065a2b9409740519272057a020c5cd00961b04359805100b6019c02081bf00ae0312033c0fb03de015e5bc8be102062f7a020c05b0096010402886c1041a019c02b820103d607345f285d680af1acc19683cb00ae1edc2cd8e0080cf058c2938241027a016202dc04b0082016c35980670d9a1b4432683bf02ca0cb40fe85fd0401019e02588fe80b71a6c11381770451015e36686d10c9a0efc09a40518692012c0284041809601041a4805180ae37dc02840418b9a36e4025830b0082014e6de80b5019e0be4635404180960c2c2e686c10d6606fc07d805b041a084c16b80410d9a1b441818345077e18cc1fa805280cb) (ReplayFast.packedGroup 6 0x110469f83690f6209140fa8011022609dc01781fb03790076000800f01060074198809a803b1a6c6f3801e801f0004042400b800224e4179893900521ab43c680030016170433e867f0b8a0044323800f01960d7a005c00b001f0004041893900121bac3d8809b0e16007a005c029001e14f4340853f0a82150c6108003006e000449c884f106604f409f826111d6002c16b838d0026045c15d848712f2188c180801c801f003c165401d845a00f47d2400f800204f449c80090dd6089c41f828d00ea19b2004c0010446070c13e80090d0237da004c0010446070c4c2827c8003000c002800106ce06ac00482210492003c01080530021003e0e9893903d60cb411084b30dd6333c3d883cb005a00360f1884f0eca0da474182cd027e0bfc07a809f07a21e8c381400982620004025800904460784058893910ce3d9c37587b104e600341228861042e1a8418e8295028a051c1f883f9077e081c49a818507320d140078c63047200d2006c021001a110445285171272244c0ab400d9d7a0042004c8b512720184004800d0d6a24e400e81c5199d007649c86eb0f62003435a8061034a0a3c7c183bf19ae00ea006c9390dd61ec4030804b004a00740fe893900fe1bac41f8fd7001a19ac2cd82a11d3100765758139048a094c1e58011040e07540ed8185137a054414a8029003a0342012c93900c2002602281f2800b01f4004400180020014009400180060094000803304fa08441e0816f04020cb43cb8bcb052a0a440088cc90c9a0592019c0010006009434d88670d5a3d9c3c68033007206bc0f940398066009402280008067000434d8025109e1d944338f670dd61ec401c8033007e01240e6829b00da39ca01fc0030042010400840338a7e000434d86ad0f1a213c3b288671ece1bac41f80030966012c0d5803f04da010c14a89bd1c3e06140f483c3008e01340e6832d04a218b473c893101f2027c2798032809b1a6c356878d10ce3d9c0d78002808f0b44739813913960732021c003116a091410b8076807f000c01486430d361ab43c688671ece1bac3d883c1127a297473b88cf0086333c023829516be35e401f403980021a6c01286ad0f1a219c7b38003007201741e090bd127a39dc4678e991dce13247cf8bec80730094000869b10ce3d9c375883f0f62000c01c8011004201240f7804d0399012652e8ad3034900e600080250d36012c0208039065a0a6c5c04041800209dc001816f018d00e60e680f3010e42f2012c0010492077401c81eb004a06f201cc1190005000601c82210072002403e80008073088c10e83c11272219c85e8f67030a39dc14a8039000624d466e8207128500e6111821d12720f0466781b48063092c115402f802607aa016c24b037900ae765806506c9007626881f480171a6c00d8003006e0b5c109830d022e06140e3856916520074843800a803b01940df80fb049201d439d400b85ae000c01b8213022e121c1868185053200a40058cb50d620efc369864d0c0603fc5b78133002204042f8401b8006024c12e824d027a0522005c2d7061a1f6436840038056002c1dc89390daa0004016884b10ce3b6c7b3801d017a000c00d81c1066e10741df8ecb1c3e091414a832e803b00b4018801104ee06ec04d8029003a149c0008939005d00c649c8001005a219c7b38d810f220d2400583b90daa192401c827504ae08f402080290382173419b892502da06ec1df86590061010601c800b077209d4000802d04ae08f4324893910963b6c6c08827071a187c0dd82ab141a091401181a90de100e6324800b180224e4000802d10ce3d9c3fb80390c9a3e9c57c83bf0b360b5c70f830b052a21546648007005220e41264039803a149c49c8df8805b24e411a801d034200b2018c36f004500b649c800110ce3d9c4258793109e20ac0af827300161b5472d83170da2087401483bf06960e5418c8393030a01ac14a810e805724e4005802b00aa213c377802d15f21934034866a805b08d400e8939034100ae000893900161b54015846710ce20cc7b3802d005200c414d881505ae01ba018c02d005200740008939046e08040b1802e805b00040158349005a37dc100402d8002007449c884b1db6069c0b9813d05a2094c0088051037500ae000804f0002005400e893910ce1fdc005802b040205e40e681a5048609dc326801115f205dc2cd832905ad00ae0058179000200740b981a70a4e24e44258edb1d9605540178080802b08940b9822a801b1a6c4258867080a3b6c7b3820707de0dca005c01d1272002c11a8015043600b40258049005614f416b812b1c45002e0058029001a004414b83e8801b000449c801d0222002c014800d005e0d24610813904fa24e442786ef0fba28ac42b82070106012c0188201077a19240b481db02e2061404c83ef137a313439740319272212c76d8ecb05760c8a017c8671ece212c3f7884f0fba01240158a2b18122bbc5c48e23098a2e640f280f50b3604fc24384890b4e14f440283030e0a06146c2809c801b24e411989130375002e0008349022224e44258edb109e1bbc017824118423b2c09c8091048a0034005817c801b004414b8408801700740888001071a24e420282071fae166c0fa844116162e64005800d0a7a25f41358438805f00740008089003a044429880011272))) (q (ReplayFast.packedGroup 3 0xe340158df70645002600080050d361bac3c888671ece002472d86ad0f1a0d241c6802b064637dc11280190455002636a86d1077e387c14a8cb51cb6000c1c68027182a0624195825d04560dbc0358022800b1a6c00080030daa1c440a780dd002200a42e280050b5a08fa002c00100061c4400286d501ba07ac0a7802914060042000c0090002007c00780030966007434d86ad0f72002c112832d199e0f2c018869b0d5a1e34765893d0019002e001800b004202bc1c2807b048a008c0c980108043007c0008003036e089c007869b0dd620fc408800b0c8606fc0b883bf00ea07c200fc00b001e007409e807915d6) (q (ReplayFast.packedGroup 2 0x24e42cb8312800b1a6c75c80010012001c00581eb07720744002806504ae0b6a005c013000a079c00040098576001c002869b001201940e440098576004a003c0050d361ab43c6838d0002000c004800b0772192c00d85b50b6622b4015824505e20ba40548017000d002e0028015000a1a6c356878d0692) (ReplayFast.packedGroup 0 0x400281e08003001400080030286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36570 : (runProg 6 (evenMask 217) (s36570,get4 s36570 0) p36570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h76 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36570 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),(R Z5308 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1637,(R Z6842 u28 28),Z1637,Z1637⟩,⟨Z2643,Z7675,Z2643,Z2643⟩⟩,⟨⟨(R Z166 u12 12),Z4068,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z964 u84 84),(R (R Z5596 u100 100) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,Z7017,Z1822,Z1822⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z342 7),Z4379,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z6269,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z7251 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4715 u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1390 u123 123),Z6731,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2332,Z7476,Z2332,Z2332⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5363 u90 90) u106 106),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1659,Z6875,Z1659,Z1659⟩,⟨Z2735,Z7720,Z2735,Z2735⟩⟩,⟨⟨Z270,(R Z4136 u84 84),Z270,Z270⟩,⟨Z1047,(R Z5730 u124 124),Z1047,Z1047⟩,⟨Z1905,Z7088,Z1905,Z1905⟩,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),(R Z4470 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z6406,Z1184,Z1184⟩,⟨(R u56 Z2038 56),Z7300,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3422⟩,⟨⟨Z644,(R Z5045 u124 124),Z644,Z644⟩,⟨Z1484,Z6752,Z1484,Z1484⟩,⟨(R Z2423 u43 43),(R Z7525 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5420,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6898,Z1712,Z1712⟩,⟨(R u126 Z2803 126),(R (R Z7757 u28 28) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4227 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R (R Z5848 u112 112) u124 124),Z1082,Z1082⟩,⟨(R (R Z1948 u46 46) u54 54),Z7145,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z3209 126)⟩,⟨⟨(R Z461 u12 12),(R Z4548 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6530,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u57 Z2091 57),Z7371,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3456⟩,⟨⟨Z683,(R (R Z5127 u84 84) u100 100),Z683,Z683⟩,⟨Z1554,Z6782,Z1554,Z1554⟩,⟨Z2507,Z7583,Z2507,Z2507⟩,Z3633⟩⟩,⟨⟨⟨Z87,Z3864,Z87,Z87⟩,⟨(R Z913 u84 84),(R Z5481 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u100 100),Z6965,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u127 Z2869 127),Z7800,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4295 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,Z6030,Z1118,Z1118⟩,⟨Z1971,Z7195,Z1971,Z1971⟩,Z3323⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4654 u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6665 u52 52),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z7434 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3515⟩,⟨⟨(R u7 Z710 7),(R Z5210 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1590,Z6810,Z1590,Z1590⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7616 u52 52),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3754,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z761,(R Z5319 u90 90),Z761,Z761⟩,⟨Z1641,(R Z6847 u28 28),Z1641,Z1641⟩,⟨Z2651,(R Z7691 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4092,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,(R Z5634 u112 112),Z969,Z969⟩,⟨Z1874,Z7026,Z1874,Z1874⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z362 71),Z4403,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z6322,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),Z7259,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3376⟩,⟨⟨Z609,(R Z4913 u84 84),Z609,Z609⟩,⟨(R u76 Z1426 76),(R Z6738 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u125 125),Z7494,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z811,(R (R Z5374 u90 90) u106 106),Z811,Z811⟩,⟨(R u1 Z1674 1),Z6885,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z289,(R (R Z4162 u84 84) u112 112),Z289,Z289⟩,⟨Z1054,(R Z5748 u124 124),Z1054,Z1054⟩,⟨Z1919,Z7100,Z1919,Z1919⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4490 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1195 56),Z6425,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2047 56),(R Z7322 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3428⟩,⟨⟨Z651,(R Z5062 u84 84),Z651,Z651⟩,⟨(R Z1495 u125 125),Z6757,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2438 107),Z7533,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z873,(R Z5441 u124 124),Z873,Z873⟩,⟨Z1720,Z6911,Z1720,Z1720⟩,⟨(R u126 Z2816 126),(R Z7762 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4247 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5957,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1952,Z7153,Z1952,Z1952⟩,(R u127 Z3247 127)⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4571 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u57 Z1242 57),(R Z6550 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7383,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3471⟩,⟨⟨Z692,(R (R Z5138 u84 84) u106 106),Z692,Z692⟩,⟨Z1565,Z6786,Z1565,Z1565⟩,⟨(R u57 Z2521 57),(R Z7591 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z919,(R Z5497 u124 124),Z919,Z919⟩,⟨Z1765,Z6985,Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7825 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4308 u90 90) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1124,Z6074,Z1124,Z1124⟩,⟨Z1976,Z7208,Z1976,Z1976⟩,Z3328⟩,⟨⟨(R u76 Z580 76),(R (R Z4667 u112 112) u124 124),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1355,(R Z6710 u52 52),Z1355,Z1355⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z7446 u28 28),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3522⟩,⟨⟨(R u7 Z719 7),(R Z5220 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1597 127),(R Z6816 u52 52),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2596,Z7622,Z2596,Z2596⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R (R Z5338 u90 90) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1646,Z6858,Z1646,Z1646⟩,⟨(R Z2661 u123 123),Z7699,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4113 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z982,(R Z5648 u124 124),Z982,Z982⟩,⟨Z1893,Z7048,Z1893,Z1893⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z366 71),(R Z4422 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z6350,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z7267,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3384⟩,⟨⟨Z621,(R Z4964 u124 124),Z621,Z621⟩,⟨Z1464,Z6742,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z7501,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),(R (R Z5390 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),Z6889,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2758,(R Z7742 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z293,(R (R Z4182 u84 84) u124 124),Z293,Z293⟩,⟨Z1067,(R (R Z5781 u106 106) u124 124),Z1067,Z1067⟩,⟨Z1923,Z7121,Z1923,Z1923⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4507 u100 100) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1200 56),(R Z6486 u52 52),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z7346,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3445⟩,⟨⟨Z657,(R (R Z5084 u84 84) u90 90),Z657,Z657⟩,⟨(R Z1499 u125 125),Z6764,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2443 127),Z7552,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,(R (R Z5447 u100 100) u112 112),Z881,Z881⟩,⟨Z1729,Z6926,Z1729,Z1729⟩,⟨(R u56 Z2831 56),Z7771,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4259 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z5986,Z1104,Z1104⟩,⟨Z1957,(R Z7161 u52 52),Z1957,Z1957⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4622 u112 112),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u121 Z1274 121),(R Z6594 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2157 u44 44) u46 46),Z7405,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3491⟩,⟨⟨Z699,(R (R (R Z5155 u84 84) u106 106) u124 124),Z699,Z699⟩,⟨(R Z1579 u63 63),(R Z6791 u52 52),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z930,(R (R Z5530 u100 100) u124 124),Z930,Z930⟩,⟨Z1777,(R Z6995 u28 28),Z1777,Z1777⟩,(R u57 Z2935 57)⟩,⟨⟨Z334,(R Z4323 u100 100),Z334,Z334⟩,⟨Z1128,(R Z6162 u52 52),Z1128,Z1128⟩,⟨(R u7 Z1986 7),Z7220,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3337⟩,⟨⟨(R u76 Z584 76),Z4680,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1364 u28 28),Z6716,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7454,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3530⟩,⟨⟨(R u7 Z725 7),(R Z5266 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6829 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,(R Z7646 u28 28),Z2608,Z2608⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1654,(R Z6867 u52 52),Z1654,Z1654⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7712,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z247,(R Z4123 u84 84),Z247,Z247⟩,⟨Z1025,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1025,Z1025⟩,⟨Z1899,Z7063,Z1899,Z1899⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z370 71),Z4447,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z6377,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2031,Z7278,Z2031,Z2031⟩,Z3390⟩,⟨⟨Z629,(R Z5010 u124 124),Z629,Z629⟩,⟨(R (R Z1472 u30 30) u61 61),Z6748,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7516,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6893,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2767 u125 125),(R Z7749 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z297,Z4196,Z297,Z297⟩,⟨Z1075,(R Z5830 u124 124),Z1075,Z1075⟩,⟨Z1931,(R Z7131 u28 28),Z1931,Z1931⟩,(R u126 Z3205 126)⟩,⟨⟨Z440,Z4531,Z440,Z440⟩,⟨(R Z1229 u84 84),Z6506,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z7357 u28 28),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3451⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5111 u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1541 126),Z6773,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7572,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z897,(R Z5457 u112 112),Z897,Z897⟩,⟨Z1744,Z6953,Z1744,Z1744⟩,⟨(R u127 Z2862 127),Z7782,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4271 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1110,Z6006,Z1110,Z1110⟩,⟨Z1965,(R Z7178 u28 28),Z1965,Z1965⟩,Z3318⟩,⟨⟨Z531,(R Z4643 u124 124),Z531,Z531⟩,⟨(R u121 Z1280 121),(R Z6622 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z7417,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3503⟩,⟨⟨Z703,(R (R Z5185 u84 84) u124 124),Z703,Z703⟩,⟨(R u127 Z1583 127),Z6806,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2550 121),Z7606,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3671⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3923,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z942,(R (R Z5570 u112 112) u124 124),Z942,Z942⟩,⟨(R Z1791 u43 43),Z7009,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z338 7),(R Z4361 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z6206,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z7241,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4695,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1375,Z6723,Z1375,Z1375⟩,⟨Z2323,Z7468,Z2323,Z2323⟩,Z3545⟩,⟨⟨(R u71 Z740 71),(R Z5294 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6834,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z7661,Z2632,Z2632⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3750,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z5315 u90 90) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1638,(R Z6843 u28 28),Z1638,Z1638⟩,⟨Z2645,(R Z7676 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u76 Z178 76),Z4072,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z966 u84 84),(R Z5606 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,(R Z7020 u52 52),Z1825,Z1825⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u7 Z343 7),(R Z4384 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z6270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z7252 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R u76 Z593 76),(R Z4716 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1391 u123 123),Z6733,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2334,Z7478,Z2334,Z2334⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R Z5365 u90 90),Z798,Z798⟩,⟨(R u1 Z1663 1),(R Z6876 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7721 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z271,(R (R Z4142 u84 84) u100 100),Z271,Z271⟩,⟨Z1049,(R (R Z5736 u112 112) u124 124),Z1049,Z1049⟩,⟨Z1908,Z7089,Z1908,Z1908⟩,(R u57 Z3033 57)⟩,⟨⟨(R u1 Z398 1),(R (R Z4474 u100 100) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1187,(R Z6409 u28 28),Z1187,Z1187⟩,⟨Z2041,Z7301,Z2041,Z2041⟩,Z3424⟩,⟨⟨Z646,(R Z5049 u124 124),Z646,Z646⟩,⟨Z1485,Z6753,Z1485,Z1485⟩,⟨(R Z2425 u63 63),(R Z7526 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,(R Z5429 u124 124),Z859,Z859⟩,⟨Z1713,(R Z6899 u52 52),Z1713,Z1713⟩,⟨(R u126 Z2806 126),(R Z7758 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4231,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5855 u124 124),Z1088,Z1088⟩,⟨(R (R Z1949 u46 46) u54 54),Z7146,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨(R Z462 u12 12),(R (R Z4562 u106 106) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6534 u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u57 Z2093 57),Z7372,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3458⟩,⟨⟨Z684,(R (R (R Z5128 u84 84) u100 100) u106 106),Z684,Z684⟩,⟨Z1555,(R Z6783 u28 28),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3635⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5486 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6966,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2874 u120 120),(R Z7801 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4299 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,Z6046,Z1119,Z1119⟩,⟨Z1972,Z7196,Z1972,Z1972⟩,Z3325⟩,⟨⟨(R u76 Z577 76),(R Z4655 u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1312 u28 28),(R Z6666 u52 52),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7437,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3517⟩,⟨⟨(R u7 Z713 7),Z5211,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1592 127),Z6811,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2585 u54 54),Z7618,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z768,(R (R Z5320 u90 90) u112 112),Z768,Z768⟩,⟨Z1642,Z6850,Z1642,Z1642⟩,⟨Z2652,(R Z7692 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4094 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z971,(R (R Z5636 u112 112) u124 124),Z971,Z971⟩,⟨Z1879,(R Z7029 u52 52),Z1879,Z1879⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z363 71),Z4408,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z6325,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),Z7260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3378⟩,⟨⟨Z611,(R (R Z4919 u84 84) u124 124),Z611,Z611⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z6739,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R Z2344 u125 125),Z7495,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z6886,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2748,(R Z7735 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z290,(R Z4171 u84 84),Z290,Z290⟩,⟨Z1056,(R (R Z5766 u106 106) u124 124),Z1056,Z1056⟩,⟨Z1920,Z7101,Z1920,Z1920⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4494 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1196,(R Z6442 u52 52),Z1196,Z1196⟩,⟨Z2048,Z7325,Z2048,Z2048⟩,Z3430⟩,⟨⟨Z652,(R Z5067 u84 84),Z652,Z652⟩,⟨(R Z1496 u125 125),Z6758,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7540,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z875,(R Z5443 u100 100),Z875,Z875⟩,⟨Z1723,Z6912,Z1723,Z1723⟩,⟨(R u126 Z2818 126),(R (R Z7768 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4248 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5961,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1954,(R Z7156 u52 52),Z1954,Z1954⟩,(R u127 Z3257 127)⟩,⟨⟨Z493,(R Z4576 u106 106),Z493,Z493⟩,⟨(R u57 Z1248 57),(R (R Z6562 u28 28) u52 52),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7385,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3472⟩,⟨⟨Z693,(R Z5142 u84 84),Z693,Z693⟩,⟨Z1574,Z6787,Z1574,Z1574⟩,⟨(R u121 Z2535 121),(R Z7592 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z922,(R Z5501 u124 124),Z922,Z922⟩,⟨Z1766,Z6986,Z1766,Z1766⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7834,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4316,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,Z6077,Z1125,Z1125⟩,⟨Z1977,Z7209,Z1977,Z1977⟩,Z3331⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R Z4668 u112 112) u124 124),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1358,Z6713,Z1358,Z1358⟩,⟨Z2295,(R Z7447 u28 28),Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u7 Z720 7),(R Z5233 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z6822,Z1600,Z1600⟩,⟨Z2599,(R Z7625 u52 52),Z2599,Z2599⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u12 12),(R (R Z5345 u90 90) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1649,(R Z6861 u52 52),Z1649,Z1649⟩,⟨(R Z2665 u123 123),Z7705,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4114 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5661 u100 100) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1894,(R Z7058 u28 28),Z1894,Z1894⟩,Z2965⟩,⟨⟨(R u71 Z367 71),Z4427,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z6358,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z7272,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3385⟩,⟨⟨Z623,(R Z4977 u124 124),Z623,Z623⟩,⟨(R (R Z1469 u30 30) u61 61),Z6743,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),Z7506,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5392 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6890,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z7743 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z294,(R (R Z4183 u84 84) u124 124),Z294,Z294⟩,⟨Z1070,(R (R Z5784 u106 106) u124 124),Z1070,Z1070⟩,⟨Z1924,Z7122,Z1924,Z1924⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4508 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1203,(R Z6494 u28 28),Z1203,Z1203⟩,⟨(R (R Z2078 u100 100) u112 112),Z7347,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3446⟩,⟨⟨Z663,(R (R (R Z5086 u84 84) u90 90) u124 124),Z663,Z663⟩,⟨(R u126 Z1530 126),Z6766,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7559 u52 52),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R Z5450 u100 100),Z882,Z882⟩,⟨Z1730,Z6939,Z1730,Z1730⟩,⟨(R u56 Z2832 56),Z7776,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4260 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z5989 u28 28),Z1105,Z1105⟩,⟨Z1959,Z7162,Z1959,Z1959⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R Z519 u43 43),Z4631,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1276 121),Z6602,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2159 u44 44) u46 46),Z7406,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3498⟩,⟨⟨Z700,(R (R Z5170 u84 84) u124 124),Z700,Z700⟩,⟨Z1580,Z6792,Z1580,Z1580⟩,⟨(R u121 Z2544 121),Z7598,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z5540 u124 124),Z935,Z935⟩,⟨(R Z1787 u43 43),(R Z6996 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z335 7),Z4340,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,Z6190,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z7221,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4685 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1369,Z6718,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),Z7455,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3531⟩,⟨⟨(R u71 Z733 71),(R (R Z5275 u106 106) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6831,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2611,(R Z7647 u28 28),Z2611,Z2611⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z787,(R (R Z5355 u90 90) u100 100),Z787,Z787⟩,⟨Z1655,Z6869,Z1655,Z1655⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z7713,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z267,(R (R Z4127 u84 84) u90 90),Z267,Z267⟩,⟨Z1032,(R (R Z5696 u100 100) u124 124),Z1032,Z1032⟩,⟨Z1900,Z7075,Z1900,Z1900⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z386,Z4451,Z386,Z386⟩,⟨(R u71 Z1175 71),Z6382,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2032,Z7284,Z2032,Z2032⟩,Z3412⟩,⟨⟨Z631,(R (R Z5019 u106 106) u124 124),Z631,Z631⟩,⟨(R Z1473 u61 61),Z6749,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2401,Z7517,Z2401,Z2401⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R (R Z5406 u90 90) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6894,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2769 u125 125),(R (R Z7752 u28 28) u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z298,(R Z4206 u100 100),Z298,Z298⟩,⟨Z1076,(R Z5833 u124 124),Z1076,Z1076⟩,⟨Z1937,(R Z7132 u28 28),Z1937,Z1937⟩,(R u126 Z3206 126)⟩,⟨⟨Z450,Z4535,Z450,Z450⟩,⟨(R (R Z1230 u84 84) u120 120),Z6510,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z7359 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3452⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5113 u84 84) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1542 126),Z6774,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7578 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,(R Z5462 u124 124),Z909,Z909⟩,⟨Z1757,Z6954,Z1757,Z1757⟩,⟨(R u127 Z2865 127),Z7784,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1113,Z6010,Z1113,Z1113⟩,⟨Z1966,Z7181,Z1966,Z1966⟩,Z3319⟩,⟨⟨(R u76 Z573 76),(R Z4644 u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1282 u90 90),Z6634,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z7418,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3505⟩,⟨⟨Z704,(R (R Z5188 u84 84) u124 124),Z704,Z704⟩,⟨(R u127 Z1586 127),Z6807,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2551 121),Z7607,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3672⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3931,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z943,(R Z5575 u124 124),Z943,Z943⟩,⟨(R u107 Z1808 107),Z7010,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z339 7),(R Z4363 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),(R Z6226 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z7242,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353⟩,⟨⟨(R u76 Z589 76),Z4696,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1381,Z6724,Z1381,Z1381⟩,⟨Z2325,Z7469,Z2325,Z2325⟩,Z3546⟩,⟨⟨(R u71 Z742 71),(R (R Z5296 u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1633,(R Z6839 u28 28),Z1633,Z1633⟩,⟨(R Z2635 u52 52),Z7667,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R Z5316 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R Z6845 u28 28),Z1639,Z1639⟩,⟨Z2646,Z7677,Z2646,Z2646⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4074 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z967 u84 84),(R (R Z5615 u106 106) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z7022,Z1831,Z1831⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z344 7),Z4392,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z6294,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z7254 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨Z599,(R Z4907 u84 84),Z599,Z599⟩,⟨(R Z1392 u123 123),Z6735,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2336,(R Z7481 u52 52),Z2336,Z2336⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z801 76),(R (R Z5366 u90 90) u112 112),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u1 Z1666 1),Z6877,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7722,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,(R Z4146 u84 84),Z287,Z287⟩,⟨Z1051,(R Z5741 u124 124),Z1051,Z1051⟩,⟨Z1911,Z7090,Z1911,Z1911⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u1 Z402 1),(R Z4482 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 Z1191 56),(R Z6410 u28 28),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2042 56),Z7307,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3425⟩,⟨⟨Z647,(R Z5052 u124 124),Z647,Z647⟩,⟨Z1487,(R Z6754 u28 28),Z1487,Z1487⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z7529 u28 28) u52 52),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5432,Z864,Z864⟩,⟨Z1714,Z6900,Z1714,Z1714⟩,⟨(R u126 Z2807 126),(R Z7760 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4235,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5858 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7147,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u76 Z467 76),(R (R Z4563 u106 106) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1235,(R Z6545 u28 28),Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z7377,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3469⟩,⟨⟨Z686,(R (R Z5132 u84 84) u100 100),Z686,Z686⟩,⟨Z1558,Z6784,Z1558,Z1558⟩,⟨(R u57 Z2512 57),(R Z7589 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5490 u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1763 u106 106),Z6976,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u56 Z2888 56),Z7803,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4305 u90 90) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,Z6057,Z1121,Z1121⟩,⟨Z1974,Z7197,Z1974,Z1974⟩,Z3326⟩,⟨⟨(R u76 Z578 76),(R Z4659 u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6682 u52 52),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),Z7438,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R Z5212 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1594 127),Z6812,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7620,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z774,(R Z5323 u90 90),Z774,Z774⟩,⟨Z1643,Z6851,Z1643,Z1643⟩,⟨Z2655,(R (R Z7695 u28 28) u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5641 u124 124),Z973,Z973⟩,⟨Z1885,Z7046,Z1885,Z1885⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z364 71),(R Z4415 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z6326,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),Z7265,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3380⟩,⟨⟨Z615,(R Z4935 u124 124),Z615,Z615⟩,⟨Z1447,Z6740,Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z7496,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z817 1),(R (R Z5378 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,Z6887,Z1680,Z1680⟩,⟨Z2755,(R Z7736 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z291,(R Z4172 u84 84),Z291,Z291⟩,⟨Z1058,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1058,Z1058⟩,⟨Z1921,Z7102,Z1921,Z1921⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u65 Z421 65),(R (R Z4505 u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1197 56),Z6469,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2049 56),Z7326,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3441⟩,⟨⟨Z653,(R Z5068 u84 84),Z653,Z653⟩,⟨(R Z1497 u125 125),Z6759,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2440 107),Z7546,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z877,(R (R Z5444 u100 100) u106 106),Z877,Z877⟩,⟨Z1724,(R Z6922 u28 28),Z1724,Z1724⟩,⟨Z2825,Z7769,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z315 7),(R Z4255 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5974,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1955,Z7158,Z1955,Z1955⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R Z514 u12 12),(R (R Z4583 u106 106) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1250 57),Z6577,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2126 121),(R Z7386 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3475⟩,⟨⟨Z695,(R (R Z5146 u84 84) u124 124),Z695,Z695⟩,⟨(R Z1577 u63 63),Z6788,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2538 121),(R Z7594 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,(R Z5504 u124 124),Z926,Z926⟩,⟨Z1768,(R Z6993 u28 28),Z1768,Z1768⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7848 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4321 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1126,(R Z6094 u52 52),Z1126,Z1126⟩,⟨(R u7 Z1981 7),Z7210,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4675,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1361,Z6714,Z1361,Z1361⟩,⟨Z2310,(R Z7448 u28 28),Z2310,Z2310⟩,Z3527⟩,⟨⟨(R u7 Z722 7),(R Z5245 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1606,Z6823,Z1606,Z1606⟩,⟨Z2602,Z7636,Z2602,Z2602⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R (R Z5350 u90 90) u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1650,Z6863,Z1650,Z1650⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7706,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4115 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1023,Z1023⟩,⟨Z1895,Z7061,Z1895,Z1895⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z368 71),Z4440,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z6362 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2024,Z7273,Z2024,Z2024⟩,Z3386⟩,⟨⟨Z625,(R Z4989 u124 124),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z6745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),(R Z7512 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z5395 u90 90) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z6891 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R (R Z7746 u28 28) u52 52),Z2764,Z2764⟩⟩,⟨⟨Z295,(R (R Z4184 u84 84) u124 124),Z295,Z295⟩,⟨Z1072,(R (R Z5821 u112 112) u124 124),Z1072,Z1072⟩,⟨Z1925,Z7123,Z1925,Z1925⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z431 65),(R Z4514 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z6498,Z1210,Z1210⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z7355 u28 28),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3447⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5088 u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),(R Z6769 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z7568 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z885,(R (R Z5452 u100 100) u124 124),Z885,Z885⟩,⟨Z1735,Z6940,Z1735,Z1735⟩,⟨Z2838,Z7777,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4266 u90 90) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5990 u28 28),Z1106,Z1106⟩,⟨Z1961,(R Z7165 u52 52),Z1961,Z1961⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4636,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u121 Z1277 121),Z6606,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2161 u46 46),(R Z7413 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3500⟩,⟨⟨Z701,(R (R (R Z5176 u84 84) u112 112) u124 124),Z701,Z701⟩,⟨Z1581,(R Z6796 u28 28),Z1581,Z1581⟩,⟨(R u121 Z2547 121),Z7599,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z938,(R (R Z5549 u106 106) u124 124),Z938,Z938⟩,⟨Z1788,(R (R Z6999 u28 28) u52 52),Z1788,Z1788⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z336 7),(R Z4342 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z6194 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z7222,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341⟩,⟨⟨(R u76 Z586 76),(R Z4687 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1372,Z6720,Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z7461,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3533⟩,⟨⟨(R u71 Z736 71),(R Z5285 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6832,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2612,(R (R Z7650 u28 28) u52 52),Z2612,Z2612⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z790 76),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1656,Z6871,Z1656,Z1656⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z7716 u52 52),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z268,(R Z4131 u84 84),Z268,Z268⟩,⟨Z1044,(R (R Z5703 u100 100) u124 124),Z1044,Z1044⟩,⟨Z1902,Z7076,Z1902,Z1902⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z387,(R Z4463 u124 124),Z387,Z387⟩,⟨Z1182,(R Z6394 u52 52),Z1182,Z1182⟩,⟨Z2035,(R Z7285 u52 52),Z2035,Z2035⟩,Z3413⟩,⟨⟨Z632,(R Z5034 u124 124),Z632,Z632⟩,⟨Z1475,Z6750,Z1475,Z1475⟩,⟨Z2403,(R Z7520 u52 52),Z2403,Z2403⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R (R Z5410 u90 90) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6895,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2770 u125 125),(R Z7754 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),Z4211,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5841 u112 112) u124 124),Z1077,Z1077⟩,⟨(R (R Z1945 u46 46) u54 54),Z7138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z3207 126)⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨(R (R Z1231 u84 84) u120 120),Z6514,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2083,Z7364,Z2083,Z2083⟩,Z3454⟩,⟨⟨Z679,(R Z5123 u84 84),Z679,Z679⟩,⟨(R u126 Z1546 126),Z6779,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7581,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5466 u106 106) u112 112),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z6961 u28 28),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2866 127),(R Z7785 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4286 u90 90) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,(R Z6022 u52 52),Z1114,Z1114⟩,⟨Z1968,Z7182,Z1968,Z1968⟩,Z3321⟩,⟨⟨(R u76 Z574 76),(R Z4650 u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1296,(R Z6646 u52 52),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2219 107) 108),Z7427,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3506⟩,⟨⟨Z705,(R (R Z5201 u90 90) u112 112),Z705,Z705⟩,⟨(R u127 Z1588 127),(R Z6808 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2560,Z7612,Z2560,Z2560⟩,Z3675⟩⟩,⟨⟨⟨Z164,(R Z3947 u112 112),Z164,Z164⟩,⟨Z956,(R Z5579 u124 124),Z956,Z956⟩,⟨(R Z1814 u100 100),Z7011,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z340 7),(R Z4364 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z6238,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z7243,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4703 u124 124),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1384,Z6725,Z1384,Z1384⟩,⟨Z2328,(R Z7472 u52 52),Z2328,Z2328⟩,Z3547⟩,⟨⟨(R u71 Z745 71),(R Z5301 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1634,(R Z6840 u28 28),Z1634,Z1634⟩,⟨Z2640,Z7668,Z2640,Z2640⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,(R (R Z5317 u90 90) u106 106),Z758,Z758⟩,⟨Z1640,(R (R Z6846 u28 28) u52 52),Z1640,Z1640⟩,⟨Z2649,(R Z7690 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z194,(R Z4082 u106 106),Z194,Z194⟩,⟨(R Z968 u84 84),(R Z5630 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z7024,Z1871,Z1871⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z361 71),Z4399,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z6321,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R Z7255 u28 28) u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨Z602,(R (R Z4909 u84 84) u100 100),Z602,Z602⟩,⟨(R Z1393 u123 123),Z6737,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2339,(R Z7491 u28 28),Z2339,Z2339⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z808 u112 112),(R (R Z5371 u90 90) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u1 Z1672 1),Z6884,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7725 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z288,(R Z4147 u84 84),Z288,Z288⟩,⟨Z1053,(R Z5745 u124 124),Z1053,Z1053⟩,⟨Z1914,(R Z7097 u28 28),Z1914,Z1914⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u1 Z405 1),(R (R Z4486 u100 100) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1193,Z6422,Z1193,Z1193⟩,⟨(R u56 Z2044 56),Z7314,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3427⟩,⟨⟨Z649,(R Z5059 u84 84),Z649,Z649⟩,⟨Z1490,Z6756,Z1490,Z1490⟩,⟨(R (R Z2427 u43 43) u63 63),Z7532,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z869,(R Z5433 u106 106),Z869,Z869⟩,⟨Z1717,Z6910,Z1717,Z1717⟩,⟨(R u126 Z2815 126),(R (R Z7761 u28 28) u52 52),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4239,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1099 u54 54),(R Z5864 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1951,Z7152,Z1951,Z1951⟩,(R u127 Z3246 127)⟩,⟨⟨(R u76 Z477 76),(R Z4566 u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u57 Z1239 57),(R Z6546 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7378,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3470⟩,⟨⟨Z689,(R (R (R Z5136 u84 84) u100 100) u124 124),Z689,Z689⟩,⟨Z1559,Z6785,Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z7590 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R (R Z5492 u112 112) u124 124),Z917,Z917⟩,⟨(R (R Z1764 u100 100) u106 106),(R Z6982 u28 28),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7810 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4307 u90 90) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1123,Z6058,Z1123,Z1123⟩,⟨Z1975,(R Z7200 u52 52),Z1975,Z1975⟩,Z3327⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R Z4666 u112 112) u124 124),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1341,(R Z6702 u52 52),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z7439,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3521⟩,⟨⟨(R u7 Z716 7),(R Z5215 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1595 127),Z6813,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2589,(R Z7621 u52 52),Z2589,Z2589⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z778,(R (R Z5325 u90 90) u124 124),Z778,Z778⟩,⟨Z1644,Z6857,Z1644,Z1644⟩,⟨Z2658,Z7698,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4108,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R Z5645 u124 124),Z976,Z976⟩,⟨Z1888,Z7047,Z1888,Z1888⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z365 71),(R Z4416 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z6342 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z7266,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3382⟩,⟨⟨Z620,(R (R Z4950 u90 90) u124 124),Z620,Z620⟩,⟨Z1461,Z6741,Z1461,Z1461⟩,⟨(R Z2346 u125 125),(R Z7499 u52 52),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6888,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2757,(R Z7741 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4176 u84 84),Z292,Z292⟩,⟨Z1064,(R (R Z5777 u106 106) u124 124),Z1064,Z1064⟩,⟨Z1922,Z7112,Z1922,Z1922⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4506 u100 100) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1198 56),Z6470,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2052,Z7337,Z2052,Z2052⟩,Z3443⟩,⟨⟨Z654,(R (R Z5071 u84 84) u124 124),Z654,Z654⟩,⟨(R Z1498 u125 125),(R Z6762 u52 52),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2441 127),Z7547,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z879,(R Z5446 u100 100),Z879,Z879⟩,⟨Z1726,Z6925,Z1726,Z1726⟩,⟨(R u56 Z2826 56),Z7770,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4256 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5978,Z1103,Z1103⟩,⟨Z1956,Z7160,Z1956,Z1956⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4584 u106 106) u124 124),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u57 Z1251 57),Z6578,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2128 121),Z7404,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3489⟩,⟨⟨Z696,(R (R Z5151 u84 84) u106 106),Z696,Z696⟩,⟨(R Z1578 u63 63),Z6790,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R Z5519 u124 124),Z928,Z928⟩,⟨Z1771,(R Z6994 u28 28),Z1771,Z1771⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z333 71),(R Z4322 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1127,Z6146,Z1127,Z1127⟩,⟨(R u7 Z1984 7),(R Z7217 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3335⟩,⟨⟨(R u76 Z583 76),Z4679,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1363 u28 28),Z6715,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7451 u28 28) u52 52),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3528⟩,⟨⟨(R u7 Z723 7),(R (R Z5256 u100 100) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,Z6824,Z1614,Z1614⟩,⟨Z2607,Z7637,Z2607,Z2607⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R (R Z5352 u90 90) u100 100),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1652,Z6864,Z1652,Z1652⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7707,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4116 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1024,(R (R Z5685 u100 100) u124 124),Z1024,Z1024⟩,⟨Z1897,Z7062,Z1897,Z1897⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z369 71),(R Z4442 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z6374,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R Z7276 u52 52),Z2030,Z2030⟩,Z3388⟩,⟨⟨Z628,(R (R Z5000 u100 100) u124 124),Z628,Z628⟩,⟨(R (R Z1471 u30 30) u61 61),Z6747,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),Z7515,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3589⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R u65 Z847 65),(R (R Z5399 u90 90) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),Z6892,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2766 u125 125),(R Z7748 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z296,(R Z4191 u90 90),Z296,Z296⟩,⟨Z1073,(R Z5826 u124 124),Z1073,Z1073⟩,⟨Z1928,(R Z7130 u28 28),Z1928,Z1928⟩,(R u126 Z3204 126)⟩,⟨⟨Z436,Z4530,Z436,Z436⟩,⟨Z1222,Z6502,Z1222,Z1222⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z7356 u28 28),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3449⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5100 u84 84) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z6772,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2463,Z7571,Z2463,Z2463⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z887,(R Z5454 u106 106),Z887,Z887⟩,⟨Z1736,Z6941,Z1736,Z1736⟩,⟨(R Z2851 u63 63),(R Z7780 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4267 u90 90) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z6005,Z1108,Z1108⟩,⟨Z1963,Z7174,Z1963,Z1963⟩,Z3317⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4641 u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1279 121),Z6610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2162 u44 44) u46 46),Z7416,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3501⟩,⟨⟨Z702,(R (R Z5181 u84 84) u124 124),Z702,Z702⟩,⟨Z1582,Z6800,Z1582,Z1582⟩,⟨(R u121 Z2548 121),Z7605,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩⟩,⟨⟨⟨Z160,(R Z3903 u84 84),Z160,Z160⟩,⟨Z940,(R Z5564 u124 124),Z940,Z940⟩,⟨(R Z1790 u43 43),Z7003,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z337 7),Z4351,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z6202,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z7232,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4688 u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1373,(R Z6721 u28 28),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z7463,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3534⟩,⟨⟨(R u71 Z739 71),(R Z5290 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6833,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2613,Z7654,Z2613,Z2613⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1658,Z6873,Z1658,Z1658⟩,⟨Z2719,Z7718,Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4132 u84 84),Z269,Z269⟩,⟨Z1046,(R (R Z5715 u106 106) u124 124),Z1046,Z1046⟩,⟨Z1903,Z7077,Z1903,Z1903⟩,(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),(R Z4464 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1183,Z6398,Z1183,Z1183⟩,⟨(R u56 Z2036 56),(R Z7297 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3415⟩,⟨⟨Z635,(R (R Z5040 u112 112) u124 124),Z635,Z635⟩,⟨Z1481,Z6751,Z1481,Z1481⟩,⟨Z2405,(R Z7524 u28 28),Z2405,Z2405⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R (R Z5413 u90 90) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6896,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2771 u125 125),(R Z7756 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4226 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5845 u112 112) u124 124),Z1079,Z1079⟩,⟨(R Z1947 u54 54),Z7139,(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u126 Z3208 126)⟩,⟨⟨Z460,(R Z4547 u124 124),Z460,Z460⟩,⟨(R Z1232 u120 120),(R Z6526 u52 52),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2089 57),Z7370,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3455⟩,⟨⟨Z680,(R (R Z5125 u84 84) u124 124),Z680,Z680⟩,⟨Z1553,Z6780,Z1553,Z1553⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7582,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5471 u106 106) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6964,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u127 Z2868 127),Z7786,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4291 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1115,Z6029,Z1115,Z1115⟩,⟨Z1969,Z7183,Z1969,Z1969⟩,Z3322⟩,⟨⟨(R u76 Z575 76),(R Z4651 u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6653,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z7428,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3510⟩,⟨⟨(R u7 Z707 7),(R (R Z5206 u90 90) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1589 127),Z6809,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7613,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3677⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4064,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z958,(R Z5582 u124 124),Z958,Z958⟩,⟨Z1819,Z7016,Z1819,Z1819⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z341 7),(R Z4374 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z6266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),(R Z7250 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4704 u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1389 u123 123),Z6726,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2330,Z7474,Z2330,Z2330⟩,Z3548⟩,⟨⟨(R u71 Z746 71),(R Z5305 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1635,(R Z6841 u28 28),Z1635,Z1635⟩,⟨Z2642,Z7673,Z2642,Z2642⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36570 ok36570)
