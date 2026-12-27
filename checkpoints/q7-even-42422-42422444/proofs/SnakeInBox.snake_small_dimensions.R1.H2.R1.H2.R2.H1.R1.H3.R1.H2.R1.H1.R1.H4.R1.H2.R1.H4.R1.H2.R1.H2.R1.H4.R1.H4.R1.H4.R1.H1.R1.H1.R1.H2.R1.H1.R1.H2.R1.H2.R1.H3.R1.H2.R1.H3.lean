import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s39746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 1044953872214982698) (lf 57349)) (node (lf 35736342732825) (lf 105560230330392) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377247941) (lf 123159932829786) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517664) (lf 7453160227091591118868) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 106507) (lf 3457383) (lf 8781623065464292442182) (lf 106507)) (node (lf 2617548809) (lf 8412634117704157593628) (lf 2617548809) (lf 2617548809)) (node (lf 59928551661581) (lf 7305586267904576503816) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805726957799) (lf 6051252714582900473878) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940489) (lf 196619) (lf 9731940489) (lf 9731940489)) (node (lf 4362477615) (lf 119858310889516) (lf 4362477615) (lf 4362477615)) (node (lf 14295916739) (lf 936849886690279432) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7969714100451206758426) (lf 991349) (lf 991349))) (node (node (lf 10404098780955983101962) (lf 1008926172627337306) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691372703) (lf 981890278997311552) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 6272613637970259607564) (lf 1794139) (lf 1794139)) (node (lf 3178765) (lf 828759099465662500) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3260743) (lf 1044943977012838448) (lf 1138823)) (node (lf 123708011454609) (lf 1008926169741606936) (lf 123708011454609) (lf 123708011454609)) (node (lf 14027382981) (lf 136354475212896) (lf 14027382981) (lf 14027382981)) (node (lf 141302345375905) (lf 7305631310497920057364) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 112710479126669) (lf 3408249) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 8412724189696705167388) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 828750301493461000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076870067985174806694) (lf 6494001593950499291158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 10134659219) (lf 10134659219)) (node (lf 1343636) (lf 8043645207327418089526) (lf 1343636) (lf 1343636)) (node (lf 121510599237781) (lf 7674755336560062316552) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 6125057710773940551712) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477269) (lf 15301959780) (lf 33537319477269) (lf 33537319477269)) (node (lf 106115691323553) (lf 8265096220299510841420) (lf 106115691323553) (lf 106115691323553)) (node (lf 999920078253801626) (lf 7453232280287582666764) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 1044949473765752868) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 127556101013566) (lf 1409392645)) (node (lf 11476983971) (lf 1117019159478976536) (lf 11476983971) (lf 11476983971)) (node (lf 15638143185) (lf 5903588682303826657288) (lf 15638143185) (lf 15638143185)) (node (lf 15504007331) (lf 6494019607249497178132) (lf 15504007331) (lf 15504007331))) (node (node (lf 647179) (lf 3383707) (lf 647179) (lf 647179)) (node (lf 97318390243469) (lf 8264961094718503436332) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 8191093033839028895752) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 891813891356016662) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295408787) (lf 100064887128118) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 8265123229802647207990) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577667223) (lf 6272559594774731063308) (lf 16577667223) (lf 16577667223)) (node (lf 893021) (lf 1044931881311010848) (lf 893021) (lf 893021))) (node (node (lf 121506840682637) (lf 918820090991050776) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033746499) (lf 9150593979034708475980) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 855785093665898508) (lf 14832853197) (lf 14832853197)) (node (lf 3522845) (lf 882806693175001126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3342687) (lf 127558248497246) (lf 1105927)) (node (lf 1026915284114751620) (lf 8043600157037493141532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120410282221763) (lf 7010429355525432049672) (lf 120410282221763) (lf 120410282221763)) (node (lf 130307497435301) (lf 7969849205141493235732) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695879) (lf 105557411430411) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 1513262256791060496) (lf 7231889363602151653384) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040706222) (lf 1044943975268007958) (lf 16040706222) (lf 16040706222))) (node (node (lf 12282224791) (lf 1008918476045942860) (lf 12282224791) (lf 12282224791)) (node (lf 12752076954) (lf 7822338327135587500096) (lf 12752076954) (lf 12752076954)) (node (lf 53332287332377) (lf 7231799293808627335180) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303889002688) (lf 7969930276531855818784) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596055) (lf 11543085080) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 12913153249393756454942) (lf 8191264172823892541452) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244331) (lf 8781559997477323096102) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 936849889374634032) (lf 548869)) (node (lf 53330676293657) (lf 981896874993221656) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670172895966150788) (lf 126458467762266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212113) (lf 1044917586854330388) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1155211) (lf 3441003) (lf 8781623067663315697738) (lf 1155211)) (node (lf 162730271342600) (lf 8043735265026314502172) (lf 162730271342600) (lf 162730271342600)) (node (lf 130306155323595) (lf 8191029983444245594120) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805324288167) (lf 7010483406417541988374) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10805715081) (lf 954848891969896476) (lf 10805715081) (lf 10805715081)) (node (lf 106114751783085) (lf 1008900881645305900) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 7305766411889671651336) (lf 1728659) (lf 1728659)) (node (lf 991351) (lf 828753601236353050) (lf 991351) (lf 991351))) (node (node (lf 10537361555) (lf 14630469639) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 12765570287955624935450) (lf 7453205258689818394636) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3293453) (lf 7674638258362913259556) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3195211) (lf 8191291214212866113584) (lf 1204363)) (node (lf 8265006124671624773776) (lf 14630469656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564335815) (lf 136354743648356) (lf 14564335815) (lf 14564335815)) (node (lf 9445746397716005126304) (lf 8191075026037589147668) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552835717) (lf 3506553) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 7969714090555602108424) (lf 1695823) (lf 1695823)) (node (lf 16712016101) (lf 7674593214670058078230) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161207443) (lf 1008900880973791243) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 864791191127326774) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217428) (lf 7969930263337716285448) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 206716307144792) (lf 1044925284241145888) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85837127537679366701088780) (lf 15436177510) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 141300197695665) (lf 116561923440716) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321755) (lf 828755799320117260) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 1071984265669754916) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630814725) (lf 3227993) (lf 936856486981271620) (lf 4630814725)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 1044953874766020804) (lf 7674476113383164837896) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 13134604257418382426180) (lf 828759098391920660) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 647215) (lf 3506559) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 7527136367765052981292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 6494001586253917896712) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 127555698081814) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408773) (lf 954868679756480523) (lf 14295408773) (lf 14295408773)) (node (lf 1107986675685179542) (lf 8412724203990356328502) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16577716423) (lf 7231790286609372577804) (lf 16577716423) (lf 16577716423)) (node (lf 2105581) (lf 909828290536620064) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489084556) (lf 1026906483658555416) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 127555697999884) (lf 15101304989) (lf 15101304989)) (node (lf 3277089) (lf 972878685722574886) (lf 3277089) (lf 3277089)))) (node (node (node (lf 581639) (lf 3490145) (lf 7969885257028256448574) (lf 581639)) (node (lf 6912598055) (lf 7527136358968959959068) (lf 6912598055) (lf 6912598055)) (node (lf 981897982156300426) (lf 7969660047360073564168) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1062975421309026468) (lf 1044942875622146068) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7600842271574581133446) (lf 116553869885451) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 15101206733) (lf 8781415865796572561416) (lf 15101206733) (lf 15101206733)) (node (lf 958547) (lf 7969930271034297679894) (lf 958547) (lf 958547))) (node (node (lf 48929945346069) (lf 13690830859) (lf 48929945346069) (lf 48929945346069)) (node (lf 1423172670715166748) (lf 8486421113790339317824) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1549304248956297240) (lf 1044917586317459468) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3252619) (lf 8781623044573571514400) (lf 3252619) (lf 3252619))) (node (node (lf 12819112095) (lf 981884780365135896) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 9150593983432754987092) (lf 13758931139) (lf 13758931139)) (node (lf 15101321375) (lf 1044949472155140108) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 1044953871946547238) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 1071957878195994672) (lf 286739)) (node (lf 87046201075363972919787536) (lf 112157300195352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229558381068294) (lf 136354072559706) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 141302345490641) (lf 7305604288900155785236) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3342703) (lf 1071984268622544976) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 954848890023739420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 6051225685288554807304) (lf 130305886871693) (lf 130305886871693)) (node (lf 135805726941351) (lf 1044923084546768918) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027071633) (lf 1026906483658555403) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 1026915280154820652) (lf 97318457409680) (lf 97318457409680)) (node (lf 51133264076869) (lf 8781505937789120135176) (lf 51133264076869) (lf 51133264076869)) (node (lf 974903) (lf 855785094605422618) (lf 974903) (lf 974903))) (node (node (lf 14698143899) (lf 1117012562409111559) (lf 14698143899) (lf 14698143899)) (node (lf 35738221944865) (lf 1026926275271098432) (lf 35738221944865) (lf 35738221944865)) (node (lf 122610379350171) (lf 6125057699778824273932) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244303) (lf 127555698196516) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3178833) (lf 1044957171152568368) (lf 1597587)) (node (lf 2617548835) (lf 123152416636952) (lf 2617548835) (lf 2617548835)) (node (lf 14564253833) (lf 101166210785318) (lf 14564253833) (lf 14564253833)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 1035913683316555804) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7449747535) (lf 6125057697579801018376) (lf 7449747535) (lf 7449747535)) (node (lf 13355938164705535475754) (lf 7969759134248457289750) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 46730922074131) (lf 11543863340) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015777091751) (lf 8412634131997808754742) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967054547) (lf 8781623031379431981064) (lf 14967054547) (lf 14967054547)) (node (lf 141303956185273) (lf 7674593220167616217120) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736230924) (lf 1138794) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119024) (lf 8486484170782192386124) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6510321749) (lf 7969759128750899150860) (lf 6510321749) (lf 6510321749)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 1071965575314260038) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 8264916049926136627228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044953874766020744) (lf 5534689829625983565832) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 13134604257418382180388) (lf 7969786154746709934100) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 1302673) (lf 100064618266635) (lf 1302673) (lf 1302673)) (node (lf 1062946280693858444) (lf 8412580083304722071596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 7305658325498614562824) (lf 16040845519) (lf 16040845519)) (node (lf 7449960527) (lf 7969849206241004863510) (lf 7449960527) (lf 7449960527))) (node (node (lf 30238650343447) (lf 12886007872) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 8486529194683838267446) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568621060294) (lf 7969660049559096819724) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 7449862207) (lf 127555698163744) (lf 7449862207) (lf 7449862207))) (node (node (lf 2214846491) (lf 1116978477548142616) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 1117004865827848268) (lf 15235342531) (lf 15235342531)) (node (lf 8265136760400524181660) (lf 1044939576550342668) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3260711) (lf 7231979452087373643814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3391845) (lf 1044953873557159998) (lf 1630343)) (node (lf 127005338427555) (lf 8412580074508629049372) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 5903633718300100444168) (lf 44535388921925) (lf 44535388921925)) (node (lf 65427854647335) (lf 7969903248337021779988) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 3288473613) (lf 123151744958471) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 8486457131592242069548) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 7453277314084833198088) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 811091) (lf 8781623039076013375510) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 1035944471588290644) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362592311) (lf 8043735284817523802176) (lf 4362592311) (lf 4362592311)) (node (lf 16711885013) (lf 7010456379322219577356) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7010510435711887654948) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 100062672109592) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1035944469642133588) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 5903633724897170210836) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7969786166841337839658) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 7969849220534656024624) (lf 1138821)) (node (lf 123708011454623) (lf 1026937269984591896) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 126458870415456) (lf 15503777987) (lf 15503777987)) (node (lf 123709890961569) (lf 6125039689778361270292) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 8486484144393913319452) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 7453178234893030866952) (lf 130306155323533) (lf 130306155323533)) (node (lf 9076870068535266394278) (lf 7010501420816051503126) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1543675923) (lf 1116978478555529244) (lf 1543675923) (lf 1543675923)) (node (lf 3691405331) (lf 11543593004) (lf 3691405331) (lf 3691405331)) (node (lf 102762974708232082422267924) (lf 7674737322161552801800) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130743) (lf 7969903251635556663322) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 15033171979) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187618913386528) (lf 12885770304) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245001371) (lf 6272640659568023879692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7969849213937586257956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3342673) (lf 909831590682116158) (lf 872488965)) (node (lf 6644097059) (lf 125351439925272) (lf 6644097059) (lf 6644097059)) (node (lf 14027366537) (lf 1071953476190060592) (lf 14027366537) (lf 14027366537)) (node (lf 15504023779) (lf 7969741118750436147220) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 130304007577771) (lf 136349911810076) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989319) (lf 7305649318299359805448) (lf 6375989319) (lf 6375989319)) (node (lf 7315742821) (lf 7969786155846221561878) (lf 7315742821) (lf 7315742821))) (node (node (lf 83418980732527781374738436) (lf 918834388602028086) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577716441) (lf 5682263784414951669772) (lf 16577716441) (lf 16577716441)) (node (lf 1153058410315186360) (lf 8781397864592202580000) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 16644137080) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 8412724216084984234060) (lf 1597507) (lf 1597507)) (node (lf 6241820701) (lf 7010555458514021908492) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 7969786164642314584102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 972891881070067792) (lf 11074183301)) (node (lf 11611185285) (lf 94568469331996) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 6124985639985762959368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 125909316706469) (lf 972878684514615316) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 94567060045848) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 8191102041038283653128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503516619794991923246) (lf 1044942875756363798) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10256632915856673923078) (lf 1116998268757737483) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1556650) (lf 1035927976967716918) (lf 1556650) (lf 1556650)) (node (lf 1108007568620961942) (lf 5682272791614206427148) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 210014103650366) (lf 1044942876427452448) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 2080595991) (lf 1008900880973791256) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8486484175180238897236) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 7969885229540465754124) (lf 6510338127) (lf 6510338127)) (node (lf 3457321) (lf 1044939578295173158) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 7674755370644922777670) (lf 9739988966106397196292)) (node (lf 1035927981061849222) (lf 9150449837458353291292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 6493929528659879837704) (lf 42336231399437) (lf 42336231399437)) (node (lf 13208400242012120989734) (lf 1044953870738587668) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5435957257) (lf 126452897726488) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 8781442887394336833544) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 6493974574551758274586) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454868) (lf 14228185172) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953575607) (lf 954868681233039424) (lf 12953575607) (lf 12953575607)) (node (lf 15101272277) (lf 7969687071156861091852) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1044926384021225508) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 954868679756480536) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 136353669906516) (lf 13758931077) (lf 13758931077)) (node (lf 53332689952801) (lf 6493929535256949604372) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244349) (lf 1044943976610185258) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1071984266072408106) (lf 90117)) (node (lf 53328528777241) (lf 12885426200) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289221) (lf 8486529214475047567450) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600452128) (lf 7674521155976508391444) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 221195) (lf 3539303) (lf 1044957172628963398) (lf 221195)) (node (lf 3288653833) (lf 918820093004709916) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114947084) (lf 7453160220494521352200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407277777095) (lf 6125039690877872898070) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 136348502523928) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 9150566939844758159404) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 972878683709308936) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 8191075029336124031002) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 1026940570868416602) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292335) (lf 119859653066816) (lf 12819292335) (lf 12819292335)) (node (lf 52232909840411) (lf 6493974566855176880140) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195149) (lf 7010555471708161441828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3293511) (lf 7969903263730184568880) (lf 1204359)) (node (lf 864779649745649808) (lf 1026940568519524376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564253893) (lf 126459138850916) (lf 14564253893) (lf 14564253893)) (node (lf 9445746397716005191888) (lf 7453205263087864905748) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350187) (lf 8486511165991677591580) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132620) (lf 7010483398720960593928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835916005) (lf 828753600967917590) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403094675) (lf 981879282806915079) (lf 10403094675) (lf 10403094675)) (node (lf 12349374612) (lf 8265006136212335362102) (lf 12349374612) (lf 12349374612)) (node (lf 119311307415701) (lf 7969903241739952013320) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 6493992592248802672672) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 51129505521685) (lf 126453166194790) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744817) (lf 8412670172889455689804) (lf 141300197744817) (lf 141300197744817)) (node (lf 990912328639266970) (lf 7969741114352389636108) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 1044953871812329508) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 1071961177267748926) (lf 2483134469)) (node (lf 15235080355) (lf 868376) (lf 15235080355) (lf 15235080355)) (node (lf 14564335753) (lf 6124949611188743929864) (lf 14564335753) (lf 14564335753)) (node (lf 1035953273856082082) (lf 7453250299084138692628) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 385031) (lf 3408255) (lf 385031) (lf 385031)) (node (lf 130304007577765) (lf 8412535047308448284716) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 1044925282630533128) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 936849887629803542) (lf 7315497005) (lf 7315497005))) (node (node (lf 10537312389) (lf 12214919222) (lf 10537312389) (lf 10537312389)) (node (lf 855785096552431766) (lf 8412697182392592056374) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967005383) (lf 6493920523659648335884) (lf 14967005383) (lf 14967005383)) (node (lf 892989) (lf 855785095008075808) (lf 892989) (lf 892989))) (node (node (lf 121506572181645) (lf 954848888546885656) (lf 121506572181645) (lf 121506572181645)) (node (lf 5570617411) (lf 8486529206778466173004) (lf 5570617411) (lf 5570617411)) (node (lf 14832853149) (lf 882806691430170636) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 891813892429758502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 73735) (lf 3375457) (lf 130857454469230) (lf 73735)) (node (lf 1368103) (lf 8264961085922410414108) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 7305577260705321746440) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062977070778040516) (lf 1044939577087213588) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1433759) (lf 112159246352408) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 8486421102795223040044) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 7305676339897124077576) (lf 14027448525) (lf 14027448525)) (node (lf 131407076245678) (lf 7674755344256643710998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 819742003734659206) (lf 1035940073541779532) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575917) (lf 8043699256020504772672) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865689) (lf 7453160222693544607756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162371) (lf 8191291205416773091360) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 1116987273641295896) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 8486511196778003169364) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15101321435) (lf 1044946173620207628) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 7969930279830390702118) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 972878686393663536) (lf 155659)) (node (lf 53330676293649) (lf 1008918473160097816) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 9150621008329054142554) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 8781325800401094754324) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1269899) (lf 3457387) (lf 1071984268219891786) (lf 1269899)) (node (lf 162730942447624) (lf 8265096193911231774748) (lf 162730942447624) (lf 162730942447624)) (node (lf 114912724082829) (lf 1044917586049024008) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 7674566193072293806102) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 981870489734168604) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 123156845821996) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 7674701293364533772296) (lf 14698569923) (lf 14698569923)) (node (lf 8121147495) (lf 7231889373497756303386) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 14630838362) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356260913) (lf 1008911876761583680) (lf 35738356260913) (lf 35738356260913)) (node (lf 12765561280206010400794) (lf 7674566187574735667212) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326221) (lf 7969786163542802956324) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1044949474571059248) (lf 1335435)) (node (lf 1008911880453079184) (lf 1117012562409111576) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638077639) (lf 15435907174) (lf 15638077639) (lf 15638077639)) (node (lf 9445746397715736690848) (lf 1044923084412551188) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350157) (lf 8486529180390187106332) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465227) (lf 8191075019440519381000) (lf 5436465227) (lf 5436465227)) (node (lf 136355080093924) (lf 7969741119849947774998) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 14161240211) (lf 94565113888779) (lf 14161240211) (lf 14161240211)) (node (lf 11437260579116744491030) (lf 105565330604086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 972894631594852500) (lf 8191291192222633558024) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303956300009) (lf 6494001599448057430048) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 85837127663781805736280084) (lf 1117019159478976519) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197695649) (lf 9150539935839179931724) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241869909) (lf 7010528436916257636364) (lf 6241869909) (lf 6241869909)) (node (lf 3424537) (lf 828755801064947750) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 1071964475802632260) (lf 9463472261)) (node (lf 6778298403) (lf 7527046286976412385308) (lf 6778298403) (lf 6778298403)) (node (lf 972891882010476680) (lf 7969624018563054534664) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13134604257418382426148) (lf 7010555462912068419604) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 81605370723245044590002182) (lf 3539327) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 828753600028393480) (lf 16040714443) (lf 16040714443)) (node (lf 130307430383788) (lf 7231979443291280621590) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 954848892909928580) (lf 981890280943468608) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989974220062870) (lf 8486511180285328752694) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14966907031) (lf 7305577262904345001996) (lf 14966907031) (lf 14966907031)) (node (lf 2105565) (lf 936849888300892192) (lf 2105565) (lf 2105565))) (node (node (lf 990878240020267148) (lf 1035913683047514136) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235326147) (lf 1035940071595622476) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 1071957875780075532) (lf 14832804045) (lf 14832804045)) (node (lf 3326241) (lf 999900283486847014) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1044943977952362558) (lf 1122439)) (node (lf 6912663591) (lf 7822284264148849655836) (lf 6912663591) (lf 6912663591)) (node (lf 981896882577490058) (lf 8191020976244990836744) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1062977070777794724) (lf 7674737328758622568468) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1187857) (lf 119855827861528) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 8043735273822407524396) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 828759097586614280) (lf 14027432081) (lf 14027432081)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 1117004866834595916) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564735) (lf 918839884214009920) (lf 1564735) (lf 1564735)) (node (lf 12691900407449987481624) (lf 6125012663782550487052) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3318163) (lf 1044957170078826528) (lf 3318163) (lf 3318163))) (node (node (lf 14966595743) (lf 1008906378532012056) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 1026937270387376212) (lf 14295802051) (lf 14295802051)) (node (lf 14967070927) (lf 1044953870201716748) (lf 14967070927) (lf 14967070927)) (node (lf 3309873) (lf 1044957170481479718) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 7231979457584931782704) (lf 548883)) (node (lf 87046201075363972785569808) (lf 13690830872) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1468229558850871302) (lf 8486529217773582450784) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 123710025113761) (lf 7453178241490100633620) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42334217805837) (lf 3482023) (lf 1044957173836922968) (lf 42334217805837)) (node (lf 10994736874783114616842) (lf 116558702215196) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 130306155323589) (lf 6125012661583527231496) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407143297191) (lf 8781370837496880168982) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 1035913685262712860) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 125355869110316) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 7453367386077380771848) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 909828290133966874) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111123) (lf 1117012563415990362) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047702576) (lf 125357211287616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 121510733373595) (lf 7010501415318493364236) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260687) (lf 7231979450987862016036) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3211601) (lf 1071984266475061296) (lf 1597603)) (node (lf 2885984291) (lf 15033171992) (lf 2885984291) (lf 2885984291)) (node (lf 15637995657) (lf 101166881873968) (lf 15637995657) (lf 15637995657)) (node (lf 7181475939) (lf 7010510426915794632724) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 3391869) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90673421238059478307602444) (lf 126454307012636) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302214727) (lf 6493992579054663139336) (lf 5302214727) (lf 5302214727)) (node (lf 13355929156955920744490) (lf 828759098526138390) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 46731190509587) (lf 1116987273641295879) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 918834386655871030) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352199) (lf 1044957168468213768) (lf 14564352199) (lf 14564352199)) (node (lf 141303956054201) (lf 7969741125347505913888) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 88521223397525) (lf 136348770959466) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620231119008) (lf 981896876067078220) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6510321741) (lf 8191120057635816423436) (lf 6510321741) (lf 6510321741)) (node (lf 3244315) (lf 7010555472807673069606) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 936859785516154954) (lf 10000375941)) (node (lf 11611185315) (lf 8412490002516081475612) (lf 11611185315) (lf 11611185315)) (node (lf 1044953874766004360) (lf 5682263782215928414216) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 130307766132963) (lf 1044931880505704468) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 1433745) (lf 116557292929035) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 7453232278088559411208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 1044939577221431318) (lf 7449960495) (lf 7449960495))) (node (node (lf 84022336846697872777953286) (lf 12885426187) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711688377) (lf 1026920777712959542) (lf 16711688377) (lf 16711688377)) (node (lf 999917878626533526) (lf 8191020978444014092300) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 210014640652382) (lf 7674701306558673305632) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846487) (lf 864785690750451736) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 136353133035596) (lf 14161633475) (lf 14161633475)) (node (lf 1826911) (lf 7453367388276404027404) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 7305766428382346068006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1044957172092092478) (lf 1122313)) (node (lf 127005875298467) (lf 8486367050803601473564) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 6051207670890045292552) (lf 44535388921869) (lf 44535388921869)) (node (lf 13208400242012121219142) (lf 1044946174157078548) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 123154362794008) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 954857686116761644) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 7674638242969750470664) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 1044957169407737878) (lf 811059) (lf 811059))) (node (node (lf 48930482233365) (lf 116555346771975) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309039) (lf 8265096213702441074752) (lf 4228309039) (lf 4228309039)) (node (lf 1843417) (lf 7305604284502109274124) (lf 1843417) (lf 1843417)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 12214255640) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 126458065109076) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051105) (lf 6051207677487115059220) (lf 53332690051105) (lf 53332690051105)) (node (lf 3473719) (lf 1044931881982099498) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1044939578966261808) (lf 1204357)) (node (lf 106113677893777) (lf 1035944469373550616) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695943) (lf 9150621011627589025888) (lf 1695943) (lf 1695943)) (node (lf 123709890896033) (lf 6493974571253223391252) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017453136398098442) (lf 3473779) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452195) (lf 981870487788011548) (lf 11745452195) (lf 11745452195)) (node (lf 130305886822541) (lf 6051252706886319079432) (lf 130305886822541) (lf 130305886822541)) (node (lf 8781695141208057757862) (lf 7674584207470803320854) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812111379) (lf 819749693805658123) (lf 1812111379) (lf 1812111379)) (node (lf 12416491669) (lf 1116987273641803820) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726246480931749908) (lf 7969885227341442498568) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023655) (lf 1044949473094664218) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236557) (lf 1117015861950873696) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 1116998268758081600) (lf 106115691389105) (lf 106115691389105)) (node (lf 120410684874907) (lf 828753600296828940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 1044939578160955428) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 936853188446388286) (lf 1409359877)) (node (lf 11208532131) (lf 15301640216) (lf 11208532131) (lf 11208532131)) (node (lf 15638143173) (lf 5460866824533992112136) (lf 15638143173) (lf 15638143173)) (node (lf 15369789635) (lf 8191102047635353419796) (lf 15369789635) (lf 15369789635))) (node (node (lf 647185) (lf 3506557) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 7453223270889304653832) (lf 7449731143) (lf 7449731143)) (node (lf 7315742797) (lf 1044931880639922198) (lf 7315742797) (lf 7315742797))) (node (node (lf 10182981046451145187332) (lf 954863185621057590) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669463) (lf 8486457137089800208438) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967054487) (lf 5903624713299868942348) (lf 14967054487) (lf 14967054487)) (node (lf 1153058410315055288) (lf 7453250305681208459296) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 121506572230805) (lf 774704900767711256) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 8486511192379956658252) (lf 4765294659) (lf 4765294659)) (node (lf 6241755165) (lf 7453277316283856453644) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 1044931881713664038) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3244383) (lf 127557308973136) (lf 13221666949)) (node (lf 15369347237) (lf 9150359765465805717532) (lf 15369347237) (lf 15369347237)) (node (lf 99740291179273090748661770) (lf 6272559592575707807752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307766132933) (lf 7231979442191768993812) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695883) (lf 94560952975371) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 7822338316140471222316) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252525584) (lf 1044926382142177288) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040902862) (lf 7674737329858134196246) (lf 16040902862) (lf 16040902862))) (node (node (lf 10256632915856606773254) (lf 954875280248963148) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1556634) (lf 126456051843126) (lf 1556634) (lf 1556634)) (node (lf 1108007568218308758) (lf 5903633720499123699724) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249018081) (lf 7674737335355692335136) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 1026915279751708696) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 981901274113589332) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338079) (lf 1044943974596919308) (lf 6510338079) (lf 6510338079)) (node (lf 3522857) (lf 7969885243834116915238) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9731907717) (lf 3359079) (lf 1044946177512521798) (lf 9731907717)) (node (lf 1035927981531652230) (lf 7822338307344378200092) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 828744803935240200) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407277777123) (lf 8781623037976501747732) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288604689) (lf 7113736203) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 855785093397463048) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421454856) (lf 14227767307) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575599) (lf 116561118134336) (lf 12953575599) (lf 12953575599)) (node (lf 136904298930389) (lf 8191048000041778364428) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 8781397866791225835556) (lf 3227913) (lf 3227913))) (node (node (lf 53328528793629) (lf 1008911876090232856) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369674949) (lf 8412724223781565628506) (lf 15369674949) (lf 15369674949)) (node (lf 53332555735073) (lf 828744804740546580) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162431) (lf 7969903260431649685546) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 855785096081817648) (lf 155653)) (node (lf 53330676293661) (lf 1116998268757737496) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311429) (lf 1026940568922259546) (lf 125907840311429) (lf 125907840311429)) (node (lf 12986944728738332016672) (lf 7969669061156398088212) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 352267) (lf 3359083) (lf 1071984267951456326) (lf 352267)) (node (lf 3288637449) (lf 112160655638556) (lf 3288637449) (lf 3288637449)) (node (lf 114912724082885) (lf 7674521149379438624776) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777063) (lf 6493974572352735019030) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 819740903148535836) (lf 11879456909) (lf 11879456909)) (node (lf 4362477585) (lf 8412724198492798189612) (lf 4362477585) (lf 4362477585)) (node (lf 1794259) (lf 999900281473581064) (lf 1794259) (lf 1794259)) (node (lf 958549) (lf 1044923084815204378) (lf 958549) (lf 958549))) (node (node (lf 10404368998033136959498) (lf 1035947770123173978) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819292319) (lf 9150566950839874437184) (lf 12819292319) (lf 12819292319)) (node (lf 12765570287955625001034) (lf 828750301761896460) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3342663) (lf 1044946176036126768) (lf 1335431)) (node (lf 1008894837821505680) (lf 1035947767908483096) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15637995717) (lf 15301689444) (lf 15637995717) (lf 15637995717)) (node (lf 8302034753247350751392) (lf 7674566191972782178324) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131661) (lf 1008892085552283676) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7305631303900850290696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257893) (lf 7231871356900223533078) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161191059) (lf 981879285827190828) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8412580088802280210486) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8191264170624869285896) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307161204) (lf 7674584212968361459744) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 51129505521677) (lf 15436144742) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197744801) (lf 8486457149184428113996) (lf 141300197744801) (lf 141300197744801)) (node (lf 999919527894007962) (lf 1044926382410612748) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 8781623046772594769956) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 891820490707484740) (lf 4630618117)) (node (lf 15235113123) (lf 136347495776280) (lf 15235113123) (lf 15235113123)) (node (lf 15638077577) (lf 7231754255613330292744) (lf 15638077577) (lf 15638077577)) (node (lf 1876069) (lf 7969759133148945661972) (lf 1876069) (lf 1876069))) (node (node (lf 385055) (lf 3441023) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 100067101294636) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8781388844198808289288) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 972878684648833046) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525670533) (lf 1116992772206690358) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287311014) (lf 119858981978166) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967005335) (lf 828743704692031500) (lf 14967005335) (lf 14967005335)) (node (lf 761917) (lf 882806692772347936) (lf 761917) (lf 761917))) (node (node (lf 720662262378037388) (lf 981870486713761816) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 1026932872340865100) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 909828289194442764) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 909828290939273254) (lf 3211553) (lf 3211553)))) (node (node (node (lf 188423) (lf 3408225) (lf 7969876249829001691198) (lf 188423)) (node (lf 3691307043) (lf 8412535038512355262492) (lf 3691307043) (lf 3691307043)) (node (lf 8043708269824413548682) (lf 7453151213295266594824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062977070778040484) (lf 7453367392674450538516) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695903) (lf 112155286503435) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 918828889097732140) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 7453250292487068925960) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407076245678) (lf 7969903249436533407766) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 18143619768341) (lf 112159515033676) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362575901) (lf 8265060184905422045248) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769369) (lf 7674521151578461880332) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 1044949473497317408) (lf 3195139) (lf 3195139))) (node (node (lf 10805829787) (lf 864791188308672536) (lf 10805829787) (lf 10805829787)) (node (lf 11953940561512599404548) (lf 1008922871877861460) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025195727) (lf 8781559983183671934988) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391789) (lf 8191291208715307974694) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 999900284157935664) (lf 286731)) (node (lf 87045020344130017658339344) (lf 1026932871938015256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1468216364241534982) (lf 14630600794) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 123710025179345) (lf 6125012668180596998164) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 3506539) (lf 1044953874765119568) (lf 1400971)) (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8781325793804024987656) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143526567) (lf 7969714098252183502870) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 1026906483658555399) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 9150593961442522431532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 7969849198544423469064) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 7453250302382673575962) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 14630469643) (lf 14698127515) (lf 14698127515)) (node (lf 35738356260897) (lf 123158187999296) (lf 35738356260897) (lf 35738356260897)) (node (lf 12765570287405265141786) (lf 7969714092754625363980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162383) (lf 1044931881579446308) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342667) (lf 1044953872617635888) (lf 1597579)) (node (lf 1008911880453062800) (lf 1026943867054456856) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027382921) (lf 136354877866086) (lf 14027382921) (lf 14027382921)) (node (lf 9445746396616225063072) (lf 7010501419716539875348) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 1026906484061798428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465223) (lf 1044923083607244808) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 8191102048734865047574) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 945840594210685075) (lf 11543830572) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 1044949471886704648) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775456441) (lf 828753601639006240) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85837127663781805736280076) (lf 1106026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197630113) (lf 8265123241897275113548) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241869901) (lf 7231889365801174908940) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 7305676356389798494246) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000343173) (lf 3342681) (lf 972886383511928902) (lf 10000343173)) (node (lf 6778363941) (lf 7822194192156302082076) (lf 6778363941) (lf 6778363941)) (node (lf 1044949476048404616) (lf 1044912088490803208) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 13134604253569890156580) (lf 7453277320681902964756) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1187979) (lf 9059893259) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907596) (lf 8043645201829859950636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 7010510420318724866056) (lf 14966972615) (lf 14966972615)) (node (lf 1957999) (lf 7305766419586253045782) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1008911876090232843) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1008906379203444790) (lf 12953526455) (lf 12953526455)) (node (lf 16577716375) (lf 7453151215494289850380) (lf 16577716375) (lf 16577716375)) (node (lf 1941725) (lf 972878685319921696) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489035404) (lf 85769020735512) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624729795) (lf 126457528238156) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 7453340366678639755276) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 127555698212902) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1237127) (lf 3539297) (lf 7969930293024530235454) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 8043645193033766928412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 1044916486537379848) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 1044943975133790228) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 119852807421963) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 8265096202707324796972) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 7010555456314998652936) (lf 123709085556881) (lf 123709085556881)) (node (lf 974931) (lf 1044949472826228758) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 981901276059746388) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356211759) (lf 112163071557696) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 6272586616372495335436) (lf 15101272277) (lf 15101272277)) (node (lf 3326211) (lf 1071984265401319456) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 1026920777309929496) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 125358553464916) (lf 15369543875) (lf 15369543875)) (node (lf 14967070879) (lf 8781623033578455236620) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 1071984265803972646) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 7305766433879904206896) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1117004865827602456) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106338197510) (lf 125359358771296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 141302345490593) (lf 7674539170375017906196) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 1071984269159415896) (lf 80999653353768227677749252)) (node (lf 96218878664867) (lf 8265123215508996046876) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724033677) (lf 6272586614173472079880) (lf 114912724033677) (lf 114912724033677)) (node (lf 135805189808295) (lf 6125057705276382412822) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7674638256168252833928) (lf 10470088732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995944592) (lf 9150611975841031946284) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632900) (lf 7674728314962298044424) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 127555698114586) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043492070650799079562) (lf 123152416636939) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187619047702560) (lf 1035933474525855808) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122610245066955) (lf 7453223273088327909388) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 7305766427282834440228) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 882809992917844030) (lf 7158066364012550996100)) (node (lf 2886000675) (lf 1117015860944044056) (lf 2886000675) (lf 2886000675)) (node (lf 14564335813) (lf 909823889604427824) (lf 14564335813) (lf 14564335813)) (node (lf 6778806339) (lf 7453232284685629177876) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046286980775231620) (lf 3416479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 10469851164) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 828752500516749320) (lf 6375989323) (lf 6375989323)) (node (lf 13355938164155175485482) (lf 7010555464011580047382) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46731190542357) (lf 1116987273641295883) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 112162400469046) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564352151) (lf 1071984263790706696) (lf 14564352151) (lf 14564352151)) (node (lf 136904835801273) (lf 8191102054232423186464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223397517) (lf 16644104312) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231053472) (lf 119860458373196) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6510321693) (lf 1044928581433901068) (lf 6510321693) (lf 6510321693)) (node (lf 3277083) (lf 7305703377987562766374) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 127556906319946) (lf 11074117765)) (node (lf 125905692565667) (lf 8486276978811053899804) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 5903624711100845686792) (lf 1663051) (lf 1663051)) (node (lf 128108474425541) (lf 8781442893991406600212) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695889) (lf 136348502523915) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 7674593206973476683784) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 7453367393773962166294) (lf 7449927759) (lf 7449927759))) (node (node (lf 10256524826167014998022) (lf 12886040640) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261814) (lf 125356540198966) (lf 136352328261814) (lf 136352328261814)) (node (lf 1108007568621060246) (lf 1044916486805815308) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 210014640652350) (lf 7969849211738563002400) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 4228128799) (lf 918828887084204056) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8265123246295321624660) (lf 15235375299) (lf 15235375299)) (node (lf 53332690034767) (lf 7453376395475658784780) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408169) (lf 7674701309857208188966) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1677795333) (lf 3457381) (lf 8781560013969997512772) (lf 1677795333)) (node (lf 819750800901554310) (lf 864776897476165660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 6124994647185017716744) (lf 51132458688581) (lf 51132458688581)) (node (lf 13208400242012121219110) (lf 7969930269934786052116) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 2214731785) (lf 123154631229464) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 116559775957036) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 7969786148149640167432) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1071984264730230806) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 116555346771979) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309023) (lf 8412670166292385923136) (lf 4228309023) (lf 4228309023)) (node (lf 16711950553) (lf 7453178237092054122508) (lf 16711950553) (lf 16711950553)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707))) (node (node (lf 14966579351) (lf 1116992771199516696) (lf 14966579351) (lf 14966579351)) (node (lf 14295867589) (lf 14227947604) (lf 14295867589) (lf 14295867589)) (node (lf 53332690018385) (lf 6124994653782087483412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522871) (lf 127555698245674) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 7453376415266868084784) (lf 1335429)) (node (lf 123705863938193) (lf 116555346771992) (lf 123705863938193) (lf 123705863938193)) (node (lf 15503843527) (lf 15033253984) (lf 15503843527) (lf 15503843527)) (node (lf 123709622460577) (lf 828750302298767380) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 783720904639398026) (lf 119857237147676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707854109071898132676) (lf 6125039683181291503624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076843046387410583718) (lf 7969732112650693017622) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 918828887084204039) (lf 1812127763) (lf 1812127763)) (node (lf 1507492) (lf 136350985551916) (lf 1507492) (lf 1507492)) (node (lf 102762974726248130400518164) (lf 8191246156226359771144) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 1044953871141240858) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 15301927012) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 136352327729216) (lf 106115691389089) (lf 106115691389089)) (node (lf 999920078253867210) (lf 7010510422517748121612) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326229) (lf 7969930278730879074340) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 972881985465417790) (lf 2483101701)) (node (lf 11476967587) (lf 126450951569432) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 5534653800828964536328) (lf 14564237449) (lf 14564237449)) (node (lf 15369789603) (lf 1044926382947483668) (lf 15369789603) (lf 15369789603))) (node (node (lf 253963) (lf 3539325) (lf 253963) (lf 253963)) (node (lf 130303739125925) (lf 7822239236948668891180) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449862223) (lf 7674584199774221926408) (lf 7449862223) (lf 7449862223)) (node (lf 7315742765) (lf 855785094336987158) (lf 7315742765) (lf 7315742765))) (node (node (lf 10537312403) (lf 954863182198259723) (lf 10537312403) (lf 10537312403)) (node (lf 105015642742935) (lf 954863183674900534) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577667271) (lf 6051198665889813790732) (lf 16577667271) (lf 16577667271)) (node (lf 1121531562716496056) (lf 7674638256163890004000) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88521223348365) (lf 819740897712504856) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 1008918473831350348) (lf 5033730115) (lf 5033730115)) (node (lf 15101305051) (lf 7674638245168773726220) (lf 15101305051) (lf 15101305051)) (node (lf 3473693) (lf 8781442903887011250214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 127557845844056) (lf 13221798021)) (node (lf 125905692565637) (lf 7527091322972686172188) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 6493920521460625080328) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307766132901) (lf 7305766418486741418004) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302663) (lf 100064618266648) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 8781397851398063046664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040902830) (lf 7969885235038023893014) (lf 16040902830) (lf 16040902830))) (node (node (lf 10671546515) (lf 981896878281670732) (lf 10671546515) (lf 10671546515)) (node (lf 12752076954) (lf 12214681654) (lf 12752076954) (lf 12752076954)) (node (lf 1777753) (lf 6272568601973985820684) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 1044943975939096608) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 1035922479140667416) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 119860995244116) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376087631) (lf 7674755338759085572108) (lf 6376087631) (lf 6376087631)) (node (lf 3162411) (lf 8191246172719034187814) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79174032212100) (lf 3408231) (lf 1044949476047454278) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 7010438362724686807048) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643271) (lf 1071984264596013076) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5436088337) (lf 9329000472) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 8486484153190006341676) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 882806691161735176) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 7305631313796454940698) (lf 1859795) (lf 1859795))) (node (node (lf 10330573015638421438472) (lf 1117009264881107028) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953575583) (lf 8412697187890150195264) (lf 12953575583) (lf 12953575583)) (node (lf 16711885013) (lf 8781343810401557757964) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7010528450110397169700) (lf 3260681) (lf 3260681))) (node (node (lf 53328528793625) (lf 1026926274868150296) (lf 53328528793625) (lf 53328528793625)) (node (lf 14295801989) (lf 8486511200076538052698) (lf 14295801989) (lf 14295801989)) (node (lf 53332287299617) (lf 7010438369321756573716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 8191264189316566958122) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 882806693846089776) (lf 286725)) (node (lf 53328528744465) (lf 954875276826345496) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182341) (lf 125358956118106) (lf 125908377182341) (lf 125908377182341)) (node (lf 12986944727638820388896) (lf 8191029990041315360788) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 614411) (lf 3391851) (lf 1044953874362466378) (lf 614411)) (node (lf 162730942447652) (lf 9150503880653881835548) (lf 162730942447652) (lf 162730942447652)) (node (lf 121510062301387) (lf 7969669054559328321544) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805324288199) (lf 828750302432985110) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940557) (lf 918820090991050763) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 8486511174787770613804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728707) (lf 127555697967112) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 8781370839695903424538) (lf 2023543) (lf 2023543))) (node (node (lf 10671595675) (lf 119855827992666) (lf 10671595675) (lf 10671595675)) (node (lf 864796144030826654) (lf 8412724209487914467392) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955625000986) (lf 7305631306099873546252) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3260685) (lf 7453277329477995986980) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3162443) (lf 7969930285327948841008) (lf 1597575)) (node (lf 1008911880453079196) (lf 119853881704472) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13356277897) (lf 1117018059967381604) (lf 13356277897) (lf 13356277897)) (node (lf 9445746397716005191840) (lf 7969714097152671875092) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112710479093893) (lf 3473785) (lf 112710479093893) (lf 112710479093893)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7674566185375712411656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712016103) (lf 7305658333195195957270) (lf 16712016103) (lf 16712016103))) (node (node (lf 10403111059) (lf 981879282806915083) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 8486367065097252634678) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217476) (lf 8781559980984648679432) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1693419988264583256) (lf 7969732118148251156512) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85835946946058649289785356) (lf 15435874315) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115288670369) (lf 954875278302806092) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810525) (lf 8781397853597086302220) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 1044957170347261988) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 909834889216999492) (lf 4630683653)) (node (lf 1017906985415508131) (lf 16643981336) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15638143113) (lf 7453115184498247565320) (lf 15638143113) (lf 15638143113)) (node (lf 59930162274341) (lf 1044928581970771988) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 647199) (lf 3473791) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 9150404810258172526636) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 6272640657369000624136) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 999900282413105174) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474325) (lf 954868679756480519) (lf 14295474325) (lf 14295474325)) (node (lf 1107989974287310998) (lf 9150566945342316298294) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 14161600663) (lf 7010429357724455305228) (lf 14161600663) (lf 14161600663)) (node (lf 1711431637323710524) (lf 891813892027105312) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 990879889489084564) (lf 1008892084880637976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624713411) (lf 125358016593996) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 936849886958714892) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 936849888703545382) (lf 3244321) (lf 3244321)))) (node (node (node (lf 319495) (lf 3440993) (lf 1044942878440718398) (lf 319495)) (node (lf 3691372583) (lf 100066027552796) (lf 3691372583) (lf 3691372583)) (node (lf 927853687049044106) (lf 7674512142180183867400) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1044961022799544484) (lf 7674728321559367811092) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1695919) (lf 116557292929048) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 112161729380396) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 7969759126551875895304) (lf 15101206735) (lf 15101206735)) (node (lf 958563) (lf 1044946174291296278) (lf 958563) (lf 958563))) (node (node (lf 13745439023113) (lf 13691314252) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 8412634137495366893632) (lf 4094009373) (lf 4094009373)) (node (lf 1549291054346960920) (lf 7969669056758351577100) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3227907) (lf 1044953871543894048) (lf 3227907) (lf 3227907))) (node (node (lf 10805829783) (lf 918834384642424856) (lf 10805829783) (lf 10805829783)) (node (lf 11953940565910645915652) (lf 123159530176596) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15101321423) (lf 7969930265536739541004) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 1044949473899970598) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 127555698294832) (lf 548875)) (node (lf 87046200935750735069642768) (lf 1035940071326973976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12027736546106338197510) (lf 1117012562409242714) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123710025179297) (lf 6272586620770541846548) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 3285391) (lf 1044957173300052048) (lf 1663115)) (node (lf 10994466657705893576714) (lf 8486457122796149047324) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 5903651732698609958920) (lf 112713566560397) (lf 112713566560397)) (node (lf 127008828350631) (lf 8191075027137100775446) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 1026906486007955484) (lf 11879587985) (lf 11879587985)) (node (lf 105564995961004) (lf 8486529189186280128556) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1044939576281907208) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 7969759136447480545306) (lf 974951) (lf 974951))) (node (node (lf 10671579283) (lf 14630871130) (lf 10671579283) (lf 10671579283)) (node (lf 35738356162593) (lf 8486529200181396406336) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610379350219) (lf 1044923083875680268) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211535) (lf 855785095276511268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3391821) (lf 8781623053369664536624) (lf 1335443)) (node (lf 1335331) (lf 1035951066443415576) (lf 1335331) (lf 1335331)) (node (lf 15638143175) (lf 16643981418) (lf 15638143175) (lf 15638143175)) (node (lf 1859683) (lf 6494001592850987663380) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651596) (lf 125354795368476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6376005711) (lf 8781370829800298774536) (lf 6376005711) (lf 6376005711)) (node (lf 13355938164705535475786) (lf 1044926383081701398) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1220629) (lf 11543085067) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 8265060179407863906358) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573102740) (lf 1044953869933281288) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905775325369) (lf 7305658338692754096160) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663780156267462668) (lf 868363) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 869299194036617376) (lf 8412697194487219961932) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6241869853) (lf 7453250294686092181516) (lf 6241869853) (lf 6241869853)) (node (lf 3162395) (lf 7453250308979743342630) (lf 3162395) (lf 3162395)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 127556637884486) (lf 11074084997)) (node (lf 6778298373) (lf 8043555121041219354652) (lf 6778298373) (lf 6778298373)) (node (lf 1044953874094915720) (lf 8781280757807751200776) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 107598678076771388835266596) (lf 7674638249566820237332) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1187975) (lf 85770966892555) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 7231871349203642138632) (lf 16040714439) (lf 16040714439)) (node (lf 7449960551) (lf 7674701301061115166742) (lf 7449960551) (lf 7449960551))) (node (node (lf 30238247673875) (lf 1026926277485690944) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 16577519767) (lf 7674512144379207122956) (lf 16577519767) (lf 16577519767)) (node (lf 17181802716) (lf 999900283084193824) (lf 17181802716) (lf 17181802716))) (node (node (lf 1302559) (lf 10469212184) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 13691076684) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 7969849200743446724620) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3375461) (lf 1044949475510583358) (lf 1368199)) (node (lf 100617059360931) (lf 8265006121918684200988) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 8781316786604770230280) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 7674755343157132083220) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 119856096296984) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 8412670155297269645356) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 7305703361494888349704) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 1044953870872805398) (lf 974899) (lf 974899))) (node (node (lf 48929945346057) (lf 1026937272333533268) (lf 48929945346057) (lf 48929945346057)) (node (lf 35738356211743) (lf 9150503900445091135552) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777877) (lf 828747003226963980) (lf 1777877) (lf 1777877)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1035927976698888216) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 9150611997831264501844) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 1071984264059142156) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 7010555475006696325162) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 7674701315354766327856) (lf 1106053)) (node (lf 123705863954589) (lf 981901273039798296) (lf 123705863954589) (lf 123705863954589)) (node (lf 1630403) (lf 1035951066711900256) (lf 1630403) (lf 1630403)) (node (lf 123709890961617) (lf 7969687075554907602964) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000833945388945089052676) (lf 3391859) (lf 1071984269562069086) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 8412697168098940895260) (lf 11745468587) (lf 11745468587)) (node (lf 121510062301325) (lf 6493947543058389352456) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394310) (lf 6493992586751244533782) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1204243) (lf 10469212171) (lf 1204243) (lf 1204243)) (node (lf 3691405347) (lf 126455380754476) (lf 3691405347) (lf 3691405347)) (node (lf 102762974726248130400632852) (lf 7453376393276635529224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2040055) (lf 7453367395972985421850) (lf 2040055) (lf 2040055))) (node (node (lf 1286173) (lf 15033491552) (lf 1286173) (lf 1286173)) (node (lf 1441187619047604256) (lf 126456722931776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245066907) (lf 1044925282898968588) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 7674701308757696561188) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3260753) (lf 891817192172601406) (lf 1089541)) (node (lf 3422871587) (lf 1035953265466703896) (lf 3422871587) (lf 3422871587)) (node (lf 15638077637) (lf 999895882152001584) (lf 15638077637) (lf 15638077637)) (node (lf 7181492323) (lf 7674593213570546450452) (lf 7181492323) (lf 7181492323))) (node (node (lf 139275) (lf 3441021) (lf 139275) (lf 139275)) (node (lf 97318390292621) (lf 1116978477548781596) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7010501413119470108680) (lf 7449731147) (lf 7449731147)) (node (lf 1941613) (lf 7674638250666331865110) (lf 1941613) (lf 1941613))) (node (node (lf 10182728842672787832836) (lf 1116987274916986924) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107859607) (lf 8043735279319965663286) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054535) (lf 5534689831825006821388) (lf 14967054535) (lf 14967054535)) (node (lf 1153058410315186392) (lf 1044926383752790048) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 121506840682651) (lf 16643981323) (lf 121506840682651) (lf 121506840682651)) (node (lf 1153027619828400288) (lf 9150566957436944203852) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 6241820749) (lf 828759097855049740) (lf 6241820749) (lf 6241820749)) (node (lf 3326235) (lf 7674638259462424887334) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 1071967774337515594) (lf 13221601413)) (node (lf 15369281699) (lf 774704904928591900) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 6051198663690790535176) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108474425509) (lf 855785094202769428) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302667) (lf 85770966892568) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395921) (lf 7969741112153366380552) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 7674728322658879438870) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256632912558071889926) (lf 1116998268757737479) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819194011) (lf 9150611981338590085174) (lf 12819194011) (lf 12819194011)) (node (lf 1108004269683425430) (lf 8781316788803793485836) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 210014640521278) (lf 1044939577892519968) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375612447) (lf 954857684640038936) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8412697198885266473044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338139) (lf 7674737324360576057356) (lf 6510338139) (lf 6510338139)) (node (lf 3424553) (lf 7969849215037097885734) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677860873) (lf 3506533) (lf 1071984267817238596) (lf 1677860873)) (node (lf 1035923583015338118) (lf 105563585773596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 6272568599774962565128) (lf 59928551710789) (lf 59928551710789)) (node (lf 13208400238163494748198) (lf 1044949472692011028) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 3288473609) (lf 125353386082328) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 9150539918246993887276) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 1044931879700398088) (lf 5704933443) (lf 5704933443)) (node (lf 13651122103079349665842) (lf 6125039693076896153626) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 48930482233353) (lf 116557561544788) (lf 48930482233353) (lf 48930482233353)) (node (lf 11732417495893667069982) (lf 8486457142587358347328) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 2040025) (lf 7674539165976971395084) (lf 2040025) (lf 2040025)) (node (lf 3178761) (lf 7969741127546529169444) (lf 3178761) (lf 3178761))) (node (node (lf 14966841503) (lf 918839882200645656) (lf 14966841503) (lf 14966841503)) (node (lf 15369609413) (lf 1117009263874359380) (lf 15369609413) (lf 15369609413)) (node (lf 53332690018337) (lf 6272568606372032331796) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178813) (lf 7453367404769078444074) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 7674737344151785357360) (lf 1597573)) (node (lf 123708011454621) (lf 14227767320) (lf 123708011454621) (lf 123708011454621)) (node (lf 1892551) (lf 1117015860944126048) (lf 1892551) (lf 1892551)) (node (lf 141302345441441) (lf 7231844334202947633172) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 9150566931048665137180) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 6493974564656153624584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266164902) (lf 8191093041535610290198) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5570224147) (lf 918828887084204043) (lf 5570224147) (lf 5570224147)) (node (lf 1507476) (lf 7527136373262611120182) (lf 1507476) (lf 1507476)) (node (lf 117112149942421) (lf 8781541966586139164680) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023607) (lf 1044957169676173338) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 15301640203) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197744825) (lf 8043735291414593568844) (lf 141300197744825) (lf 141300197744825)) (node (lf 999920078253867162) (lf 7231871351402665394188) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8191291207615796346916) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 999903583229689918) (lf 4630585349)) (node (lf 15235063971) (lf 15435874328) (lf 15235063971) (lf 15235063971)) (node (lf 15637979273) (lf 5682227753418909384712) (lf 15637979273) (lf 15637979273)) (node (lf 15504007363) (lf 8781397857995132813332) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3359103) (lf 385035) (lf 385035)) (node (lf 130303739125901) (lf 8043600165833586163756) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448523) (lf 7969732104954111623176) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 882806692101259286) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 981884783385329718) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505322647) (lf 116560447045686) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564253847) (lf 6124985642184786214924) (lf 14564253847) (lf 14564253847)) (node (lf 1153058409375531192) (lf 7969786161343779700768) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 121506840682645) (lf 864776894657298456) (lf 121506840682645) (lf 121506840682645)) (node (lf 5570601027) (lf 123158993305676) (lf 5570601027) (lf 5570601027)) (node (lf 14832853205) (lf 1044931879968833548) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3318163) (lf 1071975470918910040) (lf 7231862348606289805445)) (node (lf 15369281669) (lf 7822239228152575868956) (lf 15369281669) (lf 15369281669)) (node (lf 120410416455883) (lf 828743704423596040) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108474179749) (lf 7674701299961603538964) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433735) (lf 100059182202891) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 1513262256791076880) (lf 6494019600652427411464) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 131407076245678) (lf 8191246163922941165590) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12282159251) (lf 1008918473160097803) (lf 12282159251) (lf 12282159251)) (node (lf 1392794) (lf 136351656640566) (lf 1392794) (lf 1392794)) (node (lf 66526963769429) (lf 7010438364923710062604) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 1044946174962384928) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 94565113888792) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 9150566961834990714964) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376087583) (lf 7969903243938975268876) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 1044946175365038118) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1138699) (lf 3424615) (lf 1044953874094030918) (lf 1138699)) (node (lf 3288653861) (lf 8265060165114212745244) (lf 3288653861) (lf 3288653861)) (node (lf 51132458639373) (lf 7231799291609604079624) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608643239) (lf 1044919786011836438) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5436219409) (lf 1105944) (lf 5436219409) (lf 5436219409)) (node (lf 3288719405) (lf 981879283881033772) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 891813890416492552) (lf 14698586323) (lf 14698586323)) (node (lf 16510632146) (lf 7674566195271317061658) (lf 16510632146) (lf 16510632146))) (node (node (lf 1269787) (lf 1008926169741606923) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 8486484164185122619456) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711950553) (lf 6125039685380314759180) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 1044928583044513828) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293663) (lf 1035933474257109016) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369543813) (lf 1008926170412744794) (lf 15369543813) (lf 15369543813)) (node (lf 12986944728738600517712) (lf 7305586274501646270484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 1044949474168406058) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p39746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8923c6c0cb0f1a1e44456889d0eee207c03c8009081911b6047846ca43f01bc17580e8a42f076c0419216a43b035490dc0e70621486617c86e0a42f04741948768a42b0354189520da41a11b2909c0390131484625580632315103e031840ea41f20c426d520d804e03a2905c2f50dc11e5e3cb80caa41322743b3415580c605ac0aa520781a2038c18850d78bf2435a902c77b1069480e3c680caa3eb47d40655201828e14b244bc8b5112e1bda8ffc0e501c61b828fec5f909bd47ee07280e323f31a1437251f780c605ac0ac51f58f261ffe44787fea3e703440718312a3e30a7c18651ef8f461eca8bbc015019645dc3b24817913a205a8f6c12122bd20964018824a337466c06551eb8f1e032a8bcc0cb22f2060286bc0cb09be435c3c651e98076018c07a819900f21e6409b517d847645f28f3c06301da025403c91e58ef61e128abc06f22ad0a3e042828ea3c7043c1d391d8a38f1c048e351e186c60c0c1cc51df8f461f1a8eec06b009a454a8e0c06b2381476e08783128fc720e4401878a8f131f8c42f8788a3b30bac18951d7820a0b0418651a38112041416091a2a3ab228c404476f8ede20e28e9c249064147461758274a39f1c948e6c747114222d445947d991261f628aec0cb22ba01e28e5c0d101ba46028e4c41f0ab51c9e38084f50ac616ac39347718ee2210a8abc2eb22ad471e3848724a38b230c428c8b510a1228e45288a28f2b1e5406551c3825e0c7a41ec8b5107947060859180a37f15b429451bd843e0ed28adc10322b546ee017801b04c20c828dcc4c50dc11e663cc88af0ef146de02791aea36b134437051b3898a03a28ccc101233146c617d86e0a35f01ac03e80d50dc1457e03681f322bd1f4603387930fa2032c36a826c8fbf0a4406591770fbd1f7645687dca35b08d4337826c8f9f22743e751ab8f8e1dee44e877aa35301940aa51a7820201f23b4c0650ed14696088861d04551e0e4578782a1831d5c45fc747218222fa8d1c0550159468645787dea33f087c1db519d8196025c8cdc78d115a1e028ccc089009602b28cbcbf3147e158c6165195904a1dbe065876f0f2d464e3c880caa323032c2078791231f227440f47d38fa6217c411518d837a088a8c5c3c10829462658b86cf1631461e51f91858d9e290a183c3070195460e0d9831ea303013403e517f811e12fc07447eb8fd6032a3b5c76b01951e8e44e87a28fd71e8c44e87908ed71e4c87c81528ed3032c3c887690f46056a183c795060e1dac3f5515b811206f48ad479f915a1e7a8b8c06522e145768ae8776a2fb0bdc037833104e91ed644787b4a2f70bdc1a447b1915e1ec240dc8ad103545e63d89177915e1e3a8bac0cb22ba1f0a8b9c0d1061945c608e916f81961e443b487a302a945b609081628f4b1e9444787d0a2d71e7c4568776a2d3083409b91678f8a45964578798a1e3023c87851638ed61f4a8b0c8c3110f22d4443515f8666058a8aec8ad0f19456e02980aca2b301bc17b9157847609d28aac06f05ee08ec13b50a98e121d548548722a2a7042403e50ab8e1242aa8a8c3f50feb172c29347738ee61fd28a7c5710e75453612186fea22f173c88b514b8afa452635387368e4f145c42187270ee31dc445451478b6a080c30040a18142129a8a2c70b0e451dd644f8775117e450e3848756a2831c641a7873aa27f1c643ae83510e7544f68798034a277201489cc775117e44ca89bc23d00aa098289ac4fd0ae244ba899c7110ead44c627e85cd225f051c29447ed91821fb2896c1f7070d44ae41e88b510c944a62e0874ea24f0d3c18f489991321bda41fc8a5107d1eb63b887aca24b016413051239076213e460884ea243087c316511f8dfe447601780310c85446e2e780a1043a072288cc24505ea0a7288bc21b0142072288ac2f10539444e39185ff2223228c4528866a21f198c3a68526a21b1c441b8832ca21708f41af510986b60d7c046823d05e60a72883c06b021601f2882c74b0b8a089c11281e9076115661e68558a207023c26383cd08d9440633e86fea1ff034406a85ee8ff722b43fd50fd81aa039411240018012001400084ad081a055487dc82121f3223c3d246878cfa1a1c37f50f781b6038401a50f58e8e21cc45288b6a1e708fc37f50f1899211b2877c7170e6d43b626880e8a1d7171c25150e98df21bf42aa50e78eba1cfa872c7150e79438e08490e180d601f242cc8ad10b1437e090814a845b171c2534227845a034411350dd8d921d3a86dc10f074e0c4a86cc4d91036435e4568830a1ab0bbc3714559811e131c23245538ab21bec2a9461b8c42186c3a746118c2218243a750d383d6088c112875f0c161d3a866c08f078e4332868c1eb0c26433e26185eea19b121425f8464a1971d1c1c988b3116a201a864c25f04ae00d2863c70d0aca1c9a6afcd5f02da373a862c5cf0e9d430e2d684570d7616143a3884f2183230445850bf8e021c9432590bd914221c645a8870a1770ab485cc7470fce224c45c50b78d9242d62e3874ea16716b422b858aa16316a42c350af89ce13bc07450ad8e021c2435086cd21571c943aa90a9913e429e46088bea14b04ac0ca50a38e021c3439350a196f60d8c57a509f86ca0d9c56b509d94ee0d8c52c509b8a02140c01a427d84820bc413e509984d60a1a391c7010e45) (ReplayFast.packedGroup 6 0xb641c78376a5f70b641c7879510020dda97cc0f108f2011404c52f781e24bd623c804511814bce2e481cca5e300fc20a92efa45601e2976cde50cde3752975c04b015d4ba617792e7898a1b7a972c5eb0a0a1672971c6c90949165e2cb90a48c57035406986e08c4b18ac3a58624a5c302543e2820ea5bf07b40b152dd83be0ca40a952db8a0a16f42f1859c9a4f1f848c784130cda19bc693520385ba08d490152d981e6011423e8098800f1e0c8d08006a5af079c1d0822aa5ab07a411552d382260c42772c6430dfd39c61d3915b05820c72700ce0102ce05d47724e019c0205bc73852d18112072a1e7c3d1079e1bfa967d15b037a014c16292cea2f3021416f9178a59f070c30d92cb044d4b36176839b25854b2e1d6874ea4f30b1493c52c99116214c2c252c787521d3a962c4f50b094b0e0898312a583043c1d08312a57f12bc41352bd820a0c4a95dc61304554ae601c847d256f01e495ad1e5012d4ace0fa8162a563457c00d90e0a55f006487052ad85de0c32922c06d24894aae0718222a5530e84953c2ed23b54a961709192a5470e6c950c2ed06254a7e1be80e8a53b0bb40fb9236a1db07dc876529b8ade13f48a852998bfa136294bc3bb081949ce0f9806d24e54a5610780970f8b1e0c3e2529389a248a2876c2fb21d94a4690284d8a51f11f404b528d821a4382945c2a524054a262fe820ea50f1e7c8d44497858e1d3a0e1c1070386125c0575285a1e609828efc5f7041e477c8d4520f904e483a941c5130271349e693922985f61b8a692c4a9095e12b42588d251a2e349c0fb807124514a068d491ef030549861529261247a311a93fc04f21c149f61dd8414a4f7186c1155279893202c293bc1f322d949d64078746a4cb07a411152519062136291cd0f50c9d48c636290c4a4530bec0744007812a001c14852178f3e0552909c107092a02c2901c0950f120a428fec111044947a63a3880f0729479e1e583c90dfd46b602a82c7093602c28c5c1dd104d460602690e0a20b04740ad509f80a606f4932509d8e3e0d123e9c7d30829230604092308fa30b943e848bd896648a245dc0f909b122e625791fc916f0b8c90b48b580d246b2458c4b5231522be08d91e8915b02048f348a58b9a441244ec1d324a12266038923882ab074c0aa440f895a103a449c081242501e603180788c9b1c0c326464f8e06193a0c0c0830301026604080988523021414841838106060a0c2c083030910460348410812b020404a445b810e116a206c069081910560348414882701a4209426d80ce09b20adc06502b5055e032815682b301940ac415380ca054a22cc08708b1025e04080968137020404d45198e0a146228ec7050a39146e382851a8a2f1c1428b47258e021c92394c7010e5114563828514852702141494891a13e4272328c7030ca1192638186488c971c0c325488f80da4602445c8a5113121fe452887e8fe322943f847d7914a1f5a3d5c8a50f5521ce452887290d722d4458482f916a20ba3f2c8b50fc91eee45a87ba8ecf22743b34849913a21223cdc89d0f35209e45692028ec722b43b14811915a209a407c811101d1fa640887e88fb720443ed47c190221f02434c86b10d1215e4358856908721ac42147bf90d61efa442c89311152206449888090eb224c43a47f791821fda43dc8c111092186460887a9007200c448485f90062182426c803109920e640188389033200c40c47cd90be1f3242ec88f10b9212e447884a8f93223c3e44765915e1d9240ac8af10291d1e45e8746916722ec3a348b191661d1a44dc8b10e8d225645c87468ff322dc3a346f791361bda3fbc8950ded0da63fb83688edb1fe41b440158eda00523b3c76700291d963b280148ec71d8c00a526b83a249aa8e8c06f23a1452e38a914aa26b173489a514f8e2e453a88cc08d22314456046911488cb023c23240b5811202d2058c089016109d6037827488cf023c233446b811e11aa13cc06f04f109de037827684f701bc13d429d811a0a720b1c06d02c502be04480ae815b022405640b3811202ca852c08b21490656045819484fb01bc13e527385f646ca938c6c50e9d49be0bb820ea4db079c8b6c06d22d949ae041811b03320602934c7610e9d1f9e44987e6a4cf0eac3a786c504c149960818089015e02b4112925f044542d63af90b4a4c701b40f38162a1df15dc8774e239c46066c0cc8d4c9c4736240ce8e22a4c30a941508d94a2a701b40f39152a4bf1d7c85b525d8d9212723fec7a30ff9496e2f792598a0a168a400c85f1001495e3a583b0905b200c41652558f021ebe45687aea4a7020407882a900860252928c11902ca054a927c0310811493604581f1246d492e0268320a49310c434b52478a521022922c1e701d1490e11d8260a483107c2ab523f85ea1b923c9c34b06a9032e3c980caa34f012c03591a6a47b013c871523b809e441a904c0152412025291cc113098203a291bc113246b130c0745233821601f2904d2090f0901f6012801d00f948c68cd8098a2a7058c00d9152a45f0bbc189521989964862916c0850ed148ae40d8776a453018c043919524211e3e3c780caa44f174c2ad478f90521e3a912d1df042142ae38090aa97fb2ffc3678bfca447044c40f5221903a20a64578828903f023417480e888d3023c2344791821e)) (q (ReplayFast.packedGroup 6 0x17148df4dab9fde0aa46d552af819a4aba9f0c2a7054236e29efc5bb239d3e0e6c982a51f054f7638691cf8e02473a9ecc5c9043e07229ebc7f911461ca29e1c4570d5d4efe2b0938b89ea145a99ec08f011616fc99e537588ae1aca99ec4ff0b4519ee33d86fea5df0b3406c92eea65318cc32552ef819a0c4a945c25b059d498699486b0917f22fc3aa520993621af4498520393421ae44d851e585860c428e6c5d70b0d44be047808b24b140be01c807923ca224a3b8c7710a2d408e01480d702c535de0cf81991aed3fc606c80cd06213ebe99e87f89f5b4dd428a4eb18e024c7a6c6c19d1b193936178824104ed39168b581529c830bac6d34e3f80ae02c271ac6bd0d9e21ac4618d1e9c17091437f4e018dfe09141af4df790a221943004da7847609da6ccc11309e1359e03382310ec5349e33784129a4b021c25a88269a47041415b80b09a3f1c3c3aa4d17821e07a40744cf9874e0c3a674c10f19cf07ac0744ce385d20c4266fc633217d334e85e8724998f0d8c1ca4c83882e00d2377c06d0ddd31de282933298cb17242b684fd225d318e319864e989f4f24074808b06bd30f623984711a91001e0038354915b1c0485183632399001e9c5871703d208ac11185750e4217c41af808b02fe06cc0da818d0312498c1c380e705ee0bb417d92030aae154c27986fd0a0e13f430986a108da4ef400388ad19de31e466f8cc919f2317467a8cf10cde05a43568a3c915b154c2e9836b1b7a22b49f08c3d0076313c8178ff10d5a408a627c56927b201e261ece4d1caa1ab472048ada7ae37e49df8e50800f07a411586130ba60e1c17d82ed05ee0b4c0738223032e0dac0038c3d189e36f463182831f5e38d44568da098c7318c35682831c7e369c456c03b054a22b2631c2831b323eb401c83c10966316e977840c989f30f462d8c63189e33a46638ce30cde28fa627c065010e1ab46278d1f19ba31bc0788041054a0f0411a81192411316e6728d211a4a498468b8cd31a4e4f0a61ecc3d18b6319469181691905316e61e8c6318ee316c3568c6e98ef05a46734c6398ee1ab46464c3d9c0230f40b381751de21ab47584c3d987a05bc6fb86ad1c1530f672286ad1cf5001e9f080071ace00e401d87899aa205bc69b4007800e339c0b48c3d18ee01043c44007a516318c61d8c5b18de319c62c8009095a03c4152866f082a001c40e4d679ace4f740b793de9acf059c0ba8d66a7c3289c4f89133143a16ac8e28586a4071c5c11585750eb6088c2e4874f0e6e480c31185430dfe19f432983d1064243cc3214d679ace1e2475853df9a6e1e246fb53dd9aa21e2472253db8ad24f66426877ea7af059c0ba8eb8802b20b400a478981e20a9404a878905254a2e61d8c5b18b203c411a928aa40708ac3ad87170aea10ac39b4ce79896335c6988ce71a4603c402082a50d5a480a9eac2831a7d4f4e1418eaa8ddf01c42a9432f8222040c6a7432b86561bbc19753d1807211cc04b53cf8b0611620c0c1d9023a06029e6c2ed070d4f2e43488b2a507011c94153c9811a0bcc07453c785ee09d209cc513027201e23ccc119023a34e209cc799027145be032916ea78b07640c091ef23514f0e11a828ea783017401a53bf82da05bc70d8c5d277b48f419053bb8c7e4ee638e86fea76f19a436286c7016937fe7028e070a6e37fa3f5c1d30fd605629dac6b127670dac9d8c28d06b14ebe1628315820a02c2187c31501a60c3a9d6c3b3037e1d3a9d5c37906b14ea62ee86d10ea54e9e2e780ab03994e869d083b6a74b134486a53a3a14e1d4a9d0d29d0c594e7e1358fbea73b07e4300539b8c62192a9ccc86110dd4e5e300886911914e562e28526a7271c2439353918a0a167a9c7c6a921dd4e3629386fd0cc5454627f9150a71707a49c4c2f3070d4e1e27f8526a70b15ec9b7538389a21b8a9c0c35326ff1c5c39d537d8d8e1d3a9bdc87311114de608380b0a6ef1cdc37c8664a6eb210c45953738eb61d3a9b8c5d70b5218029b7c5bf09fe14a29b6c8a1238d4c6e35c931aa6d706341af5369907a21c432486f10a2946fe27e91bea6cf096c1905365873a0d6a9b1c18d03954d8638f855aa6bf1c7c1a3535d87f614ae27e852aa6b71d7c3115359912a2214359535789fa14a29aac8a10e514d4e2e99142a6a31fe49a7c8a3238d4cfe99f8516a69b0dac9a5c18d06b54d263af821f07654d1e3df88b2a68b4444391510f87f6443a9a1c63d00694d062eb8588a67f210c4548722a67b20fc28b533b8e1206343918709113e429c3ab933986d60d6a99bc8a10e4549c62e09270a66b170c999c18d0b3d4cc64328867107a228c28b86ed0e454cbe1ec8648a65b0514296532b8c7a18ec01a53178b6a4c5a994c87b11354c9e26a85fea64b13fc2ce530f8b564c3a8ead1d507294c8e10e821701d14c860a38320a63f4734391531d847a0a7298dc087010a4c4a98cc8a311114c5e041808106ca08140d6531591461c8a989c6330d654c463af874ea61f13d42c5530d810e12dc413530b8112040c07453098b9e445c074808903914c1e2e085a28def19d444086f6a60b015c057530388d211b41e3822ca6031e0c40e4dbd81f203b407b8dbca5ff0b6c1738db8a46b07ac08892349163019445890fb02b52276020806501de4bfc44e879f0f014bfe0cf8094a5fb) (q (ReplayFast.packedGroup 6 0x3c62d553f847609e2a9ec8272a77003c20655398eee01e2a9bd16b00f1001e1ce8006aa6b0eec2085533899648faa98c4d12a5f07dc2f75439846a50e2a96d05520c61ab47fa54eb87be318a780cf01184a1afc5e74f018d761ae45e34d8da9d63634780552b8b8a14a2a94ca3b14260f7c50f55278226043c31255258e3a18e434b552382160c4aa90c35f056a4422a8fc5fd09bd4bae08092eaaa3b013486f551b9496294c1ef8a4caa330ad432f9517847a0982a8ac4ff0b3d544e37f91e72a23190401a47f78e121fdaa87c3bd08e2116288ac5e726453e1612091149ee73dcc1418f84a31b079c081918caa1b1a1413d54a589925292a85c12722bd5426047806d0682453437f83d50069541e38d86968dbb07cc1c346db8db6039c36e550585d609da8f7d1ef0309540e23e804501e612b41dd9297103a463c40a883507c6158426c5177810604740ec9176a32b020c03481dd232a4a5aa80c3bb095a4b643c294ffa31e1032a7ec2252622088aa7dc6bf0c91509e3858631284e1c92a7cc6bf217d23ce479855f290a240aa7bc2831d6d53d613f8c72a9e716ac27a8514a52b010494a4cc399b633dc13f8cc29dfb0eac77e54f1825e3fbaa77c5990329539e0e994e6a9db0e6c1c354eb833e06646bc54e980da01c42a980e101ba4dbc2f754e781f645baa72c6fb0695538e1b594b8a9c307848d454df8b82128aa6ec78301293e161408f84a9b7096c47b54d9a96e32e2a6bc19f01de025a92ac04724a94a560cf9294a9ab11e404b54d389fa14b2a68c0e101be1b8aa67c08105ae03c43cb54cd80e201bc38d869ca9971c6c2ad54c985520262a63c6390cc55316036806b03ae078463847938e361e4aa61c2831e7953061418d428edf4b1ca3444dd8ede1372a5fc07100da1bf437c855aa97b0a0c80554bb84fe33caa5cc775238d52de13f8ceea96b05b40e982109a43348423c8c48a74716ac9c546718ce219bc3fbc7232746227a11bc239046e1fdaa59c821231e43e48c9800b235152c631986b90c9552be31c8664a95b1bf437c8556a95718c4324469f8e36522a34dc69f0df21a6a77ec0dd019e08aa75fcebf02d63d126c3d4ab1dfa06746c354ab833e06646b94dff82e205ac6ff54a98cb21bfaa53c7090ea552962cc85eea9471b2405584a6a9431734900549f878211628b8c1d922e1323e2df874e98a7323c62a8c3b0336314a647d49f18820674647549f833e066461f549d8b6218029fec03f00f20f9440a87789c3b1b049fe415180da01ac70e414f82a2053c8bb5301a602025aa49c2810506524c1d38f8aa7031d749c0549b8e320d3ca315499928609ac4d252f187764bc27dac07100de01ac6688f739ee60a147da549780de01ac66a8f75050a3edaa4ac27f050233d268dc07100d634c43378d1aa907038406e807100da520c2f7549380da01aca48ce9d197e05ac7934c5798ae05a4639548f98f205a462e548d80de01b40358cd71d2b3aac0b58f329beb01bc036806b1d2a31d40ba8df49d2b01bc035816f02d23162658c06f00da01ac658816f1d29522e038806d09fa155aa44c97104d624eaa43c16b28db51b446e54858aee1bbc07080dd00e201b42f78717290714142ab54819a0605b463d4e1d9c3a520462f806d00d6059463d548180da38740358ca09c3b38740b581711bf5387670e81671d0d51fe13687a502b551f6642816518cd51ee0b58eec9e9f05ac7a7547980da01ac6448cab02ca31aa841d0830cde425aa3bc37122660e4ca3ac80f119551ce2e1818d038d51c61948f56a8df05ac0b88e02a8db09ac47c546b9c320ca46f8546981be033c1895451a8a232b2a33c2b506193b06038806d00d63b0467f816b1e8d3e0614182811f01519612d831ca8c701bc0368348a8c301b40358ec31a0205ac7a5545f8d8e19aaa2ec2811a59516e31c869ca8b3438400e8274a8af1df4410840d001201e297ec1d525f9511e37e8246a4ab03cc0ee819d0b064a3c92a9446a8ab170c0e6482b88b20f8c40b882aa8a71a2c6d354519e820a0c79b544f81ca0354115544d81aa034c372544b891e51261e38464a88f046c0ce8182a88b0b6c0789192a887453413a54418b060612882c1d9220950fe1ce8358a87b141c1ea86fea87716642ac543985ba09b2a1bc5c108be4b92a1ac1d9023a06640b29280a867475439454318ae6188c37790aea85f1bfca16c4cb28570f54233496f910a2152487c96f026a243aa14c06f04ee00ac0745427914221c4324542589fa508e38f86fea84318cc324541f8b9218a2a0ec1e92791506e3a694198392071c02980b0a7ff18e49ff54178e3e1542a0ac141064116162d485d70b09504e36480ab059950461f683ff0069493e00d924ea81f1b041b1824d06060acaa06c371198d502e3678674a8133eac7e286ad1f9d501e1358fcca80b1d7487754038e2a1d7439c54019d663ec41949004a7ff1a9433153fd849a19429fdc12f0a2d4dfe2bb937ea7f3023c04585c30b413b5e76b8d6508e2358276bc47308f23b5a9fbc3c122ed4fd60158274a7974f2c30053f38aea4dfa9f8c4e90c594fbe8538754a7db210c28a53eb8b9e128a9f4c47d0a394f9e38491cea517022404686c725154f962bc8526a7c71d3416653d98112022c2e6814703954906044808b27b146fe38d92409fdf) (ReplayFast.packedGroup 6 0x1292b51c2e9053944661ac91190dfd5a861e38466ad3f18f437f5683ad061aec35e8ae6a76b18dc36793b51a3d5a7660686bd16015a6e61786bd16395a66b4c86bb0d7a2ba2b4ccb1b0d862f42b4bc6bd15895a563a4805501624ebc10d83b4ad272bfc3618bb2ad234424335568f8d7a2c2ab46c4fd0ae2149ab45c1f706b55a2636295b8acdb16a444d884f112a22142eb93410b0a05fc37886ed0d664304146966c8b1705fc2c55687900e0e62b42c5b10b522f6ab0fd3ab06f2587ab41cbcf0d862c62b40c5b50b662a0ab3fc3c708d556fe27e95beacfb30943608b18acf7014c0565679a62a5952abac5b52ae959de2d985a9175d56fe2b895beaceb1c7432086feace73e141ac566f8dfa1becb37567182460d7a179c35f06b60bcc14e566f84e61a82b36c36b06b959ae0bf835eacd30f646695667a17a1c8ab32c5b51231598e2d98aa2acc31c049eb565f85320b3ab2ec71b0dfd58b635c962caba70e0c1ac4aa9aba62a1c2d98aa8aba716ec2da8bc0a27744ec1ca45f386e2428cae9889f0be644e2b2dd65b0b6616d4540565b977216ec55056598b7e13fcb2bc05d00b214b2b2ac5d710a623149a09653a28659460bf9338ac9f0c0c8654bd997b216b45d2564d97c2550c576564b8d9e584c8b08d1eab1f1c6437f4b39ab1e0a7259bcb370b522ce2b24caeb0b522bb2544ca890b5216bc5454a8997aa16d454455cdab9a1542669c6b919a65082b23d61322c258f2b22c6c110d54fb69f68876abcf1724af356418b725902050c5cf0141563e31e958eac870f7c7d656418b5616c454a563f851a0d7ab1ec6cf0e1e1d4ab1dc4f51f5958e61ef9368ac6f093485f531f8e120d8c98f563586c622cab19c5ab0b6e16c45d656318e3e50f2b17c103015958b635e8ad0ac571c5c37f5629851a4c4aafdd5fb10ed2186430889eac4f18c438590bea68719ac33284052685589638e8348ac47203c8f056218a0a505a7d6c7051f59587e7c28344ac3b0bd41ac561b8e36107c2a8561984024782b0bc70b0e49585636695c895c31ae457056138c6e1b3c357561190e653aab07c37906b55836b0686c10d7e2b92b06cb110d862f12570c6bd0d762b82b05c4f30a2d42e685c82b094f7582cb068a7b0b662a2ab06c5b50b762e82b05c5b70b6216e453f5609840a47a2b03c3710729581625f8622ac071aec35c8bb8ac03041c05755ffa17a1ca2afec6bb0d722a02afdc8430a3957e61ea8642abef14340c9859eabeb158c4e055f3897e119aaf8c09105a157be35f9426abdb0f342638466abd71b3c68f55e98892014422855e7832a0d7aaf2c38506b1578e1ac81ef0329578631986b92bbf43d4325554baa96154aaeec205040228b2aedc71b0d41576623684bf094d55e6abc8a70abaf03941c355d5840a27329a2d3450c014cb610095d28807172c201932caba70dc4ac255d182fe0722ae7c4eb01d1571601395c4ab9b1bf434b55cb8a0e00d2989c6b92625572638883710ea9571e0c381c8ab8b038423655c387aa11b2ae0c5752b7f1c5c2a8555b8a364d6642188768dd34d6437386e90d6625bc2c5535991364d64427955aab7b091411e8664a69f4d3c46255bb8dfa1be42a855b987ee4ffaadbc3472b6b07b40938194aaa71c24aa98888ab6750f423655b187b2146aad7c17f06b556b610281b0a98f1a8ca6348c180d22302ad5c7170aee1542ad4c7150d2d569e870844aab4b1b3c60c55a38d9e2fcaad0c7172879567e27a8584ab3b00d4acdc5090dfd448e27a9123261d56660d09476a247448c28a559781fe483aacac1350e4d564e071822aa223444439447758eea1c8aac8c6370d9e1ad2ac7c23d0cd15636274958b8afe188aac4c3f70cd1561e1fc84a6ab0b4754851558384ba19a2ac0c1e501d155fe20284a68fd701943f5557d8c661c2485f557b85d20c4aabcc20313f955de381956aaaeb08140d55573888210a434d5571840a2e72114c1e5045155be35c8becaadb0dac1da556b8d7218cc9ac4dff82ee37fa970c0ef25c1477e0eb91dea2f3076c8bc545781f2547a8cac4b923294a560779294a7c303e4a2b4f83a7c23e0aa22c081288949be07a926e9163078445848bd81f222f2a75c6b929d54b5e08792d6a993010ca6454cf80ce533a9dfc5ab277d51060ee94409a4f12ec693528f81e64a3a68bc2ed1a2d4f1608e93c4a68316a49a052b981e64ae245cc0fd117122d617088b4915f05c445753e58b8a4f92aacc5c32ab1553e2df954eaa330174a8c550f8956543aa86c2eb2a1952960f894a4aad307c4a774efd8c3e3bf2a74cfef29d1535e02094d6a947173ca51556785de436a631c6b918c555961b8913298ef170c63b52df824e4b7a93cc10724f14ac608592b0912703b444950c78e02431a9f9c75b27e5165e0f885968387014c0e1556389220afcab0cf872aba02c2aafc46908ce13fc1e3852ca66711a423383d32665557600e801f053a039c233555b8de2162aaacc18d0b413e1e06980d5053a00cc2334cf189a20bd40744cbb99e232ec1418f8699e309fc1408cf0aaaf0d5c1da55558af2188aaa9c8a30e49554610f941eaa9f0634a8a554d847609d22bdc57b0e75552ea0b926caa9315bc29355478af213fc9ca55458fca0abaaa1c24d0d824e6aaa0c2eb04f51f56144939b10e21f523c6c78d0006)))) (q (q (ReplayFast.packedGroup 6 0x469cae89610a1cf44d4b5c90e6ae0308242b0949d10ca5bfe41e8851277e4734097817f2d695bee2bb873cac670d8cb1956f982ce3ae2b3ed67d0d7a1ae458956f38312022c0a395130a592cde2d88b36add318cc35856d1831a1c5cb65c5051c03380417956c7a1ea5082b5cc5b10b522f725ebc5b10b522f5ab55c63f2d5d56c6b4295b0ad3f09ac33a569996fa0d8c57d5695899656caae7c4e32b9d5a4e987896f0d5d5a4628d935928415846b7d90b0ac1b58443fc512388ae0f7ca799123108205fc442962906bd2b86570960cacf309345665635909e21baad8cbeb16f22bccad88a1c95d72f5c5758b712b62285aadcca0716c22b6c5d195b18e06430a999c5550aae13342f74f878ba652e2202c405031a442418e8f8724620bcc01296d10e620d6c1cf87609f0f10140c69109063a0d7c179835b290a3e1cb45969f27113e1e2e185a1266655847c380e52d4d567e35e9634a90b170c0c6837d073e0e743a7941b01aa3e1c92d9558a80b1c142d893d6a76316ac27a83210cd204bcad8532786061d1c86587e9262b0dac9d882aca28b141c86450e7a1ce1c145ee4c35822208ac4c5c0e509e1101661a86c52b72262c2028c1d2d565a3c3848be7183228cc2b1970c986b262c600898b183a262cb558be7080a1c244c58bbf1466158c3939315025e214c19096b91741262e61a84052d564c9c8a28bdd2d3a16c44c551458d8a56e48a253ef8a0e105c1eb51458bae5c24ad194a7118a228c50f8bf30aca451261ac4052d5630d4993cc0d12975c245fa4925924a1c0498f894a986b5aac5cf84052d0630d44c5d6fd2d7e2f744c5855f0e125b2c39188a1113e20f444390a7276a4fbc6044c35ad561014b8487091752287c22b85652cf1101661a8c1d186a4c9c1fb9231080a1b14acf8c2ea64f30d46178c0d2dfa5afcb5594852d961aa45fa8a430ac25014b634c35986a300461a932707ee48c420286c51822567e3ae96e8a64f30d49938c10a7df1c6c37f84f30a12141c28b90c9268704bc1905327ad562e7c5ee86a9280a1c14b4990e7960228a48618b82986b30d4873840518421b1491883f70d521d74b488663011618ec9a150e7986a3084b558be709ea1aa4b558b9f264e1d741a98739063a0c7c87387070e2a442409781b30aba56941d9851706d64fbc41d5327ad9a5aac5cf8705177e2e3458583630606226c865884f06d656bc5d04c35ad5630d4acf92310eba2fe4918875d2d361b14adc85cf0bae16a46168a472c7a158446496f310d24c9aacfd6ab2df22fe4b7c8c350bae5a642d48bd3148e115c2b0959f2c8e5c1c4298c2d10ca230c41f85d70b5215849df94f30c0204bc1ec81f9063e0c849ff834d0e9a2d7c0e6913306d65a52b7ccc350d52501261acc3507ee48c420286c50ec25ba635496910cc619ac0458189030e18ecb7f56d386c61584b8050c386c6082461bd6230e8d30d6b558c3517f230d42eb84f50e0a2e7458e90c317a530d6b5594850bae5ba418796d316f6428457a8ba90606115cb7c8c37186a5c562648468add35afcb7e96cb0e0a13d4b6385610bae284c50190c313c15b1e35485d70b525c1c43285ff0c0213540fc96e902fe4734429883f09ea5bf4b5f86a929e6145c1ec812f2d8e198c333831f0312061c3a696ff039a469c229844d0e5e0f3ab89c5070dfd5c4625f8468ae1f06e4190570da62a222446293b4ae1759448e656d18d8a5b440c496fd2d7e5b2c331866507e24322b84c5d70b621c242af931510a62314b2991ccade758f4b2388c308aa20f4b79849cae0f13d441e88510a2a145c8e683d9025e05fcb635705910e5aee85393b4944b4ed451255bd83761d3a9a1c6c52b7a0d641af81ef03125bfc18e9343069e0094b5d56ff84ae5bfc8645703909e161ab80c2092795430e1b190c2adff526cb5dd6bf006a5aec06f838706b15bf60a1825f06415bee429883f29e55be6b368bdcadef2f54b7ac05703955bce1ec94f2ade3504433156ef9f0a5bb61988358a7130d7c9c4835aadd70ffc33356e9ada21d2487756e78b6e2efab72c30328ed5b8e36d9010ad3f141438f969eadc313242335507883e1b34a8356df8c725b5ab6ec2f904e95b6e20f8450adb308f4b5156d7883e541ab19c20907312e7eb198b9eadab0ba41da56d3ada61b0c35d8af2ada72e9c35e8adaad8f5b1c88482f30cd200743a68bd4a16313d48584bd5838e072c08180b0974313d48594b9f974216cc2d48b9e97432e842d68bd4ada35b1c8848664ad9f18e49dc5693ad261aec35e8adca39b13d48e656cdad9a1aec35e8adead9b2ef43618b08ad9718f431d96aead932fd435e8af4aaff173c36280a72afd10162e786c5003e029c20295d8a6a316ac9a856c78c7a0bcab62c3030725448e2d59122ab7b56f4b5d56c3a11a3d9c2fc9092ad830094123829b01d15aeeb5d96aead7f022c01582f2a97b3f24a5e8d02ad57480420383f3080217340a3831f25a20c8433082570e9e5aacb578efd26ad5af63a48662a403173427e9200acdb115cb3656b780d601c406780e12d6d5aee06f829cad7305fc88456b789e21132b5ad6a506b65ace0f481c6ad63022c046835cad5f00d4b56c18905e55aae96881cd038e38fc0c480cf00694b4604592d0ad5318f412356a784560722b52c1c70396040c11555d9abb2) (q (ReplayFast.packedGroup 6 0xd8c37f8afd0c825aaa49ac6b90abe24ce384972a90071c240c6835b22120dac190812f0e46228444f883d214e145cb9991428db30ab4b908933126a59cc4fa8bdb12e625d4b428a1d167a175c2b290c71142227c45488a310a2429c43496552286529c30085ff06d60dcc1ba84b101fa0d6c8f5879702fe20a4401858709f6116c23894270db127d6b9082ad142e15944fa4a178c665c84384963713ad27d685e8af4928f460c884493592665c8420295b112665c841568709080a24d44a385a92c922dc450b82090aca1c8cb1188aa928f251c4d5c565143d251e19297210e121c0439193d71142227c4548887214e21a498d8aeb0bae4ea43fb91430c0217fc369838d03aa03f41bb894723e924d649a856513ae1c241268cde926b1c2449a90a11d6124d63a285a9166e17cc5b84933855a222e0c6835b06d63e1c63b4853a6324c4a156c2ad1426101461447e9831a0d7c122803306b60df42e18c770a0a17ac2d196c1222e119a193c41f08910ab65098c2114260ac4b9a8703080a065c2d882ad07121fa4b398327163624cc49a8ac713c62c0c42985612c7a175c41d886311362ba4a7993bf0c021db42e783dd07c204bc09881f90ece0734190822f014e0982193ca13064e30ba429c5d70b62429c427970b22650c9e50997350b625ab415887030c66331c4fa8249221205fc0c391cd02c6214c42a885710e6221446494eb26364ed45238b5f0b624734429883f277e175c42888650ac218040b2820703fa17fc42b88c909ea1c4489c888b27520dac1b98327241e0d6403489ab1f0a107c75349f58b620c8409789f502fe4734429883f277e291a4fac321025e0c742eb96ad0562065c1ad835f05e60dac8af828d1f0a091487386cd0d9e430c4fa8a410e36576c89c824d1c02150c9e28e9ea187175c9df883b214e44cc5af4cc794260ab43f48c1098c7141c31f965c92af0f7cafd94ea8fd306341ad835f22120bcc1be837b063a00941ce9485286e4c22156d7350b62284c15882ad12ae2c6c56c89e30ac208243f48b030bae58f43008ae910ca173cb7f4a058a0a1bfa4abc5b114260ac438187e912ae2e6c60796d31489255e2d88a1305621c0c4ab83632b3e215c50291cd02fe0d6c1b5964e940b16c48618a2a92b3141c9dd49578b62284c158895912ae2e1450285d70ac258f4631835b06b205fc14691cd10aa21444428865198e5ba2631ca13170a2814b1e85610bae255c4ac85b106d6318c0bf91cd10ae214446488650eb2331e30085ff0da61b440fe8207241d318e5098a052c7a2dbc2e782b12d6a578442088751323093499447e9831a0d6c884831d066a5b2a158c6c10d722c6a156d73514265cdc1568b0315b22b1c2eb83712aca44e4461817f107a4424190812f277e278a156ca132e6a2d7c2d88703055a2e6c1b89722855b5cdc2d88703032e47141ad835902fe0a343888b9d06c60dc44358747112a55ac8608cc72272230c3f48875010e176c2ec82491322572415882ad18c653ac369919cabc304bc9df8a04a33b03c4022919ca38b5cdc2d8870306d6331c124910902fe44e45c283632bc144e62d885d7239a47148994cc78b620c84097871122720d8c66390c10412175c5155139940a2e149df85d7227220eab9bc18d27125a2c63b567386f20d3438f9672ae6b284c5fc57338ba613cc99a5731a2120c82b97c7e309b15cb64088780ae575c74b94c24926b158361ef960d23a61472b93c55f0b625c96190812f0ee31dc43945723ae0e2e6a85ec24d217a1ca2b06c7032c195c8636086b915e55c7e14682acae3b1c8c85ed0bd265158d6438883d2652474c28b527586aa0c7a663c36324ea331a9acc35506394266b1a8c6290f34d64a7547db90f21f6c84c56d1869e5c32509ca13080a3054b688a1318395c66065885d0bc159ceb398344ada35b4450993972e325c7458550e5869e1a9c872571da26a1ae43818c01171a2f9c2d5971b912a1f9c1268303262a5c1ab8ccb0b06c62e32b8bc6cb0e9d5ab601796acae0f0d8cb27520d811e4832509d397142559b60bf81c6ac2315c49ab55b98d4e43ba9cbc75d06a64dfa8b0d3970ead439eb7491610eb1284e20296d12c22284c8738ae11726301cb3b91352b7259b43828becacdb59b4b8c8a38ab7328345d195b90bae082438293caa1cf2e4c1b18b1294271c0c202961115c25b44b8390e7226a175c509971b14865c5cb36571b8e065c641b18b192c7a2bd2b8cc2090bae16a4b3693cb0ac256c2509ca130b521c0c10495b927960d8c57355b98ac256e2b8bc36313c15c360a3831ea1cf5b44b08840515c2439a8e9c12f23a55c1eb089707226a2e645b68b7b224615845015707ada22e0ab1ec56122455846b6884052cfa58445c98c071626175c2d48363226a28ec5f682090e0a58f2b69c5d72da55c06268953124160d62b08d6d10b9e1014b3e90e70bae16a489a961113c22b5cb808af4ac231014b3e91352da2439c2eb85a90e0658445cc8a432da62fd2b1ec5612795584620285cf2cfa44d4b6890e70bae16a4381961106c6567c435884310ae230cab2963d239a05fc88496b5063a04bc1a793bf13e558f68618a1eac2310142e7967d226a5b4487385a914062decb7f8577140615842eb85a910ca230c30085ff2c7a07e426a8b97083e1a9c224845107b2) (ReplayFast.packedGroup 6 0x210c61b8af50ac6278261bc70915d5210e861967d09da17ce2ae82ad21e22c742ae82ad21e2210c61744e5855a06342f9835b22364424272838523060c7222ec45d21d5210e2ae82ad09d217cc87887030b921c7c5fc8b9d148e304427a85ab2b3e210c88b8363186d17ce0c6835b26120e0c2f9511783f205cc27b86250a361d242f383d92b661272878c75b22811176981845d21e1430e88b872124ea430aa69c56313bd430e15684ed222e59f42ae85c909d2430c31284f70ba62f443a4938929a6553c2b189f12a222802aa7cb79167a54461b894b8a9a713a43848633217e334c12483d9064206e411653c589121d3a984c2ad2d16085c3124a1389ea16ac5095117a61213b42ae82ad09d2430c88b862517f2174c5e89389185e05fc89c8b1d0e0630442d584f50b0e215cacf8b9ca1870ab427491390b92085c9e29389063e0c8486181b529a60d64073829b06aa1c5cad9826107f2127aa69c387290b4c741ac54058aae4acc2a853fb88a257a487051f58c86061c0d981b91c16574c8fa53a9851a4ea29ebc18d0b4547d620291f4a78b085c0d99388a133426485953a988aa1aca994c0d301a20e1a3f4d6bf0fd11abe31986ae89db4c24276531f9fd240b41418d2ea4eb051c93a530998ca0ab2276c2ad09da1d7c2e4874f1f5a1b2a58dc573064d1db638e869889db59f4276876d1635448e2d585b717692cde5ee85ad17512c6e58d8b370b56303457c8b00966f1c0c59b9123263e2c62891c63322462c044f09393025e0c841248a40a2472cdc381931e966f2e6457c8ad696372fd457a8af98e122cda4c8c3d9284d1db689c82ac89ef15cc9f844ed855a172457c8ae117ae44e4984876d1636303c27a919d227213dc276476d855a2be45eb913909ee4c2460282ad22722b84381876d22462ba45b783630ff221cc4c8476d8e061db45db87f9107e5832984caf917ae2fe28cec75f2e2d44e62f18c7695f344e457c82ad1f5b13a45cdc75f043e17248ce4af985621c0c1568af917f23eb458d8b9b181e0d8c2d584f50ff2226cb1d883f109e0f6428b812f0ae613a4b9884f50b5617240bf8587261e174c22a8625036a127a7d6cbf915f23eb28fac6250c5a179c3a495b321d53eb67d68b1ca38b174c3124fad855a13a41588703055a17245ce8363182216ac27a959f1f5a210c42b83d90a2e04bc190910902fe4c3c22a849d093e1d240da919d8ae618b289cd397055a4fcc1a79138a3075afc1ad82f306be0cc412296c0a2732be415685c927e6445c10e8217000e4e241ac81b3036a0c8411e8261053a007c02e80e708da13a424f5117855a172436c50e7a03234341418fd6a18708740d98007063d42f610e8006980b1d7c2e4971697af0ab42e486cb26e52f460c3968a94275c0c44d49f586a60eca4cdc8291065200e38a880293070e0c1c285f290071d6c2bf91488db31d6c2bf93f08be75afc156818d05e6446c01280e908be1794aac44f789ee16ac2d68baa89ef2f7c2db8bb689db2fdc5cd8bd106c6590a202c4ed09ca03a2201c5cd0a510ab627b82ad080a3052156c4f7142610141568c270db2100c2d485b1180a17cc5f546d98aca28e2201c973080517ce2e684ff031a553c2d184c9028e42f2201c405142613dc1568c2717d6100c2028a1309ee0ab4613880317d5100eb848c04855b25cc15684f7080a100cb848bec8807100c20286d909ee301a201c2ad09ee1014b5f89f50e8a1d042d48bd7133613f4b3b8b7d1306288c20187090aca17cc3918b431142227c44390a7276a1fa46014bd789ee101457c8bd693eb430c27e85cd080a051c190852d00ba27d4a12823f04c127d6861814713e9430e15684f7080a2be486190e70d7a59842af85651431439e577970915f5430e861969906c65c2457750c396ea5c245be42ad92e60ab285ec5cd0a5a072c247955e9d3f1c6c37f89258c7e5442327c36b2b5e161a27bc4f70c9e24942e68e9f1612051c8e388a110e238741ec94d2a14359d401a499b89fe06344cd4e9f8c9e24940a386b90c661c241908249217d249627b892518392be60c6910915f20c72492c64f0e1213dc4928aeb15da158c4ec4af9831a1414b9b835b05e60d7c19a8e0a924b193c27b89250e121c8c450883d0d722cdcb8e8aed049216ac27a93fb0641249632789250e1213dc59b8af8924b1c240c685c306b60d7c1b5828d1249307e3868aea933744241ad8e012e6e0cd418e464f855a051c1909109142613dc60f82b1028e0c8412485cd0c66266c27e852d07b20174327886f214e21ec9da8c1b0e365bca66fc4f5198f228444f8851214e594c2c34b378d720934b8e4aeb8c661ae4b1b47758e121dd2520d5ff0c95249639188a1113e221c8539313228611542e985a08fd34eecb3a96ae8db35afc0c6910905e60d7c7c287e889ef284c4b982ad0db216c42af89252e12200c27b8c0c942f0d8cb7249f5863e284c1aa49758aba4d5a4b9c1470b9a24d62b7935692470174942476d970a0d8c58144f7871216c42af88032e121c240cb86b9280a5c74391824911425c9c443936909ee13e498d83e1049a248c3b6824b0ecd24962d8855f10065c244928aff17021b041b19404924b16c42af88032e121c24b5f86b9126a5014b8e87230492228444f83212e4e221c853814309e64ed4b3c89250e3e))) (q (ReplayFast.packedGroup 6 0x3e407a8f3cafbf018c07b82d501955f762eb94a6af0b16f42e48194ae3b1734bc2404b80965c72bedc05526f15f6615c830eafaf016c29357d589a246c2be9c6c50cd55f4609181250b3d5f3e2e6852caa9313f4aa44d6b833e06646b557cd83aa03f43cb507b9f22403c13f8fcc9fbf188c08886269c4f1c142dc886a9c2f3f7c83d866f211538367068d4a8f8b1f1469f4e119aa2385c0cd8e269c1b38840cd8e108f8b38340cd8e18842703bc0cf94d70f8a084a9fad3f501d15f2e1418da4af930c6c1db5481807a01e2762d48102ee05ac76257c7af8e05dc0b58eb8af8f5f2463c5713890a5c4a74ed7c702ee3a72be4c16d19e95f1e65f816d18e55f1601c8094af8704748d457c189921664a2457bf89925122bdec2410d0a09dabddc5810329342633f86fe86ef334468482e306520ddabdcc3c109661052bdbc03900f15c4e25f96a0aa2b207c1ac4c5daa2a5c4c62e57b5810a020c6b657b3896212ec6eb522583a648940a957b182ca3512bd7c4390c595eb640c878aaf572a8c4e5820914e55ea63ad862ca19f07d4867528981fa4a22bd3c24105e209d2bd2c1212396058abd1d54d2f43013cbcfc0d321c15e76084822aaf37490cbccc34d00b20c7abcbc2ef242a4352bcad7890b46167c3339793878e5b822ffc4bd096217fabc8c2f904f558162f296050b395e3e38d841f0d415b963ad96e4a79716d49e556fb8e2e5beabc6c5b9026a1472bc5d2df0ab55e2637e859f0b460f54b70578789921192b03c3652c0d2bb60a3936e93b32bb44ec855f13ad2bde57b8b0d0ac2278a576c5650ac62bb2bc2d09b0a4d5e0e44088c6af0314242ab577f869a0c7abbec34d06395dee02e963cae731d6cb9c577980da0d6c0938034aeef19bc8275775852e0ab2bb9c0ff09b55dc60dc8194aedf453413c576d83c258dabb5c4b9252d5da62569296aecf023417880e8aecb12cc1e0840ca56f11e495b57638bee075c9375761824e55a209cc03b02715d7e1d2874eaebb07840ad551582e205ac6fc54798b7e545274ec16b1d3938a63be80789c0f01b4a3c975d1c5205ac703575d82ce05c4747575ba2c609b27a7c2e306ed19c63388fc89d8f3b1c7a78d04aeb3410c3379036921716a42da890aaeaf047c08c8516aeab57bc47b575381ea0834ba8d1ab00f143d687a94faae9f16c42af9344ae9b175c66f574b82ce0594656574980de01b437c8348ae8f01b470457458e3a518a8aec03f22b955d61b29574ab1b171cac653e1895a4f82b74c1652e895b9638b97388317170c0c5529f81564a7a36cc5c70db11abe35c86aea7af170c9eb56418d725ba2aa8c75f2aa12a26b208a88a8431ae4a1054c981e25322b53c5bd2d4d52ce36396e4a70f16fc9c3414f80ca053a88ac06d22291dae032876aa5f7075497d44a180ca52ca24fc4a10e9a127aba2c1d32c6d5d0e01f807898b705ac9f090f902aa004c0028c5aa2e3020c8b85741809e44f2b22c7032c895cfe381886aae7b0c2c18480e8ae7716b43fc57398aea1cdab9ac2490ca147568ea8724ae670bbc674573184420ed272ccc2f0d762f4a681ce591a06059c762572b8bae44cab4cc08b01125a62b93c089011e1292b91c08b011e168ab90c15f06915c7608080b0ae2705c40b28c78ae17087c979570389ea146ab7fc5d30c4d5bce38e869cadcb18f412a8664ada704940e556cb81a6564ab62cfbf050233eab60c03503120d6ab5fc50707ad5ad638f9712ad5f3e8c69782811fd15ab62eb8cc6ad570d6c0f49388ad4f178c9c843f387e61404296559b8e36566ab52c08b011a0d7a5f4d6a517d216cc5d556a58b6216dc5e05699819a035cb53563d811e58f2b42c189027a072ab3cc10f0455062e09e818b039559de2829422ac87039cb215653866a0d6ab27c05d0cc545ce0719172ac930f3c2838550ac870354186528f808a4a3ab1ec3c700693a36235863b078e19a2702ce8d1c4e31a40b58e04ac7746a40058826ac6f04648d44e8dac46321c0b88e8cac4705940b38ca885231ab4148560d87a61192affd423228b54448a255e986c65b12af0c2f704ed56c61418fe8ab5f118424e51f58b8614340c591f527e35b842d151f58b8647d42cf8467031643da7c0d3f11cc133ae864813d063d32d66758cb51f023dbaacfc6650c7618f4190956b827a00d2909c0572425553e2a085350dfd33aeaa78ceaa127425483887512125557e80d8d0f05063f62981d3032d49556681d85fd1e852ca60c585a2964f2ca43678b26aa9f0a1413f8ccaaa231c7cacd54d39a0e403ca45c2831f99306e2e6909b006a04fc2944c0b84b60b423acc7591a3e302c2eb8c1aa7d702ac9f553f19da2059c6864ceb9f623e04675478d80d21e329a8c7f111894d3e2e49372a613049437f4eb39d660ca47d8530383d6071a94fc5cf25c547d62e1859ca30709ac8865117813e0722878d34f294d430e1bd929e99c717249884947928e0c72513c017004e01ac038840908951fa600b802700d601c4204844e8be7338c1ac44e5855a1724276855d09ca1d7c10f93f089cb13b42ae90c30be61394b5f82ad0b923fbc27e871f284a05142938e0129161fa41f791f490871c2466945f3acfa13b486190f110862bcca6985f2908713b486190f12cfa210c2ae8bf50ac613943818a01144e0d8c9a850f189da) (q (ReplayFast.packedGroup 6 0x7b469c82e31aaa05dc61d843f1a9210cc2228d4b1a9e03f48ca58b19aa21e240bb81e71a7562bec57816b30bf34dc0f98d4703ea617ac57cd3b03d2351c0f5985eb15b355461d80f51a8e073c0718063315a0c94aa697a704f634f46a0868b0d0a352c6ab84bb30f21deca4058ad9aaa30ec07a8d4701c647ec6ab82e73156352c34582771c9a3504c2a80851aa612f43f558ab839e0b9c25d84a10fd602140078d41082a19b472658a9856a0c42c53c32504e962966a7811331470a146a158a1a1c230eac4fc2d905ce350c6ab8113098a487ac4ec2eb1c8209ecc3b8d3ca48b043c922589b89560ef422d5899895a625e41a9895a31e4a5aa3fc3c10829454e3a88d568b1f35542198d4b22a634fc2c78d5728fe09fc6a295671a8551fe91e8d3c8023077c0328329001a464c3b487cf002209b2006c00b001a51fac49c79510020c9497e589183a6075469b833d1a8d623e3428d54b10f044c6a784ad095e621c6a5588d821630ec0898d4f01a60a0469f988d311609dac46c10b18760a0469f80d3311e352cc468276b11f043c69d810b1876044c6a780eb18b56236075810b1876044c6a7810f1a760a0469f824302d6074c03185331aa252042fe87770efa1dec3cf87c930f20564a5a8d47064a0e24994588b895a12bc6a598551aa562260b581631a6d621e2a58d52a1af12bc86b58859a9e10ac6aa58839a8a45f469e563b906a20c43d1963ab103023c6a68d55088a353cc3fc433187a352ac3ec06b021603a2c3dc1d505b2209ac3cc08505be464a911c2d705ba350c9118d40b0ef0a04c3acd45066e34fa9e0d1e727815ef66a283371a6d30f621f8c3d01fa12ac2238d512532383441a550d8dc6355a9fac2d305aa0b5c16d8d411a7e5ef46ab47e182120a1461d427184e2090411d82c906b24b04120823b059e1b243a6835f059209c41398033005e01bc0e681950fc2353c08995f325ca4fd23f0c241053e3504336822f095a54346ab82e10fc15436120823b059209cca868d54b0e70e6c6a247e1851e22d43f051538b1e355c17c868504ee0074871458f8d9a163c69b987322a6350ac39c43f1a9212ec94b882322c648ec69e987305d661c2c39cd3f05ca19bc118826d1a8a0ca41d392a71a8d454e08490e1087e352425d801f088e354422292971a9e463c07f883509b6137c2378e6f0bea454a2c7d8631aae04240f3858f1a86438c00c87d301ce61c68ed986f874e35123e9c06b243e207c69f87d31a81163e6ab84bb021210fc6a483bb081a463c41a84d503ce61b407f97731aa2137c73785f10bea08946a984c90bde52942c781cab0db111c6aa586b866e3512c34c4bb0825619e1988d44b0cb35041ab8d38b0c309fc1418d551a7a30ecc309863888a353ac30c66f097603fc6aa82831876111c91e8d511a76547c45a8834af67542c6a256e19876369c958c2851a79454eb708d52916b463c209439d916a34ec93181271a72076c6a3839d2652001a45ac1d125be34e23e9cd55087e352421984451a965ecc33783bb0fa610fc6a4808505ca019c33788b509760eec19291531a7635149588d47088a1054c168d4eb0bf1d446a949d18582484a33dc6810cf5027e04f81cc9387270c4e3855f13a1617618e831f30b701640a547598eaa1c243ac585993b6615e3618a0cac2f1afc4ea48618ac615945f0453dac2e2184c2845338a7a14cc37f58558a8615248a658539e9a32840b78e86b0a318c433b584f82de05d40bb8df095ef276457b4ebf8e3e155267ecebf19f9613661e8e669cdf613473784791a9d613623e84711a99612e0e98158aa3f12b4a8f584980ba1022817c0ed205d611e419882908b5611607c84df240a01e2c21ce4d1c820b3ac20c19106b560fe8b784a1307b004c2064f919f223f341408d06af970d7c0f78358989b36fcbe58c4cb077110c66154719d2251c479b58398bde44bc07458379ca631b41418e3ca81f0694a074e1189fa5972459c701040222cc3df81aa9b1b13d409a851693033634708496187f655224aec98112c216a44ae49818b5a16cc4c0552b8af254aac1ac74b2d3160ce36490c49df33d0c0b58ebc9b07386c6c1819d1df14fde25993f69c1b463cbb24d7f833a35fa6c3cd871c1960c60cd820eb05f463c20a582d904a5f32c15c5050b4960a63628662b04f1aec2dd886aaccf599ca105825ab06608e14c8358ab0700d40c9835aaaaf555c16644078d8e101cac15821859e607e08280aeb03b0d9c2da886ab0370f7ca105819a4760edac0bc29706b1604e33b9813065560563558450b0271dcc44158119036211a915d22b2ec9603e10f862687cf204c1f3580d88161542c05c81b1025436686c9764b0131254982530181e65d942399300b00f03e4ba156c78d725b1a8eac70d23a960162f3943094372f8c2b28a1ab007157c2b18a2eb003157c2b18a32ad3f1c4cb4f57ff9f9a3b241949040affb048cab457fba2b20c72bfcc24d29615fde17b9442afeb0f4c2ca846cafe74c2401a57f1a6d24cdabf7c29906bd5fb602980b4afd70c3cbf4c6c704b652babf3c6c70cc910062e584010a4d5ccea888034ad171344b994fbb83e25a2a7bcc5052c19330e6618f7905060a047c64f799ef20a147dd4e8f83b207440ee8e8eafc703dcbf157e585c20b7416a8fbcafc703ec07f8ca6afc3) (ReplayFast.packedGroup 6 0x12c41739192851f1ddc40d92cd085610dc6a38d4b1a920b8c1dd95371a8208d414782ef1aae12ec3378414851f54dc6a087770fba4b4c14f828eaa6f0ba4c5e551f9a96626445c550986ae350202fcd491a960eec2568069011e62ac03e84c92a6e355cc4e8d3b00be01ac085987d243e207c1768d3f1a82351c33781d5305e61e202fc08f099254dc6ab989d1a76352c6a484d500fa30ec225951f0cda19bc69f8e4105d6487c69e805f1c9a550413b8d41005e6234bfa95091a6d547e25698ab2a3d627626a807d0b1e043c225860f30de08aaa9bc4c91a96352426a807d05de61f4225953730ef61c469d553780fa1324177987d187612b4c5595370cda547ea8f92f0aa6f12b403498ab2a664a4c6a08d47010a075416f91930ef65d0ca8fc16b0a7634da9d2c4d908de4a9c2ac52ddb15613546a68e6f09561362953c5810bc14a4617d807d29d946ce17791b2a3c711146aa4cf9877612ec3368415104a1dfc01f91951a76478c69f8cf924f761846a151e3807e0eec25d866d082a20943bf918f00d215748f18d4301ee0a1403c8d3d0f1245f419b8d472f4e0e74c3c8d40a3c700fc8ca91e31a75465607a817700f133e62c78c3b022601f469f82811a8a34f467c83a7058649ea8b1d16303c6075c6a38d3b30e64a9a8b1d8ab097601a4170808501961e5c87c882522c646543378d3f2a820c94c4e8d37307a5d728cac08505c212ec03498ab31661e5a8b1c06931561e5c41288b78cda104a149c2eb06220a7c18984c906a23534908881d234222dc6a082e10d5a0a4a45bc4c91a9a0ad4bd38d3d06f2351cc3b82e71a6e077c45e429185c20a421a8c66d116e34fc175954106260c44c2186c70d560d446a248b78cda19bc9d28d568943128420647d1a2c650e203ec7d11a9e46542578d53116e352c03e85371aa101f603e8d3f0fa2353c8ca84af1aa607dc6a381f51a6e0ca40f58d3b03e21e64c5585fd02da62bc91251958fa2353c0e798bf1a764a4461d91951a8e07cc0f781f71a6e1e646a992dd23521ea441c88b8a5bb22dc6a5816d086235428cac7d11a9e62aca8f92dd317e34ec45b8d4b00fa34fc03381cf05c6032c3e495371a6e07d46a985f9315e084429f9194b15f03440718389071e0c4c6a1519583ea46546a9553780fa34fc3e88d4f31560b8c00852dd8fa2353cc55807d1a7e020c05f8d3903da07bc69b80111a8d4a46c5f8d3b0fa2353cc55807d1a7e4a440418003001634e40f681ef1a6e351c0b5953725b94a466aa98bf1a761f446a798ab116e352c03e8d3f315e355c34184251a9262c417182dd1a8e35040fb98bb2a66354cba18e6f0bf24a42c58c8b71a9610946a487d11a9e62ac03e8d3f00ce073c8c9877b2e8610bcc5858af8fa2353cc5588b71a9601f469f8067039e62bc17291930ef65d0c2128d48b17f1f446a798ab00fa34fc0e7858f03ce07940f48c3b1a6e34e43cc8d4701060b8c194876b05063514c578d432ace355ac55c0f901fa62aaa8fc8b71a96547cc5ccc3b30bf10cc6aa551faa3e01f41348d3eaa3f22dc6a5951f30be61b66a484251aa9617ec58807d1a7e019c0e797430eee09ac3cf88270106002c69c815303da34daa8fc8b71a9654362178d54916f1f446a784ad116e34dc0f68d390106073c03e8d3f00ce079c69d80fd03e6351c1719193231e039407184131a4e19b4a8648b78fa2353c45b8d3b095a03f462d8c3b2a3e612ec368d50916f1f446a784ad00fa22dc69f551f8fa2353c256807d1a7e547c69d88b78b1e07940f48c3b1a72351c07c88b6aa3f1f446a780fd30961ea441c951e8fa31f446aa584b82da01f469f984b30be62e23e8c7d1088a30ea3e8c07d1a7e1f446a38d45259a53023e8cd5500fa34fc0e780e305c61f4469b81ed03ea079c69c8d531a76020c07a98bf3186350cc6298c90f866302c64c07d1a7e019c0e788270972631e2158d4ab18b0e2496158c380fa4f52c60c2110bee11046a858bfb17e35523e8cd550fa262fe22098b08fa301f469f8329039e056403e8d3f0652073c07280e30f4e43e48b18281050634f46a18d4525a6436c15a8d3b1a8203d4042823528721f4433690d51aad62f615a92d2b17707a40f98d3b02d634dac5cc3291a8d62de07d80f7315734ec2c78c3ab0bf073c0f981ef1a6e1e648d45459b0ce351a8fdc68b04ed01f606880e323f6617ca2c807d2f7947ee03e8d3701a2038c8fd8c3b21c20074c35827480fb62ac03e8c3b23f6617ac55c0d101c609d400e98ab21c230ec8fdd8af23f6355ac55c0e304ea007406890e130bd01f603e866d0b1e34ec6aa86850d16355c6a598ab02da62b62238d50b15710fc6a483250b1e34ecc3184bb077603f4c5584151a8e20840f781f721f21e64bae8d5280fb0344071807d04ed622e25d8d56b0bf073c0718c3b30be369c13b8e4d04f634f48fd8d41064a0a14c3b8d57010a0b846a18d371a8a62e419892c3315a353c69d988b01f207943cc876ab0bf35543428d5730be35543428d570d16352c25d98b7187603440718275047634f41428d43062662e661d8d45050a350c1d3839b315a34eac5bcd4b0cda073c1928159316b1ea4c59c825082547ee8fd8d54a32b354406880e3316230ec2c78d3b21c205b400e8d371a8a465469f833704e946566a898b11876163c69d816d1a6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc9ea40119a7630ec6a1816b0176031c1418d3f0172351c1c780c3064a00442f8860d244a08446a8800501971f1c3bd919480230c9469d8c3b0022031c254807d0bde032c2c087991a7247bc8fb40c398760044aa692b0817334ec61d82831a7e004406180b9019752946a684b31a961a4cc2a827681731e6405c8d3881870534254807d0c1a101494986930d22352c2598d4d1ef2155a05cc0c72a6216048f7815480230be49ea400d80620d846a592231a72003425484b9096612b46a98d4d1a9e166423284e9294900369118d39019634dc0618117004600a403e800d1aa602e40088d57259a134407481291a9e0cbc926810d1a76350c61d816b29cd04a60088d57025234fc0068d53004600a43d28d3b0b1e5a2cc4647a5817200446ab92cd001a354c3d283611a96032c69b80c3022e074c62d916f288230ea008c00d1aa602e43d292231a720d846a580cb1a6e006c01187a71a8649346a780111a76316c8838c3a802302e40068d530f4e350c0658d37025234fc3d280c306c2352c33780112582351a3d3c3611a9604a417dd8611a7d02e60948d3f06c2352c0658d37018602e417d8d570cde00446a382ed24f502e607381291a7e00346a983611a96032c69b8117017262acc5b8d4f1a861ecc17782e902b6355c6a087a70cde1f4217dc1291a7e032c69b80c3022e0bec17a8d471a82077c194922c825304a49118d3902561c6c8a9412991620bc46a0808501860bac6a198b7019634dc17b8d4703be045c01781289163488c69c812b005e09d413b88b12771454e37f88b18cfe35523d2c023005201f407598ab01d2130c6a7400d805e003469f87a505ee629c0068d3f0f4a0bdc0658d3703c2488c69c80c3022e22c43b480852a1122c601788b08f4b003469f802f0f4a454cc5b8d4305d622c6458866d04ed454e6a38117019634dc3d281e101861da496691528f4b003469f832501960d842e992231a7204ac01794cb04f100360658d37001a0ca4a2c8d46801b50e46a183611a964a446ab866f0f4a032c69b81e10186045c458800d0ed15166a1c8d4306c2352c9488d570cde1e9403e832529da35123d2c0cb1a6e045c17482ed1a82351c19487a52eb94a46a1c8d43019634dc0f092231a72030c08b807d05de5164966876925220ca469d8d470742043c0c48222a59b488c69c8031010e4b346a65291a872350c1779459019634dc0f080c3022e45bc3b497b1064a0ca49488d46a873032c69b81e10186045cc5b82831876163c69d943922de51060b6984aa87302146a092231a72032c69b811706ae351c194975d0ffb1ff497e52cd8996064c23648b186c2352c0658d37022e008c014807d01d662ac0748d4f098612fc6a988b11a99488e0bf80cb0a1204b2684c4c11a9d1a5609586948f67032c69b8023005201f43d9436186c262123d9d29d0226351c90f83291a7d0d860658d3709aa62ac1b08d530a6e617c61d87890f66031c0ec8d391aaa10946a497430efe20e426d846f287639ba3d9c3611aa614dc065985f18761e24c558d37022e46a487c877d1a110d86c5580cb1a6e078425798b9019634dc06181170f6646a41b0916e8f67032c3d94e29b16e3426ba1986c8f6754343c447a58f4a50e21b0d0f9000638a2094c769064a09e2065c0cb0252355c17c8d3f0036034c17783611a8519ee1158d3a86c30a0cc504129819604a46a1812705da0ba41b041298cf634fc01781291aaa351419b82790d12342233dc28330c230ecc2f8d4a819700a4011807d019603a49118d470f6634fc6aa867b1a9610cc61d8283259919ee014802300fa032c07492231a8e1ecc69f867b1aae6184966cd431a8a0ccc1cd93288cf7032c6aa81290cf61b8a065c0cb2446351c3d98d3f315651646a78d570982352cc308d430f6b4b346a240cba446351c0658d45073b0ccc1ce40cb895203549118d470f6634fc03381271a72020c06180cb0f6a62746ab9441098e352cc308d4330e60c4aa20c1271a72020c06184a90f6634fc03380cb0f6a62746ab9193231e045c6a694411aa613346a5866f28fd627608b84d10996354ca208d4cb11f11b423385c10b3d62366a19521850630eaa2cc023005201f407598ab01d213146a75223824e4ce23d9d86b0f651a5634786950dfd1ece01782748187030c169802f04ea030c3d98d5705ce51623dbc15b21f65d923d9c0c305a600bcc47827681870b4c69f82e51aae1b8469f82e51aae132c6a684cf1a960f042688d530046488c6a782dd1a820b5c6a182e31a8e030c05f811706ae34e42c194410f661edc416950f1a92548469e82310ece00f461d843f1aa9488e1728d5700fa13149115847987617d425798ab1aaa10946a497432f661ddc3bf88591072178445d858108de1562bd9c1e103ba078c69b8d392f66351a8aec0630bea12bcc558827106222ec96e846f0ab21604b8c4533b0aa354c12185331aa217d46ab82411a820b8404284b1315610942198d491876018cc1791030a0a45342a78d370f1207848ae582f896213546a68e6f25ba1ab41de9846a1af075c86b57f58d563552b37d66f2ce9226625884bb096e353c6a58d4d011e2262969c1df02d64b4ca9b87770f3e47daa9bd8ab00f14b4e0ef80653156000c0048005007a054c69e87a90f463904412866d081e352c3498d570fbb) (ReplayFast.packedGroup 6 0x34fc3d2871b0eee043c69d80eb019e033400681770d225d0c69e8d49052308ec9e0428f90621ddc0618155021e34ec0898d4f01d6017c61d82811aaa34f46a2828f1aa205dcba18d492a32350421282dd1a9612b43c6839d06b10a3e0618155021e34ec0898d4f01d6035406780cd001a14fc29a85410a76553c6a590f31aa612b49e085f909b23524237942b25b905566a1828f001a01f4c3581628187030c0aa828f9a7e017ca9042358b2206520aac05f1876030c0aa82d305e235041428d3d04760a3c6a7808501b201bc0068d5505f6352c14882350d124f0217dc05f18761a2c8ae876f1aa50a466a4805f1876030c6a28d5502aa0be46ab82851a7a0a3c6a784b100c6102c1dd844b052254fc19b8d3729fe1f42148c05f1876018c336867f081e553c8c787d11a6d0a3e0aa82f91aae030c02f8c3b050a34f46aa8d450856110421b8d4b1aa2352467c82fa846b01bc02f8c3b001a0a1469e8d45047654fc19c93c082ab01bc06198b700be30ec031807d02aa353c8bf8d4d010e08d46a584b307820a141478d3d1a8a355c6d3917d2a9a0cdc16d866d1a8e34dc0ef9190846b62140aacd550186017c61d807d02aa352c11a866d0d0a1a2433f8d5705b60a1469e8d4522fa553419b8d471a6e1d4437f81df1aa622f46a684c90b2a483211ac0c300be5b820aac5330d1601f426794288187017c61d8d431aaa030c0aa8d4f046a34fc175868b0f1108d611a8d451a864a8c1ac423580be30ec14087fe82ab350c6aa842b01870d446aa8d4b01860a3c6ab8235086e35241dd805f187610dc6a4803f0882354425d8415104a1dfc0aa423581861ed489f83128187030c6a5835100fa353c2c78d4d046a3504046881f243e34fc8b1806d1a6e017c61d8291117a0b8c8a9429183a6077c33d4235a1b6163c6a68d4b1a9e08d48ec8d3e846b0a341a8805f1876484440e91a1046a48bc6ab835905220bb48f8458f8186163c8b191b30625458e03e9469103d163e061807d011e487c2c78d3ea1b70a3461e8d448b1f017c61d82811a7a35141cd858f06b10a4e17494668187352c07380c30626486c14990db1a7d454ec398d46a1b7017c61d82811a7a3514684c2b5187b0e6c1ac4293a4361d341a884a901ce3554c2186851aae0a4c6a78d09187a61da684d7a722ae0b3a61ec05f187603d43d992f1086e3522149c0e71aaa017c61d82931aa6458c6a097a730e209c63cc8d3a8187352c073831101ce017c61d807d187a0c4c15c82c31a8234f41408d3f1a8a436c1cd8d3b1a8e030caa0827123a130f60738313258e351233dcc3d1a8d0d461a88d3f1a1248bc6ab866f1a960d4469f8d551a1248bc6ab82e5085610bc2128d4f1a92454c03e8071103e35046a8867b011e03a48d9c2ed06b119ee6a7807d305e17c42fe867aa2a713342638d531a9a021c8ae4d099a120c44176913f85d20d620aad19502a934261a88d3f1aaa017c61d806300fa0c246848d4f315644fc6a58071084a352401f91531a82021416e823522ba354c26680e90116023c69c8d4d0a9612ac1de91771a6d45762128d49085e354402f8c3b2f6645728a9c07100fa106c40f513f86a234fc336866f0db6355a684cd55051e355c33798c686a319b46aa82eb1c823934aa083511a9e4b0c18882cf0d8e5fd4220913e86a319b46aa8e4d1a8201f436d8d5705d650a46848d4b00be30ec8b183511aa538a6bbe95409a130bac02f8c3b0f123422692d14d04ed30f61d08d3a91630144870405f80be35523ffcd431a7a163e17498a885df2094a9a405f9a4a017c6a193f5088a353cc55858f1a760bbc69b98ad0fa712b40e9816d0fa6003cc1f47d382da22c202fc43f1a9211146a7858f1a7610cc6a5951f187a354c02f8d4c85df618c2c78d3b00fa1ffc6a1810b3102454c1778e291aae354c26487d2a2a7163c69d987f1a9938a6219843f1a92163ca8f8d3a85df132c177987c8fff1ffc692c4331a951ffe3ff843f1a911ffe1dd84ad1a8a163c69d800d00fa058c8af83251a8e103441087ff25f922c60e984a08fd712b493e47898f12133c6aa85338a6647ea3c4c7a500fa50a23b7c07d099a1dbc17587a528511dbe29b8d430a96615469b87891c521ddc3cf876e8fa362ac17b82f105f2351c6a08d5703be02143ee476f84f209dc19282f702b2077c6a340c39a8a1f446a182df010a1ecc07a8325066e1dbc69b8d4f0fd6044c03e84a90186487a3e8c2df010a1eccc4880f5064a018c1428d551a7a624c11d87d100f201bc0068037007e3524b1e84251a9a12cc6a547d18eee1fec97e47b382d65ef23d2c7a52a811e9e9598d528f4b043c69d81131a9e1e666a2876f864a0cdc1988d3725a6351a348c03d232a34ec142810f1a850bee25d82db316e1a446a0808505f645f4a9f8d47066e34dc3c481df307d1a4672682fa86c31a0c36f428f86c2043461d828f1a86355426293d501a647e21b0c28f1a863554262807d06c234fc14191e318750d8617c868528510a3e6aa92e90d0a34fc2228c3b088210dc6a88d49007e3514ab38d3b232a0a3c1408d3c82ab61bc69d412983ae349205cc1132365004661d80110172350c0388d4b096635340378d3f1a8a037c06784a9050234f418882c30ede184424384f08023030c03e801105de48da061c08f1a9a355425998c68173)) (q (ReplayFast.packedGroup 6 0x3b162568c5a9c8b074c1074e3f82e64a0a4fac75d13e937ee1fb97d299073afca0b815f190534561b38365159d344e68a84731a2537de76b8ed49b7f0074017814a9b2f034c9554d8f828604f449240b3820602ca6abc4a70b8211b424f4d55897217dc20698110acd04ee289813a88cb12fc23240cb81965d8a6a9c1732512459c9414d51896a4f3a6a7c05900aa072a6a6c08727ed352e1ef96909a930494ae54d47a47e48a41ac4d45a77642826a1d32b04b61a0a6a0c123032934fe6c784791eb134f602996009a77048c0f281949a73040c69bc053015d34ce286850b2191349e2d485d71bee161a681c55f1d6133e667c8d03193e0a047954d03850a09fc64e4cf99e46326c1418f2099cf00bc00d826098f70f542354c5f9fda3ea41408d34987730ec7948fa70bf23e8261dcc3b18be0a0479b85f91fd5317e65685f91a6530eea2e8fe6943739341a54a1387be53ea503c6390d4a5baa44cc74b094d1ffebcc977c8ffb09643fdc14306411f8618e935f04b2057c01a47d184020e5440785bb0e8d1ed610094328f671ca40bc87ad11511e9e20f945a8f3316e43cc47a5883e15cc2a94799826a3eba3c4d80314350a8604784c919cd03260648dbf1b2e0a846da422d89d208b23b7cd030ede37ec0ba8c7a8edf05bc0b48c5e8ed7281c505855f14291a4e0f282248d233b14c29468b89fe1c249b7852d0aba0f64b33440189fa1002344c13d26cd1a161b386c3012616ec85c46838d8e19a233dc6f90df6443a2cac11d2501163e1b895e88a670c841ec9734899f0d8cb224415803604f45ea435182925964190433984a6597a197c25902920c8217dd665132d0a3e01a909b07de5f3a138c6c9055902b63a58749093a129408380ac84d31c1450942418d924faa0f1c4af03c6209a0aac1232ee103260648ff3054e3e32064c2a9054a3dfa061c74b039901f607e92be80bf17042534011891e38fa006c00d00be30ec0088d3f05ae0b8c16e82811a86351c6a08d3d1a8a0e6c1ce4011802234ec00680c90186033402f8c3b00fa05546a382d9313e350c6a7879904d1055600680c904e10046061810f1a86003416c8d4705ae34fc3f09882801b055400680111a96030c06a80d300fa22646ab8d550d0643520aac00d02aa34fc02f988c82ab030c02f8c3b048234f4c5280111a96017c61d84af0962354c6ab86930edd00460aa8d370186017c25684bb0972353c1978d570022354a120c23b0186034c13b8d5528a61a14c458d4a801b00341208d3f04e3619c0aa8d37018603ac069805f187609ec8ac8d3d050a350c6aa8113021e1a2c6a78d3b18b6352a120c00d02aa34dc06180eb00be30ec03182831a86043c69d816b03a609c44138777048200148b74271810a020cc324241818603ac02f8079187500360aa8d37018603ac02f8c3b00c6351c0ef82411a86043c69d816b001a34fc19482811aaa0a3c69e400d8482350c0068d4704d3017c61d91571a7a00f406181551a6e043c69d816b0226353c0ef80eb00c65e9c6a098790ef654da120c00d00be30ec1428283048234f411d8d3e8483030c069805f18760a0c13a8d3e801b351c06180cf00be30ec00682691a7e0bec04280871a82353412083391a925dec69e98a5001a02146a08241010e353406180cf2ef634f402f8c3b04e2628a19cc2fb0016000c19281551a6e077c06180eb00be30ec19c8d43021e34ec0b58e4500f10ce617d80831a72021c6a680851a82002c19281551a6e077c061805f18760ce41978d3b02d61ff40a943398672206c06180d300be30ec1428d551c9a34f4a2983508673030c06a88311aaa393433f871d0dfe5dcc2cd846f2c190bee19281551a6e077c06180eb01a6017c61d80632326463c19c827105f6350c6a482851aaa34f4a298da706a3352c33687ea8673030c075805f1876018c6a7832f022634ec97d8d4285f7017c61d80c3019e033400682711a86351419c8291256109c6061805f1876043c1384269864a055469b8d4703be030c075805f1876018c1348281050634f46aa8d43051f0a3c413876b0eee001403c428f8186055469b80eb00be30ec042800b1a82054ca8c90f91a921df4ba1426982aa34dc061805f187605ac69d810f2981055606180eb00be30ec031800d00fa05540878d3b051e206c2678269311205dc3d98d451aa234fc199853f1a8e352c0ea82e32a7909a617d8d3f04d2133c14780c302aa043c69d80eb00be30ec0318d450666351c0ea82e3104e02146a0841507120d42267c0c3310e055220ac2fb1a7e017c61d82811a7a05541cec2b5061d0d4617d8d3f04d20c9414787fb018605540878d3b06f2351c0ea8f4e85f761ac134c1550186017c61d82691a7e1e9438d82fa84d3030c0aa810f1a760d446a5854b1aa6075c0898d4f095e14fc6a885fd00be30eca93828f01d6018c134841f1696269c133882684d3030c0aa810f1a76044c6a783511a9614fc6a8854b1aa60a3c075805f1876018cc238d4d04d204a21a8c28f1036030c0aa810f1a76044c6a780eb00be30ec00684ad1a4e5d942098d571a9a19b4a998d4105ba1e340eb87a685f70a3c40d80c302aa034c02f8c3b0f4a19b4a2185471a96621c209428f8186055402f8c3b051e34fc3d2871b05f6354429a914d23a20a3cc3a42fb8186017c61d8155051e) (q (ReplayFast.packedGroup 6 0xc7a781c6c90459055e21f81569dcf01040cf93009d1f05340e98e8f03c23c0a0a9c1d302da054a6f5cf85304a11b23e9c37106ca47a2148c04f0fa5055e21c815705223bb421c977120b50a4614882f9236d22d6a6e881c8523013c11d88b524763fe4213829102ae37ac18f953f0cda08ec13a82d322b212b4034923d2ee23a447738ed3010e60b4a3f4ff98476013c1e392191ffe5e9c13a80e71ff2490c233848f091a0b327fcc3c71ff13ffe11d804f116b22d43e94ff987ee119a6f5cee12ee2413a1a0c4b109bd055ebd183410872055c91e8f6482af08ec02781570fa75e7c13b41578cda1f4c0ab87a9104a37aa0abc32506820a4421e923d1c563d9c08c816902ad1f4e1a08427247a3d721a0c439084e10f41a087d32f42369c8db88b49bd712b420948b58e3a0a4421e8427009e54946f5869724861d3436486fd0c7e491a3e9c0fd03a6019411d97a722ae09d48ac953f05a60be433692fb0fa641fc8009071212a12b404288b50fb91f4e07e81d300ca17f43e98ff920d64214042838f096245d4a5a434183a60a442138439047639dc83e816502320d04bd3915704ea3ffc81582d305f2021407d916f097642421a0c439052239dc192923b234e37a444e829f1f0a5962148c43d084e0a440a68341024a013c87080d32366369a1a0d7a3009e0d0487052fba5f640821a0c23b00d6033406992ff27810a46bd1806b27fe223c0908341019a0a429ffc31b1d914bfe38e8da6a5f740ac3e9902c9bd74ffc213843d2eda1c7434b863f0dfa10e40279243053e0c94035923d063e48ec87091a722fa5dc406680d506b6544c0c9811708da37ac7ab8f5d1d223d7c0ef87b69bd737ac7768ee11da63aec6b484b100d2020497d4debaee622746f58de91bb64bfc3e957739cc639e473b8e6d1ca60b643e9576d809e490c14f83252eda39f491e831f1eda469cbb88def113a3bd29ffd525084e4ffabb8c3372f455db618d9062aecf1c74a928639079e599abaecf6d1eba19bc79b4fdf9fbe1552ba1c62d03d6188aba0c75b2b155bfe0b78f689e0f07640e98f06a79f4f3c31456f1ab4a3072b75c6a52a495b862658466ad8f064c286812c99e30234678518b8106462a094c4ab01fa04a4928566d83ae07847485665acca59b47b2569180ca019c757566d8bea5b0ab33c06b009a5fcab32c5f72d85597e2828554a107420c7f5565d89fe14340a555978962565ab2ccfff1bd20a9481555fb87d24e2a87dd0fb25e14d1e04282d523254886a2992212ec9309eaba85b5268d2f262db83df2bf6284a58acc2717921b0c58a4c278d821afc57442b185622c5435e8c26ac731c3c2eb8756ac471c0cb63560d8abe4e8aa57c6a5295d58265fa86bb1751581631b969e98c331840b78dfcac03613c0b995e782da3142aeac15f02593f7e31381e71fbd5736a5996f0ab5f56bc3e3513b86e244eaae5c0830b0612d4b8c55af8f464bc28bdc71f22f64d7aac6c4b70ed155c627e93949fbf3f7c1118626aacf07e4b7f55598b6a5822a9ec12d124914f6385853caa6f0c4c1645531840a581aa90d0a71a3d547e7159519ae963a42a86cc210ac22fe2a84c669084a1992a7fcb5529db1ae45ae54cb94761ae452142df85c60b7c7d554c1a60a0b22955d2ab17162a941008a30a93f28cc5018205139d12066109571157111de23b847b0902377297ec1d125f947de2df91f6a4231afc9084d8d8b5636328b1c70f22c5032e01f80ca8fa703f43e954678e166142a2ec0852fbd4aee0f592baa8b716f4b02545989625dca8fac02f23e9139632284e489db191427654538966527aa20c471313547e63af91f8a2531b248945137857644da956c113255946960f391a4a87303dcbf0542b81da5edaa14c4cb2415502e0b4976ca80701bcbb3535d8ade4d729fbc75b2b194c962df93249a7306f469c4d3b836634ea9fac0812f694fae0839808a7ab01acba0517780ca45da97dc0fb25f547d600d91f492af16dc4ab53cf8b7a579a9d0c1692c454e2e2e095ae89ef171c27b51cd8b56473289ec05922794bf60779830a5e30764be152e9854a5f1296ec1ef279108d60f88123037608d21d1c3a30e9d4b4e17a931ca3bf05b48ef52cd8df60d22960c145027e249295fc5c70d8a13a41fb849ca5630bdc13d52aba556080c1048a74a557575450052a38b660f7c2af97f0a22315948889146a5231c5c2b88736a50760cc15652818fe20cb293ec6450d5549ee3539402a49b3d9439a8f4aa46f1b3487851ef840a47ba917c5970aad48b61048561293948961398246a4471bcc196521f8ebe17249d09348a2431724890458789ea4e2c2c3812f2cd9486e38d841f2b9948462db96388f331c143cc520d883e1c6c27e8550a3f704d499f51f98b92603a8fbd3872e264c928f8c6312d3d47beab294752c0d478e27f96592509476661686cf185d3be677c8cfaa3671c6c2ab51a1a13a058a8b3c6b90d822b528b1c6372815457638b8f790dfd454e361981c8fbf02143ef514daab240f289fc6392cb9436e2ab8121280942e6bd3827b05ee0d62850c18d05e534961a3834905ee34927d7cf2d1d4605ac6654fa7af4e0d641af82f703de0e1a7c6c34f06393dfe1a993f29eb318c45094f4f90fe5a7a795c4ad09b53c8e02283e32f5a025a0bdc06500c605ea790c5650e51) (ReplayFast.packedGroup 6 0x1bd41c395652b9217641b8910d19f60b943c6903691a3075c107467180e201bc338904c908b254406f80dd00de01b40359007128e1a447d78ec10aba21144688ff91eb624ea7fcc06f00da0d0cba2836b1ff225c2468c94700d601b446888450046401c00b8151029604bc348855d12a21dd4037806d06d60d0c9c98371269624fa468c5d311a23be6038806f00da4b349b048d180d6251c4a8806d0d2215cc4cb8209194216c42ae884502a204bc998860701f23a1c0f08ec1097201bc7d780df01ba0e1c77c82e3065223443948769114220f4bab4845928e0544097806d00d61a442ae806f1f5e401c7a4895101be03744be9009132e16c41048e87194240442e994bf108a508c4a2838706523be2422c06f00da13cc9668517128a2114194901d901e0a0c1cb501180da01ac3488ec7245a14e44319463214e55944a25009928e01b403585730d21251e06e80cf044608ac2e4900700e201ac2b986ef2576185422584510e9e196c5139833128d401e06e80cf00da01ac803822b044615e40a3876ea00f01b4035856f0d213fe633790a89f0f5d24036806f1ebf4b34a114cfd80da01ac67e4f5b870e0dc477c4f539f0e1bba7a4d49b12a25bec35380df01ba0e1c0378943134a0dc49cf4f138b8a5552783c0f9001d3b76037806d2ffd3a4635c96349d1f19bc76e479380de01b43c94e7f84fe375e1428cd69b9701c403792372bb5086e10d91169aeb016cb7a48c18d520fec2be87370e921d2c9c6489d8b9a14ba416c6f90df615f488746af829a4d8234bd42126f61aba0cec697033a066c7124697801a06646c5469581165602347c75f0c4d12867b585fd211d003ec1f800f094118fe0e981df1ea50bbe04080871ae90a46c5a91a8825317e4094415785220c6cbd1804f21c2033417788c1029a08ec035815708661a320abc04f21c2043417781570d1e1122177c04f0476055c14891dd2f4643840698da7088e0c6c218923b0e3a230434a9243053e19b407580d5234e110c17785f11e0639fc41686cd0d2e18fc2338dcb113a375c3c5900725b236da6ebc82520425ee4812489d89620b6c1a0883100ca375c0e9889d1e91375e986882701063c4a6e5c06520120b6c7a590532092371c0e984b725e922767a28d8522ae3d2a416c8c1029a0a4411d8157088e013c87080d31b4e0c6cbd1871d05de10c491d83470d2a490c8d38f03053e03548d8866d0d2e18fc233905720a25ee440e87832096404497c8dca85df013c11d815705224774bd190e101a6369c223831b086248ec38e88c1029a0d1c34a92430cda03540668325234e110c035889d059a20b46eb835723621a5c31f8925022e0bbc6ab846685df3c1c0ad87b70f520bbc83a4dd7a3624142416c2912476013c11d815723ba5e8c87080d31b4e111c18d84310e3a230434a9243234e227414f866d01aa033419291cb088601ac36686970c7e24947488d5708ce045c4169869104243e4882815b03a63c12416d0451bae20b43c587a925b244146b94dd780ca407c6eb90791eb60b6c25b81d325ed20b641685810bde3a3c0ad87a10f064b646ed482d907220b4a878dd5203a11f4a2c489d809e08ec14897a321c2034c6d3831b0d2a490c15e8e7f06bd1a5606684470c565d9a346d4ad1dd90a4611d8291063e08ec0ab8ff9113a45f4460804f00d65ac41ac835b2f4e1a5487080d101aa1a347af5191984a301c5f68ba1178d3d7ebd3952524861c7434b863f304a13542248f5f0ae617ba346c68d1dd93d7ebd3871d029a1a5c37e93609a7f34fc7af517586062c725f7c7030e0a2fba8abc0450fc712ac23984d90fc602627ffc0850102021c6d74e6b8af217142974e6787763b6244ec04f21c2043406697a3064a08ec0ab8ff9247a19b4460806b083e3bb431c892524863d9408b81d302b61ea4412889d1cce54d4735489d853e013c870810d2f460c948d3889d1bd13fe6027823b00d619fcbd190e1019a3bb27b0c89d1ec13bb6b5a97329dc741948348dcf2a0241b276cc06909764642243c48727890f9e41383e69daf1bfc6fbc50d0a1600d2460c8c12f465dc402790e101a6369c066823b00d60c7c0908df691835e8c02790e101a6369c4608ed58d4e37ae1a796fa9183469c02790e100d648ecbd180cd01a603546d388c122fa3b5476b8deb08ce5a2492186c905993b5e1e993ba9dab3b5cbd18ed5009e43840698da7021a03348d3815704760924035849f1ad21a54224855d12b200d409595112d9e18bc7808bd314822f1a34ac4190d2a00d276bc04f21c2034c8d7806b009e438406680d31b4e5e8c460831b1dae3b5438e810d02ae49241934ed78dfa54f276ad7a3118245f402790e101a6369c066823b00d619fc1ad871d1bee04ac37f4df792b200d26b4ced71bee35a46b148c1918239fe02790e101a6369c066806b1cfe3a464928123063d39fe02790e12f46034c6d3871d019a08ec0358e7f0dfd230602790e101a646bc4604e7f9a920c7a460c68f2f46013c87080d31b4e055cb759243053e0c7c4ac88c09ad311f477148c1af46013c87080d31b4e1c7408680eb01aa03348d3923b247a08ecb33867f1db23bb475d8d691d2239fc77a8ee11daa01140e884b105b6230276ac46f1dae119c76a847d1ac51a3ebd1804f21c2034c6d3871d019a08ec34784192cce)))) (q (q (ReplayFast.packedGroup 6 0x31dc2e9933a8e0f428c4508851038e05fc8e6947311d519c6010806d00d61bbc2e994830e361c1c348890311ce23e447986708e0f008437794830e361c1c2e9899700e201bc03587a11206239c46e88f928da16c447987750fee0dcc36a83751d1e3f6c66b8f0722251e8601089970f4215942b0897c8f430c34180894283ff009c1a68f868043009c010834d03fd1e4ea5c89028edf052cbbf465b8636125cb8540218042250a305c563026a2f22189c70927bd09b6038806f00d63dcca6c8fb4804323fc2b98313004226d42b189788043008418981ff004e1d7c2e2862d2a9201b40358437126a0c6c77e817702da322a010c26d004e07fc067821f0c26182c869802100d601c4228844b0cb6009c0118017004a052c51386c924ce0c82189c26d004e07fc06f80cf00e201bc036806b06020c3410f861321a61144225865b0d5652b48da95da861b01bc036806b1c0a0c6c67c97c71cfe3a72180c02700da01ac1d3839b291a381418d9493190e0ca4686426d8ae61bba11cc31b1c0907fe2b988ff004e01b40358023002e1dbc348821f029600862e280270ebe037c06e807100d60084a1889610d3e184cc0a415b921e23da013c02703fe056c39a89b503fe009c0ad873504721e4c1b5855d12a21ca445088ab101e57a4136943306ca24b40ff802702b61cd411c879306d60d5438e855d00e201bc220843b0d4a267448a94a312ce484485689790dfa5282136c15b12a223fc1048573132d08e64d2802703fe056c39a86ab087607fc013815b0e6a0d542ae806f00da26d4394889f214e08e418d89ad04da1a0c37c834b06d657aa136c02712a207fc0ad8735136a157439488ab101e037c012892d053a57a41b583588473009c4a881ff02b61cd44da855d0e5222ac40780df019e0c4c47f806d00d63cfc9b38c5d23c224b20adc02702b61edc11c86a7134a534468d423982b607fc013830d063601ac3db8c6900da23fc70280dd019e088c62181b5189601040cb895101be476c3d08305060602543c287cf00de335c79f899d060207e412483550d5626d4192866d0f2609b41b5823928661d0c5204c43861a07fc18d88ff02b6037c06e806d00d638148ed87a11e7e32a406782230b92072c89b835e8f6f23fc0ad81ff061a0c6c06f806d00d638148ed87a100de3a5c14181671c711e86036806b19ea1da6b7c8e50861b056c035830d197e39fca348cf4861b1da4141946906191da60ad88ff01be01bca468f7723b639fc7dc415b91fe037c75c8f5b23b6056c1868283050a32c20adc0df1d723d6c8ed806f00da01ac0ad8c7929ea31d20adc0df1d7203747ad8c5723b6033c11181bd0366065c65488ff12a201c4037806b00c2056c6648cd11926310c65883050602020c0ec92530f02209c2568ff90c26525a0adc0df1d7203747ad8c5723b6033c11181b3032e07fc035876904fe325c0ad83250652001c676415b823a0764035807119de056c3db87a119761ec40c185812b891da606f8eb901ba3d6c62b91db03fe033c11181b31952009c4a8807100d632e46598c91060a0c0404181d9023a33141aa83250ed212e42568cc10c2632f2662c06b00e232e435389a529a219bc6624c5791fe037c036806b1bea37cc8ed901104fe315a6f9c17502de0a046f94df982ea05bc6fc501180da01aca474f5b91fe07fc013831b1bea32a406e80cf1d72088c2e48f5b136a1a9c1a794989eb723fc2b1893512f13cfe4a8830326ce24b275cc8ff03fe01b40358eb9063658047ad4eb9a8d223fc037806d00d63a8667c97c702ee05b474e827f18e932a647f895101ba033c037806b132e08ac1048ca91eb64044a348cf89953254447f899704120374067822b00da01ac6548e05291a40441408f269d2f01bc03693d31d71251e64f8e8502de3cfa186c8ff00de0c340b78f8b05023ee2186c06f00da3a5c1408ea0804f23fc0ff80df019e01bc0358027061a330c18d9837128e009c4a8830312594076036806b2a31404618d81fe9dfb01bc03587e99e5232b41408f36804f23fc0ff80df01ba033c038806f00d60c4c6618027063660dc3f4901128a2088c30d85c908a23bf43a7501180da01ac0b2817119153136a28819f18991fa647f895101ba033c037806b132e08ac1049450804f1adc3a4874d0d8e1b244ce81ff00de01ac06f80cf0626330c18d8249135a18cc01389b52c4e29044d2855d0d3e1fa2013c0270df61cbc29487e8928f01b40358cf702ce3aea013c027002e5ce439b857d128d402635c93b4a00f12b42064ff980e201bc0358cd9097233427adc06d00d6613c638816918a922760a3889c9a3701bc0358d1b19ad3a3e038806f00da3a3c7554f538d56113a73fc06f00d639fa7a4c0ab0d920b424a3c4092d6d21168b592f08f1b1afc951420b8d7e18c487a41ff9e9221140ff890311ce082c2e28579253655c434f896111c60f64baa88f8841721140ff88e712a201c403689970ade13f4a7486ef295a508c0a385d311ba47bc46b41ff908a3d24481884512a201bc03681ff04160dac1a1837111b9082e4cb85731ea507fe7c381ff0abe17c44a8884501ba033c037806d00d608ac46e8e871e5a32848518329203a22aa0ffc55f12a2211410581ff11ba428c450889f107a429c3f691c3108a23742d8895101be0374038806b0a2e) (q (ReplayFast.packedGroup 6 0x37a03bc1ff004a00844cb8023002e01dc2e985d70dde52fc2ae856f063e052c2e181bf11d6037e3e7893e80ef1c2401285a70e9600844cb802700ee037c1d9836b0f25037e4cb80dd019e07e4112974f0b9a239a03bc5651e421dd4454836b10d24e741d9406190e25cd2012c02500c215bc4b0869f0d550186012802100c101d61418eae80c315bc07080cf00e201ac227845107ea13c2012c1510042265c06e80cf00e201b40358023002e09b437794bf044a052c2ae830106420c7c124807500c2009403b815b03f6240c46b88e70e1a428c09988a70fb2099422082891a32321406f85b52225037e0eb84b901bd0996037806b299a51b466d41fb80de01b4035820302ca31d4642826b08825334489415b920a080c46e40778dde01ac6538441195900960118017029601c4037806d00d601dc6558ca518e2327425794c50232037c0128905026a24ea012c06f00d632740368c7100e232940138017004a0ca41358ca308260e7c1cd88250e9e514464f94cf0cba3104163826081bf2374135829080ef01c4037806d00d617e407e8e071a3a322466c88cd11ba12b40e9811904ce45ba030c07502a209b4038806d0dde0c04011801702960c7c190855d0042265c01d82fb01f201842fc81710bf6240c46b88e711ba01e40fd90a30eee228440d879f107a58dc1888ede80c3054413683010046005c0a58321063e01d417d80cf00420374112806f00c20c3479a406182a209b403683010dde009c011801702960c8418f807505f603e4124855d019e008406e8225297e037c14183a300c2059c03b8e8480c300ec0308903119a235c47388dd28da01e4394813304ca1a943bb88a10ec6056c43883dd0c6a1932186c07100de01b47418f2f03c204640b391a921f24f8217dc0cf0042037411294bf0dde0bec186802701be033c14183a3088201dc79e43a3a99a4074a36430d80de3cc42208f3685f700ec377855d297e01c40368021132e01bc07a81711206235c46e80790b6a07ec38687770ef6444c40d879f2c6e0bec3d08ea7086a12e494b8ea485f72374466807100da0184a368267299a464c22084b91db501d60a8826d00da1bbc1808023002e052c18f8321019e008406e8225132e01bc03582fb061a0dd403a82830e3651b470383a30bf251ba1d1c02701be033c03b8e1a86eb38ec70c85f91c6d0c3662a8c6b0bf2319a17dc02701be033c037806b088260dc03bd1e5258d01d6010899700e201b42ad8505121613cc3778023002e052c2ae80cf01ba0894a5f82fb08760c34703807700ea0dd446a8919128a264c101826704ca17547108df11c3e0eec0a743758a0a242c2798729114220f428b85d712d90c36481877111cd0bee038806f1c565d1c34e948684db05440138023002e1dbc01080dd0ba605444cb80cf00de01b40118017044a052c338855d04da2464481897d128a0bec10181350e2251ac8b0426d8046005c0a5831f0ba6018418688d7119e242448285b10e1a428c3ba87f722265d3c450836b06ea0dcc25880fd107a1e543cb882710022094136430d8ba6444447f4151804205441d1802703f2265c07080dd0786174c2f7818d2c1e24ec18689448787265c63b94bf078624ec4a29709127d0f0e013806f00da0d347af43a382a207e401089970e220e8c1e1897d0b6215843028c771326175c27a91612ca2349a302c711132e038406e85d30bde4d348b043c38042265c0a881f90746431c2b2889f1152429c43483c30e22009c0fc899701c20374037806d00c2174c2f7974f0c021d5c30287f7031a234c2d9836b06e60dd49b2895b2b2e09c49659400878700844cb815103f20e8c2b290c7115221a49b888a7110231dca5f87b7130a09ac8b1898687471c4448188e72e9e174c2eb8c7711d50c36384974e8603009c1a68ef8840f04bcbbf41fd86020c320a8c1ff12860f0c01081ff0ce215744cb815112061c1c4734151804e037c067806f00d60544a698f911dba47941d1415180da01bc0358faf04ca09ac1338ec10aba065c010899701c20374030843b088233f4a3083bb2a6a12b440e918f0f064a3c0a8820703fa17e48c98ec711aa4cec2f7415182a201b40358e871942361403b8075037245dc77d47a180de01b475685f91d51161e038806f00da01ac66d8eaf02d65d721e1c021132e07fc338855d0f420f0c28a8f21114220f442888f71276161c63b893e8b0f16c42eb858691ef3c844548869114220f438494bf18ee1f3c70387f71b9604bc47c85a926e2444c2ff820711ee4efca4448f780e201bc036806b11ed23e63fb870900e201bc036806b12da26142d8974f04d61b54889820711ef3ab47ee8c5b19b11f3e790889f0fda229c44087d9114220f438485d712da16c43db898504d61f3c28b86f10dea5a7c479c75106591f3e037806d025e0c84124828902ce05c474147b781c2037c038806f0e361b84350451592fa14542eb8c77132514564a287111c0e04bc63b8993277e20ec853884f0eae594485843c3804207fc33880e101ba17bc2988027031a4f5c1af934b0392558c1bbc39f0e9d09b61368311aed2401c1e1851484db009c1c4807100de01b4035826d1bfe0ddc640426d8e1a009c1c480df019e0c6c13692c70d6e3ac4188829f06d11e8648188e711ba1c1e85188a1107a1c1c097960d11d6) (ReplayFast.packedGroup 6 0x598a1f9c5cd028e0fcc99085290a060fba741ce81150a16b454e4e818b7616bc5da4e7f952e16b45404e5186ce2b425d7c5af175d38ee38487549c432b141b38a669c3f4484909970a9c3716e42db8a849c33038c1be94848d3323fc34c4e0792e21892175ce4d05d537fe984814a9bef1f44b984df5806a234cb5a4df398561aec5e64df1876e149a6e5c6c72621344e96d95ed192d2f8e52186bd13c12eee6898bbb0b6e2f8a6e3cdc717ce16cc5d44dc78b625b9a4d5d80113562f9a6e2d1dd0c5a13bc8c04dc386d657a26c7c57325b6516c2334c0b8d8e302a68dc63b1a35245636389149b0b0c3c66142eb84ee0bac1654d4981a6039c2784d458ae65b6a6a1d2cb0c5134ce091835a9a4f55242b785bf0aaa07dc99940a1aafe02848704d21af5608041028a2e9a3b0fbc31d87709a3718f46494d1995c22f0c9da8bc49a2f0d8c1b28a529a2716c42d98ba49a034474a884cfd945a157c50c476d87d61db2678c36b26a533be019801f04c133ae3a6859c99d316ec5d14cd98ade106c9fd4cc98b6e2f82662c56f09fa552449a84212a95330627f86fe99730d94c134cb387060e140744c938292324a658cec302d63402656d44f08cd32aebeb852899531c242d485d72225329637e85472de5327e0498b1692770f0c49d80e8993b0f0c2294c9b86f256dcb07468d82be1a3264bc5e32c41324e0a08034992316cc2d88ba28dc324b4473441dade610743704c8986ca389a641c50711f13206091814a98d70edc0704c698fa2265a62ec76f06b1316e2b191fa98af06349a581fb189f07dc9c44c4ba3d2559c8604c4587b2310e2b69570983716f49884a2786ce59124dac71b0bc6597a4d6c5c70c59269605585cf039126763b090c492eb051c2e68974932f1d7c8de490b843e490448591f880430084a5c42918b9e0a424c9ced11a1a05ac7aa4987ab6a0d2a4c2c86f10f659024bec4fd11f125e63a682d08a5b14b419085030a020964129803492e30354072822292db3a744b68f2702de3a024b6ce9d193525ae2c1922092cf259c4b5847308e2370a4b5d04708fa3712013c0271a4211c423e8c4692cf371c82984792091258e9bc862c851f173405581cb03124b443fe832104a60a3a4adc2cb257a0b3a4a8c1ef2d6525166df8320928706546a091ba927f00e4ba9493b844218b23edc24d2a860c0c3ed4017802e33c234ac0170d291a3600b868c9273005c76b492d802e37da492c0171dd9246600b913c922b005cae64913802e4b02487c01725b9242e00b921e9213005c6994905802e350a150c01705411f8600b87e09207005c6a448ff802e249247cc0171d3d23de00b8d8e91d7005c64148e7802e3512471c01722fd237600b93c091b3005cbbd40b9802e02e2147c017051d235e00b982491ab005cac148d3802e4caa467c0173071233600b959c903f005ca8a4801802e5c723e8c0172e791f3e00b968a8f6f005cb6047a1802e567a3cac0172c791e4e00b91448f1b005c6754771802e57fa3b7c01721851db600b8c1a880b005c2024757802e573a383c0172a251bbe00b94108d3f005ca0e4697802e207a338c01719d118d600b93c88c0b005c6274601802e345a2fdc0172615175600b93228b17005c91a4587802e43b228ac01725390fbe00b90c881d3005c07443c3802e42ba01ac01700690ede00b909a87670d94100839887470d943e84375a1ba1392188c24929610c3625784d8860316dc1ef878d0dd61bb49f694fa85f7484499b42658ac60992148c0ab253e072c22a858a84db1b2405582ce84cf115c34b4265a4224d520ffc05300aa0c820fec5bf2f1107ee3fe815082b70a642e780ab02b60f241e992e282b7005cb60803506ae5b4a0a8c01726d64cd414c8df6826707940d9822281c30fbc3fa40df802e050cab540dd821e55ea067c2730ed9009e6898c44802f009c00b8353004e005c3ae937e815f0eec1f140718d8a42d2037c5d329c501b68268fc90cde417a035c6bf2e7500963a583b680471d7c8cf40218ba647e200bc0250042265c06e80cf00e201b40358023002e01bc48180df132616fc2e085c312fa02bc4b58225029624642b08e05040604d40068e211c56024c220843b1c4a540470f40df80de240c0128021132e009c07080dd0b02175c2f786ef0ade037c09981b7037e4d9418f4133804201bc48189970bae038406e85810bde1bbc2b780df03fe145206fc0dd019e008c00b82250296381a03bc6bb278501be0ff80250b4e00844cb8023002e01dc03788ff0aca3c843ba88a906d621a430081f901be16fc2e1814b1c0e16441ad40df83f2265c2b280e101ba17bc70380df0b9a14840fe815a81bf008c00b814b03760d6a037c0770e121c040128021132e008c00b85d30bae037c03788eb0dde16fc2e085c30aba239c471814b11ae1c8c19088a122a6236490894da81bf0084012802701ba033c11281b726c901be010899703fe009479088a910d2228441e85650ba6169c3a580cf00e201b401180170dde15bc06f85c10a0a170c057855b02961c6c190824902a201bc49d890502b604cc49c406f9e42229c3ec802704d60a1c14482fd2ada3c8444f87ed0aca01bc85486cd0b0e0cac220816706e9054600b80cf015e25c44b18913040604ce09a860727d2003206fc5d30dde15bca5f85650bae))) (q (ReplayFast.packedGroup 6 0xc7c124812f0c961bc499f436f82f62fd20d2c6c507e24e2a0d1cb9902f7068c0bd872106aa069439488a111561f944079697158a0d8c18195e906d60c741b6c35904925c7a0d2c17b1655068e390835528ca05eca7f8b550e4224ca0bdc72106aa4114498817b26460c3c501870d0e4622ac40788a10fca273c4f08be30606478445692ff2016403c0d186570639068e1b381a503460acc6db8e490492014c29193b682f724c4822872106aa4c8c80e817b254641120bdcb71264624c4822872106aa407438687231156203c82f88a10f764c34448958506da0dbc1cc88a90f5a05ec3908355044e3d441f38f4c994318e470843e78a1e19141fd8441088e10bc7a28f4b2fc632847a3803f095a0eec1f3530d93324c5c48b52a38b8a258282fc201243124c65b8930d208a1c3439188ab101e1c841aa932320be163c49892a2a0bf0c3c2b9900b0db60c0c8c4905e96e341143868723113e429c450888726462dc2951c78d0062007c6414b718e422dc498592a2a6471c847539044a61b411497a82aca6171a94760825726b14bd63908ea6a43f1c8493a5045a5ea411451d8b93243e2aba97fca1f1912273a97dc24925f31c849ac50458e4249d497a9044a5ef0c741298eaca08b1c841aa870d0e46228441e9045063d4bd6390870d0e46228443897292961458e1359162a03b407418e831f05e6097c6404951831225449c447b586ca1ed2974d15925c75e9c1ac52dd850640123cad4a30f2a0902968c5b52cc14b36521932d15694b060298c80a57b2ac489e8a3ca5772e9c2d98be4a28b45145085167a2ce2ab25b8c6bd15ad2d865b0845716e141160979044a56f4f747038baea5474ed45cb5267a5161b1c933529d9b2e17ea94cc24907b245fa3e6c7cd10453d6e2dc8f5aa51b0d941b18a4ca4cf5bf43d05249a44219ca4f4d38713d1491e35e981ca46b0edc14c94469e6b3cd453e521f86ca4cb290cca7704122a9a906d415065e24128bed17d2bba55e45c3479381da1e4a0c7c029031d0a3e0a3828e82a34fe40a841fba7f207ea180c55f06010dd62e78374868303fc1a051fb81da4ba28d7c0fd235d3b1607a8ec4a3ef1a94b6f47a78d4a1e9a890c75f22410fce9ec83f2819f190406751f58b864d8a416c6a91059479608892baa38700c48fa42ef81060bba5f7c70117dd207e3b7881e91670d944594d4d80d235326a5c6bf1a95340e2d88d02a37b0194b1d51b785b6565a3c9c045256d04ee37e8792808f011c09d51b581f661ea03ec1d700f92356b5888d4a35f12b494c413982ea04e28cfd6b12ef12416945890491af5ac446b478d8f1a0c728bfc26d27524a7a8beca7113920824550517786ce2bca8b5c9bf06ce274a564cd1514dd29ae565836714d529a68b58a6906ce2b228b5c36306ca292a52bca5715aa0d9c53a4a5786c60d9452b516795060bec548515787d208b28a9c01f0152016caec4c4f829600c409197d1189e235a8a2ca83166644f61009606a21f479c886c05b081143d638d841f09fa15bca0250eda18a4f92514ca290b5228ca864cb9317da322455750c782ce3bba383d6a50e0d3c769ee8b48915f3c7473c8f67115e34ba505c5b514152ece5d98a9b0b5a2a0a5d9c5af0b762eca743d6811d0e16ec5de50c587fa0fac64983b72a5543069c385a712ba14be29390c10a5d430e20f871b09fa436c29550c18a02324a857c44f21474a34224509ba47a6062847c21f0b925c2c09181c8a0f32a4c1b28b7a85230f641485075956a0d9c58c5057950a0d9c573505395260d9c57a50518e8a5d32826caa106ce2c12824caef06ce2a32823c1b9059141165f693a32e6e301a812d60b0dfd40864e4836713b5407e5508365170d3d562b98f54a03b095c4a24ec18f4e5b74b6f4e1fa5be3b0204fc5790b9a051c93a93211cd61d7c10f970b1c3e1d3c04f91aca02326bc98d899e862b0b0418a4ff9aaa210d48fc4fdd8b8a3ae2703c5e325b647dc70384669fb715bc9064fb58e3647227c3cb3f0ac627ca73fc25f140d2ebe73f85bb175d3d7e14c82469eb716dc4e04f558a0a178cb0d4f3f8b821b24253849d0152028c22f8f3e9e4314147904f3f8ede235a79ac5a914fd3bb67768a910b6e2a0a776c5b90b762e9a70dce1b1dd93cbeb6f87a705f246e2793c2030c0d3c8620f871b2f1660aa783cf07152616d45f34f078b6216e45534efdb02e03a277dc9c90b76283277cc9ed06e227f277bcebd02de33ea776cba90b762a4a76fc56f0a553b7664983209db70d64be583869daf062401a4ec786b60d640c3977501d1027612c809d05a13a9e1aa9464831f0d641ad8297031e03a26bfc18f06b535ae284815d031e04b2674c5550846156a3e2c7c51ad635fc77b4cc99d4e33a2648cc9119922ee2761d5ed2e26113a728caab06ce2c3a674cce91519345e68b8e5114e12b4e5698a5506c629ca569c36506ce2b4a59dcb4b0abe2cea67ec19305e521864308cfc9d8357b42a94eb98e36107c2b784fd21b624d2757c0df06413ab606f831e94bb29742da85bb165d3a9e2dc85b715013a968b3962d17213a7e02c80349d2f0c7474b831e9d3b158c5454e8f81c60a747474e9799ce616a34ec71b083e52b434e4e8f86fa0d6252eca5d0b66298a743d68115491e9e38d87a69d0b2d9c2dd8a708a5315e48a845038b76) (q (ReplayFast.packedGroup 6 0x5ec2b1826703462de45798a908347099c0bd85650142068c1898c4307b2171438687251156203c94d8fdd12c2451495e95ef227a2ab2189c70d0e4a22ac40792ab2c0e2a920d1c0a117164a6c7ee85c518862dac5ca896107b2068a133c0a102f6158c90f8bf4834757bc5c840a182f602847c380a1034627940bd855d04ce10044f386bb243e26f41b2831284cf02840d189e502f615744f6921f137a0d9438486b919a6473c1ec85af13d1068e050817b1f0e0dbc0bd8565014215740d18267254610045318a5d165e0d941fd86bb2186473c3858b4a84cf4a8c59141a386de05ec2b280a10aba099c0d18c4307b21c0494d87090e4a334c4508a6519722cc20d1cb4914c6068c35c83650b4e588c8e783d90e16430c5a5426796462c94621929b1fba0f641f58b1f164e381c1338b2086df05ec2b1921f01422cfa0d1cb490d723ae4aa4899116950286386836f034602841f383970e4a228426786bd25fd133e3868725114227044dd89d717c6389a1f3c0a103460dbc38683970e4a228444f8887214e0ab41f38a1f099e0d8c35e93dd0b5616dc35e913914125a2451244cfab921b3436791f713b90f9e0bd836f01420e5c156870d0e4a228443887b507ce0d8c35e93dd0a2216aca10913914450f9e4ed8633142613944ea439781421c841b789d30d7a471c450889f110e429c9da89ff26160e5a050c17b06de068c05083e70e1a1c94455880f0ac6133c38687251156203ca0682011525133e2b1913d149902861f3817b06de068c2b1870d0e4a227c85382ad0b9222b426786bd06c6473c2ae87210fea1b141fb84e92e4e0d54050878d082e112a3fad1392b921b3c36691f717b1133eae486cf0d9a47dc57843e782f6158c0d1836f0e1a2b2c35e87251142227c44390a707ce1c849da930b16ed0f9e3868acb15d62dd20d1c36f02f615740d183e7243e133c4e084010fea4f742d389608feb1af435d89d4899f487c1f381a306de1c340bd89d3137e45ac35e855d08024f7c4fb43e783460dbc386817b0aba0f9c39288a110e213f44ba84cf12621fd2267c9c10e1a2b8426793dc93830d941b189ba899f1c9445188a10e023bec66983d9270e133cc1385af1411133e4e2973b13810f9e0d1836f13a60e5e60f89fc83470dbc0bd856503460e5c951855d08025b341fd89612402169c9ee836506c629421cbc1a302f615941b7870d25462b3c4b086bd0b4e173456491ce834705ec1b7870d0aba1c843808725114221c493a81a318860f64a108d1718864a6c1f58ae11c0e2ebc43541a38e4205ec93a81a30aca0dbc94d8ae1072e345cb2d8f1c872f1c3439288a119a60f64aa485a7099e4f741b28a50834705ec2b2836f0e1a157439087010e4a228444f8871110e429c1cb92750346310c1ec94211a2e609c94d8fdd1a310e5e94d913116ca2b24c138a6e86df4bd41cb836f07ce282c53894cb0e1a1c944508c89143d29c638687251142272435c92fe94170dbc50149f993f2157c4fd43978e423a9c1cb836f0e1a1c944508871188624c61ec942114750e5e3908ea706de0f9c0bd855d072e1c3439288a10e024a6c4988a7106ca473cc138a0a94e34a6c498870d0e4a227c85388a1110e272466983d921864ed44e543978aba27f435c870d0e4a334c450889f07b2221c85390c3276a27fa1b7d2f502f60dbc38687251156203c538856307ce44f4390839715190dbe538836f02f529c63908ea70e1a29c439288ab101e44f43868725114221c40bd8a8b07ce157456a8c4325360f641f595fd28424ada1cbc6b9072d2b563868725113e429c450888710e22a2c2e283e70e86310c75c83d928424ed45554a7192661c341f38a8b03461c9445088710e0229c4c138c4325360f64a108b6694e31c9444f90a71142221c43885c50e86310c75c83d928424ed45c741a3834629c2545c17b0aca158c1f38ad516e6158c2b28a8b15e70d94100837123a92b560bd856507ce24cc3868ad52536580c9ee85a72cb659a4aa44ad58e421d0c1cb901e9267096c1fd920c92631ae435d8a0c87cf1c847538931299628ec38683e692631c8475388ad82f6158c3dac72124ea2fb438686b907cf18cc97d90be872f18ccb9490be86df158c5bd41a3988a334a0bdc17b16ba05ec521817b06de068c52b92cd02f60dbc0d18a570e1a1c8c45087bb0e420d5418e831f00b24424097817f0246052c1cb92a314ea4aac5c585b503550e5e0bd836f0346295c386872311421c841aa831f063a0164884812302962b5453a887117223a9470e92d107b2310c5c541a383460dbc386817b0e420d54b52831d063e096c12c812f072e052c091835b06d61ed454891670e4e0f9c54d43978e420d540bd836f03460c7c097831d04b2094c97496a5076e43b438687231156203c45487ad2556089c3d9817d1e5a0a0c194839687cf1704627436f8e420d541b7970d03461c3439188ab101e05ec18e92e9063e442409792df031a0c3c45683e706063aca456caf30e4e2bfa1f3d5e916310dbe390835528ca05ec390835506de487c1f38bf5115a480c386831f18ae04bc3938c0c915b1c346818c1d01561b24b52831d04a6455c75643e79e020f9c5e28beb0b6e4f721f3c70d0e4622845fa9211179d0dbe390835502f65c3461287450e861c3439188a110e21c841aa836f063a) (ReplayFast.packedGroup 6 0x228441e882f0e12145c29c86f508aa119caae90fd06b233e41b590ab2972415c71096f1065a17e41358483193e2aca61ed6a3187933ae37c86fd1c92156c33595ed19d51bee3af8d8e8a731bec972859d0a7215245998d9908952bce4a28af2a7bf0c84b5294150292234c1fd86690e9a2582305c60b0ac61bac17d53dd8d7e1b0455d53d38bae44423dac5730f694f3eb628f8e931703444c553c98596393459953c7a3ce353a9e2c757094d19f633e94ac8d7b469c35e53c3a34e111424f53c1a3ba11429dfc08d0112033406c9536a76f1b14ac453a9a34e48ec166539fa3ce3a729cecd4925854e6602890e32f5d2856515845714292dae5b58d0e99a33dcca5b8cd0a617235c1f4930aa71b0d94aac5175a2ea2e724c2c98529614e2e17991d521494dee1e186249dcb0d7cbe589429a9f43cc7724bd59a9e2f52296d3d9028e14b41fe83eb04cf099c01a431580aa0c529b7d54315ed1d9e0988766a6c7339ca0a43f38ade0fca59dcb3b2cc14d869cc954296772cec8e7532fa3ba4cba74ed10d30920c824e1c9c30aca3a729aacbcd0d7e308a9a6d34d153e16b4543534d8b7616bc5db533f8d4a5fa299dd33d270e45149b74f4b849a3d2a99bd53f06394cd618483a726630f0c3164fe98d7e2ea2105c3df041529c618e825314e13e8e7f48fa32d5e09fc8e0902ca65f0e9c56a8bc4a27b477489e90e0a65b2b541da4a7d952e0bec53e446589d21192995c14912f94c8ea0a90f4a1d71014875530b8d925a941ac88d730820a5c3ab938aa5ff30bc35c8c28a5f72ae42da8c20894b50f425252f585fa57c264ec57319394bbe1e1844aa4731c0c91c4eb39d662f4a966cdbf23f94af6a37947ca1330f7c84c4d5b801a31040b38d5a97bf04d45ef4d3d9a7234f43164903806a240c0908554a577114c20d84f0a56f014c0a54c6b829231ac64952998c5e4cba946d6772bf24b6a6f8c141029200d48f38df097b32f642d585b717614a063758f4a8ceb18c433a52778d822c5a4fcc9f90b7216ac54e4b3b8e161c3459d527596ea158c4fe521fad7230042d58be68bff17fc2ec87f69fbb1afc3a34ad98d7e1b0456f4a7994f23f7456c51fd85e647546a04fdd94f23f728eac0e3053a5f2a8e8c3df2ab6284a8b5d2df2712459e0f9835aa2a33eec11a93889d134c7476d4ca3994605dc0b68c7c9947328c0b78e88a28b0fac6494cb99cc63b4c0b28f5696ef32e45bb8c6ca27b13bc3165123ae86088c316510182923d326f8c1491be128f6a1094ab1479431e3608a58a10f039c8d8961ca08b039caeb50258a0e58aa80fd6a506b63b1c0dc81b30229407631886732732192a807d5a317e90f5e37d86f907ad402e6e8906f08fa419a49cc01f0066023c49c84688eab1c443aa928111894006318864c9fbb0d9452d4f8b9f161afc3608ada9f7b1afc5e94fb9b0420b2a7c5caef0d862e8a535d28d14d53bde77b903c9eef1b04c2b4a198e061c1450c4a7986ce0d8c53c4f4d876e43b239dc75b0e752eb62da8bac9e971c0caef4f47a5be49dc1ad4f459a4227fa78ecb1d06ce2ae25dfcbbf0abe2ea277dc56f07d6105c2274eefaa1a291a76ecbed2746301a760ca8f06ce2bc2759c3df17f13aae4d58a469d2b1d2c3a49199088610f42534e79830e0df2737c74b075a0722735cd071ea205ac764437d86fa0d6a732c9e10d8228ea724c555085e156a71cc3cf0aad38262f386249c0f1c6c47f86a09baf49b418f4d2f9cf2431c6974db78db6317a356d0870d5a400268cce7d02ea34d2689c62d0c4a17a4bc24d03a9220a0474a4cbf8e36440486d4cb9aa3e05c40b58e089907442470c8942989b3134c1b4c4f9a6a0a0c7f64c45ab36320c01a4c1f9cde61347324be38a4e1d343344bc584f6330a5bbd74b19152dce12380170d412dc67cd8fd90502343a5b5cc8b0652336a5b3c5011db92d96640835e96b33f240b78ea296a709ac3e24b4d9ece34bc0b58eee966f47449e383b496672ccca4a8cbf05063e2a599cfb91bae3dda593c05b1bfd1da659382830ed12c9e71c81671d55186e30d91fc964b0aec1af42a79ede366c1538faa96471d7c1be93ce8d5b1ab484a4b1f8062007c0a54af386420bcc02d8c8095bb04bc8124ad581a6038c1124acfad4a24e2565c2b52db12b2601d80390019084607a8210952b130c3134a8ba3b2317a538cc93063d298e36494fc94bb0c7418f805921bd293e20f871b0aae0c7418f850930b529361428fbc944b197c18e4a238246583a505c5c50afe5b9427e89350e2e5a3421290da941315cc68949f997ba16bc54949f7a2462cda4f8c8d3284927a62d985ad0b762a524f3d1511a2527164e285bb0b5a293a4e2ca4b0b5e2b724e0c5af0b5a29fa415d3132c820ef425b882a93772d941ef8b72932327e42b2856316e525d695d85b70b622ef24aec08d01124bba4a8c871107a1924378851a85234e8ca79812f052124c60468089059d22b63198cd3253252c23fac6a51d811ed62de96a725b6178c0c995ed0c4e498c2a9478d8b7e258235ecd3d08a5133e3db89510069100699e895c87cf03e403c439785320dbe1af97cb1a810c4e73590c504cf094c19041a38dde1a0a0bdc4ff27e251e2050c17b0142068c4f885630aca2cf45a6929b0b8a310c7ee8b3312c20f645ac95ef16a5068e0508a430142)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9c5824723ad4a2bcc591855d17fa44848fc802109de139c1b58723132e07c440f4bfd8aba5a940138721128a0c7419082790d562c9c6618453240e4874277881e964f460402680d31902194a591c0270e42327c3558b232a822ff41904b238b92087c4cb8b2706d64ac402580210eea423c0e4983b0ba60d5c5914c9f804e1c844a2832104f21aac5fec5731f45137616d84dc95f72a5c1b38afa9777009c5704b27932e4ac46614af3ad4a2bcc24182ac95e32bc4a138bba890715cc5cd91f909de139c2f4876f09052bc64389369295619441268af095e7009c1908b1f1d392a56c2c8f772c2d281e0af8d2493ef4cc44f8d4310bce1752137c26f05d51f8e07987e2930f2a5431649058d9e4aaa459c9711c111fde2bc93308f9b49041e18b9a8c534eacb078e4d0c511c8e10f85c9283118a6ada83428a6318a4298862c8df710dc21d86228a731b1c168447786ce2b7a128c1f101d108be7c78fbf04fe4012013c0272516033c990926700be1a0c23b843b086e44844d58027019e499c945805f08ee1a0ca32933f087610fc363822f0b864b1c9e4422f819e4c84013928b00be1a0c1ec8477267e0fdc9b3812f24ce10ec21b91210e121c94450883d0d121bbc21f86db045e1094363829f0c8a3a345cf851d201e3e9484490811a621fdc01e8251078212e43e6840c88ef009c0678477014109be726826f12b511de18e928b00be1a2493386a50d0620bc7af86ee883b0dac19890ac819f009c363928b019e483434194650cd61bf437c8321083a5df429c8477135615747a38c1b06de0a5c32982351c91194e1ad936506fa0dac1e191c5297111de01386c7019e4834a3286830642107429c977d1e8e19ac37c86fd08ed14e6963837705a24b041ad44779c92174c11a93390ee9107601380cf0d0618f4363863905d61c8433586f90dfa519475384770a721c843b09129083a16464c3835a8a73009c06784770e424a2c34183211d4e1be437e8f03257e014c0518905024234cc65984c70992156a23bc721004e033c341863d241a3a9c363863905d619aca3286f90dfa11dc29c89aa88ef009c0679465238e229c44088a1110e20f43dd87090e42483434186391c3618f41908ea7025e1b1c33582eb0df218bc37e85910ec24df42e885810ca605fc640859300a6302c16782e925860a341ab834b029a1bec28e872308ee1b3c51f8df3172e22cc55944778d621ad46f9847724911c8e95587b314622804aba89cc8df7582483c96608ca710741ad4591804e033ca3286830c7218f436382eb0cd61be437e85398a7210761b58333083a52e229cc35b06962824ada441d8ba63922067c0270d8e0f640678933267e51941ff83f707da0c84097814b19020494090835b26ca386c1b5839b06ee0b4498281c301aa119c20e855d238e52e485585391142174c807883d0c4a16942af93b117f9033e1ec8027064204bc02d831d25f224cc0a58c81019e04841ad836b07ee14e631c8e1b083a1574a5c85d321d1107639488a1107a147480790aa819f016c6409653164d009e01396a500be033c33386a50839120e40f8996883b009c99096a500be033c33386690d6e1d243a686c509060c848e388a1113e221c853841d0ac628fc9da8a4289070ab4b5284831cf214e42e9877506d6265c90e881f02262e6a29cd1f908825542241c3210e424d6439488a1113e20f444390a7083a120c2db8519979e4ed45e644838e3e2b7220ec2ad201e43c485585d306d60d6c0d986290882189a067c02709060ab4b52805f064204f435286ef019e15cc28c40cf819e09cc843841c89070f6401396a500be0c8409e812f063a4c8424193b70aba146441782ad0dde091c14d8539238e22842c8913913ed164641e85910a3514e62ae96a5201e43c485585d306d60d6c0c381b326f514660138321027a5a9497c8e790dde0ab42e4875f043e448499884ef09ce0a6c62e448387b2009c190813d025e0c74b52805f090620bc39488a1107a1bbc123829b0a7214642c8c4f3284514e601382ad0b921ca444f90a72d4a017c1909321201e1c243a990a90ba60dac1ad818703660f0c31486250e9210ec3324483804e5a9402f93b707b20c8409793210e124be439188a1107a0ab47fc85d32f26120c28e851909e64f5c4fb4483a01e43c202fc63b0c7a3aba013c02700be18e429c96cf128a59dc9c5405f8a72009cbbe8721064236fc57992cd05e63204029805f09061b142c844838e4228244ec89c306ce1bea02fc3210a72009c18e8dbf15e60bcc640804d105e5df41878cc30e424b3402986531666110424186c500bd120e394889f214e228444384830df520be72696ec8df7386cb4193e68ca71adcb4185918b8208b49344539804e0c840a481412d4a27c2241cad3276a295a013c32127be25147a38af3259a0bcc6408053004e1b149db8dfb0b82129c220842b2959009e18e92f927be25143908af3187a0c841798c81140e09e43848053009a4b340c98f472d06386c9f390531986120c3298c1b19d6174c2c8956921e21d3c1bb83ab06b233e414e8d49004e158c755402799862ccc21790572de235a401391131d8a3dca241c31d27be4be45798321128a0bcc6408a072d06386c9f3812f163e4b348298c3d04f20134334874d0a0a1bec37f98012d064f9c8e3889f0fda) (ReplayFast.packedGroup 6 0x9c39081a909ae0cbc19096a5063a5df41d4839b23820d6c1ac82b92f4e0a643a78c8f246a45142908d4101ca3664229844b0d0e1aaa26bc14f013e06a4190831d07b6471c45088712efa009c39084fd264615bc35584d728420f6429386bd12f1135e60e8ab51486080c2b2932f1ecd06a6bbe814f06420c741ed91c7113e429c450888703520ea41cd835b06b20a3415c874f0ba2164c11a84d689f7106c26944d7804e3c041ee93b52c823c8429e41a9829e5df41ed83210a220a5cbd3828d14f63d1cb5280271e02471c44f90a71142221c43889ab07ba5084a5893b52c824c4c36686d30a7a5e3c20f871b03521bf42ad85d31f7652e46a0933883531b3420f869b08aa471c4508887202204bc3dd88710e42160428284fb1e42174c2f585ed088e52e40748cd106d603ac910835b1cce135c23c817f03aa06a229ecc19201e0c045e644fb9f4646fc35543dd983a2f3c1808bf487b7053c1ee830b0ebe009cbbe831d06420e9c1cd8f47238234dc1ad835907b6048c15c97a718364c446a0823523fe471c45088711e0215cc68990e90aa65e3c21590931f0e2daca3881772a5228f226bcab530362a4a1eec75f029e0c8426b85c50af20f7226bc14f0642144418e977d09f61d3426b451185924b041af44d7ad4a1d7c14b87b50ae6135c313933103ee0ed227dc3212d4a0c7416582d1052e014c64085730ca50f8609e8320813f5df404f80271e02471c44f90a71142221c61293b52646308a04fc09f029e0f8401391c7114220f4190806f025e218476e43e1804e0c847808f47155e471c44f90a71142221c61293b507c2305451d8c23222207ee38d841f0a0a489a04fc75f029e1c840fd85c5013e15e419083dd9a7a0f6e1908149063a5a948808033072e0a6446b839b059107ee1ed924107b901be0fd806f26950f6e0138aaf07b60f8226bcd3b26c90f863848bed180e565451d43db8ebe1ed21b4c0271e010bee94091ce829f5df40a7932306d2053c1f082fb07b6471c45082fb055a29ec5138a9287b71c2412691c7114221c470e8aeb07be25d41ed87090d8242fc378972487b71c842b1876a85f75a9457a872115ee471c4548869114220f438482fb15be16c427d8adf0b6227543908af707b6292a1f0c02717da053c1b496a5238e228441e802710c2324427d91c7114220f4454886909ae009c4308c9106423d1c097851709e60f845dc8a0d1502451c38d841f244d0f8664886c307c24f9a26bc02710c232445828aef09ae13ee19088f70e362b7226bc02713b6294c1edc321228e04d47a385d30a2e13cc7da4369804e0da41dfc5c523390da61ed83bf06d2135c0138c0489af471c45083db1526289c2dd8ba886d30f6c1df96a507ba471c45088711c3a0f7c3848bbb049a42fc37896a5064204bc26b8f5b0a2215cc1908f47063a2c9c1b4949089af20f451395f50a2d0efe5dd96a5004e0efc1ee904919924f9a1dfc14f2d4a2eec1df83dd8ae6008489091f906d6130c27789971cf2207a1dfc709004e332419093e71e8e04bc1b390210e4e158c1df8a7c87b72eec1ed8af507ba2b9a23dc41f0ae646ca1eed1c711420f7c2db934312a10f6e0138b12877f15cc4da414f877e053c01391c7114221c499083db15c211ec26b83dd1c39135e190812f1e8e0c7499091c711521eb426b8b0714aa27742b291110406174c0be95490ade154c039842506d22d3226bd42707bb0f64aa443dba642471c45088710e12009c2d385bf07ba2b841ed9543144e09345518a99217e175c3788cc687b70f6c5838a5513ba4f4c57e43dba38e227c85388a1110e509c9da89df07b62b0452493d3157d0f6e8e388a910d2227c85388a7110209ac8f8853d0daa1b5c03483bb16122bfc495856507b65caa23dcae12cb64f9c58983e186ce2aba1eed1c70e12009c2d385cd0b7e2b849f3904d20422bec2b285d72222331c55586f10dea13ec48643db99524dc4c16840c877f053c2e2802723390da61d3943f2f4e2cca0a7d1c7114221c439180270e42053c430936f0f11053e3848723238e228443883bf029e2fccaa18af4829f053c0cb91c711420e240138321025e2b8457883e107ba371c8e388a1242220f428b8b3b0de213e485f824d0496247c48e876306d10efe0138bed004e1c8c6488709029e471c450883d064204bc28b86f5025e009c61191c7113e1fb4450883d16aa09ac196836b26963b720a7d1c71142009c3908a7b128a0c8413c812f2fda053c4e18861144e2bda0a7ca7b238e22a443488a7110222844388027077e11ec7c58b3b15e23b04318964d2a86589c2ff951b13ae2af456d8921049e092c101969f07b6181c3d986d709ae053a23dca7b238e22a4434889f0fda229c44088a1107a009c28b92110a3a1bc437a847b217e093456f951b13aa2aec4798ae288f729ec0138a9515b21b049ee86472a362b8c1358d910406519ca808606877f0efc5f08f8b151a412496843bf94f6471c450883d0a2e147437886f5077e11ec59d904d20423944486d1c7115221a42ff889f0fda229c44088a10e022b0cc0e8911121a2994b4f826b0dae19dc196840d0ea220949a297cd22252b0e8e3889f0fda229c4408a5311e62b0a23dd1c7115221a444f87ed114e220454a847b15022f0c5988bb911e709acb4f88f3222111ee361847b14a6)) (q (ReplayFast.packedGroup 6 0xecc94d83b303f614448e388a110e252c43848cd300920f64124888726361b2431986b9107a11bc2948321077e42d4097836f151226ac14686b126261b441de801517ba287c9e98be6802b145c9d184f91312116412580148a530ecc0fd85110e12334c1ec91c7114221c4a5882490d9220f45498321077e42d40978a9d2c1a2a9a288c1fb07662ad492f929b0a510efeb5286c90a220efa294c5290e12182c3578bdb27a62872357d7091819182e5ff8be52b2a28c2294d6a50d92170489485112bf63cfc1fc930b06d60e7ca5c831f0ba65f440a54511ad4a138c275876f30823bf21dfd5fb1e7d07ee8e388a110e21c0c322967d0a2214a430594b104921abcb5291c7114e220445083bf158a2c2c4359163162e0c847a389e10e0e44440fd8b008d5f471c45088710c1652c412485292d4a1444322967d0e061abc2d7886b0e0f471c45388810e122b144f0959522c60c848298b170ddb050499546af876613a43848cd307b2471c4508871296209244538881158a2c048b18b17064215cc2828cbf1635191e40892508c172c64294c70915d6471c45086452cfa14441b38e270e0660741d9852925362f92294c511238e228451385af0c8a59f41b38e2707662fd42948c0c8a23296461b8ab48a07140c2d485af154d140e60085b515390efe58585b514b10666b0691cd03324dc21d9c26504920ecc3a196270c8a140c12c8253077e1c2485f862f0c6625946228bca8767191413282490766182c28882fa8c171914780451987b24002281c645077e0ecc13282490c8a2b84288850305f5144613282492afa3a1a23bc47714fd0efe0508265077e096412982490d7e589c38494f90c5e18ccb528c4518550efe13283b304921afc38491c729f2228431988711d0e19449f383d907be146c64185bf2a910ece0508265077e094c12c83b32d4a3d321d9c3b304ca09247808709217e1bc43198ba71506144450843bf877e0ecc82b826504922b8470d82fa8a07099412487090a0642fc1b3863315c90ece05083b30e1a1afc13282492c4e53e4392862f0c662284438865107b20f7c28c82fb0c16310c12c825317e225dc622460b9c3244244a195470a3745dc54845199dda551c5d943b384ca09241d9825304b21afc38491c729f222843198871128219447a683df16790ece3658c1b19050da69cd952110dd09960138265178e0cbe19783690766009c132809f01421464190941527ce0d94b528aad238e4cac450889f2e0a2aaa28ccbaf0e4e596a1d9c265004e33241b4809f01421c7c1978321128a04bc58f93e7238e0ecc1b288a1115221848be8aa1151a272441e87ad10d22b74a4e81790dfa190c2e9814d23910ece13280271992027c05093e706ca2a344e4939314122a5a1b4c32f04ca009c3a186b70e821aec5708aad238e0c8445088ab147204bc3dd880f04020ecc97a81b0865f099404f8027129e3a141b484fd01422e4435d91c727ce228444f8d17110e429ca0a832f276a239c5c74369813e009c1328e8516ea1c24050871f24ea1ca44508321107a27f44a2812f163e4e8c28b8add16fa13cc321841f141245f45c393450f66174c357426584ca0da404f8b6d06ca2a12132c3690f9a0c84097831d0e86027c28c836504ca13f4a0a81492d4a239c417856f0a36182c32383d91085191e2b7871f0c8d182e11392ab154a273455891c70aca589c4548f330f5a0a040be451ba84a5a940a48f4d0e4e09141b7426586d214641b28321025e027c132851b20f109965488265139914663e6871f063a0c8404f85190c1613f42b794152d4a4cac41786ed10860f64323d3870b2247b432346ed825e29d49558a01171644442b28fa30ba61ecc0a68e488c1714641b4809f13221ca4450921120f114663e6871f06d20c843a1809f0a3213f4a0a814918860f64a13870710862e5228cc7cd064204bc04f8a0906de0a3428c851b16c2214c8e3451b87be06a43768cd28a332de453a860b140110666219299284910061ef851a86d310641908149282a5a941b487cd0802471c9f387b50a321c7447f88e719820e5c5b34519913e429c45088870a311ed68e3889f214e228444388710e121ed438e88ff19822ecc57589c48f6b1ed457293b515c51ed6bfc95431795140e3848a8315d6292a20cc3691c364f9a200c82d0f9a1afc47987b5080227a438491c709fe22844438e870832334c0a0814908ea239cb09850291e71f3441687b50e4e3a0a416ce1b0f691fb62dd82fa8f9b027c05047b58d7e4f9a3b5c6bf177d1d8e4f48f348e4f15b44f3417b8b7e05ea391c64124491b4e2d489c08d7b096c933450184b64832070c50101c11a2e41688c08ca716ac66f464789fa349a2ffc75f1a8517461b28c268b631a947974593819a37da29ec0d519b11486b528c568a2316e462d44d783ba572a20cc5bf0d150f6e07e90d687af0e24690415b811a056a1d4c5d32cc906a62db8d4a829f0c8418e83590736144204fc09f029e06a2010d2410ae62e6c01091f909ce0dac2f48c68829f4c840138f01238e227c85388a1110e21c4bbe814f063a5a9419087fd027a0ea41ed828d2f4e0a6401a83dd26265904a1093b508aa1b341ec853d11ee10641eb86a087b70c8418e835906be0e6c82343a99cf25a942e4875f0ae61f3499a837b132d06a604f83db029e) (q (ReplayFast.packedGroup 6 0x535a532d06502e6396a44cc131234e36e4809901902e6392c8c0810d202e540c80a8433203504c622381312476406a098c4471f36110c223906f0862111c21e87f70886129c8d380fd03f2419c835901b1ba2402c02483bb238202047318cb9033e535c19b8f230f023f640988d668f5b1d2444c4767866e3672253cadd15c65e942538af1088e406a253c7f70e7a2b8c18d8355230204340fc8add076a1d248d382d10e961d9c21e84470862129c04f8b1d14ca5e9c5758ae504fe364a3b3c7f70e7a2b8c18d83550f5a4c840fc8add076a469c3a482d12f4a1d7c3b38d5f04fe0aa457b92e31fad1eb60fc87f70e7a0d5456e83b50e92469c571831b05a25e943af8aef0ece357c57882a90f5a00540678a5304062c12578d01902da3ad2577c7f715c607e439e835515ba0ed43a491a706360b443af84471d2a09943d6901b1ba22bae1548f9a95cb3dc46ce82a91f6529967c18dab14c92b8e571844703f22b7c65c4ae3954e2b7e96f835a95bb4704551d23b06411fde56e91a7207a05cc0b68e571d7a223c08687f7154610fc82047f78866410239ed1a70fee2b7c086873c95bf1fdc870804d1cae05cc56e903c8e7b2b7439e8433087e2a8e81e8dc1207640d4a8190368e7b1cf438c8aa295bb111c8204ad99fae05cc7194ac3a0e22a8c0b683371da528067ec8f9b04fe406a3fbc577069e1fda4facf971f2a364c7c995031f311fde3fb872d15451fde3fb91a713ea01345618a0123025e9439b843315752b0e3988aa29577155c2a9850521fd27d60fc8aa725be07123fbd1a703f227d43ad8abb009e43842bf86d9019a034c068810d0fee18948a0831b154e058c38b938f0a964e7c673829f123e05cc7714ac1aa0241a255dc9f50aea27d4b7289f503f21d6c222862d0b8a1cb42198abb154e0134a568dfe957707e43ad84450c5a1714a8e832095633e640b98e2c93eb07e44fa8aa094cb3e5c7be8f951b263e4c7c195008ecf29947cc40af902e419483480af07761d9a556d07102e6398a1ebd7ab07ae080c5c44aa7954e05940b68e60954f37f40b98ed0954741c40bb817302da343c73197a51da52a8690c820320be2e3254ac749061e47cc34b82ce951b1a8cbf34a89960a08145684a83ad4a239a540d15f06b50e465db8bc1239a2eaa1c5ca8107220e2c7ab4a819e820e3480d447f8ae647e2159c7030d8621c43f2886b1c3a11fc1594a7f883e1c6c86d4a7d8aba26ac347c5e30b7a1a3a53dc5450a9a43ca53ac5490a8643ca4cdca4b1336543a163d7db058e1842532c16d02e605dc74c8e2d2f4a32da52dc7170e792956984902507dd292e25584711175127e0868101093d12e63cf881b097260f4a704a49807e01e4c0380f51e6128c624b8bd493a7281c51889d2947b513ca2695930dc528e6702984f14724e840b98c709473613caf38c5494630c0c4f04a2795ea0c0c5bd4a1193d60dc44fd4a0d82665aaa503c303140528062e4913c9327328c4c949e99d422cca4f3cf9b20360a146874499893218b24f1c5bd22a2189469d96aa93bf039c90a49dd9f0231840ba816918f924360e6890d03952756b3c80e323b52736c1b8d2f02d205d464549c5af4e550416449c38eb642da4e0c35905da3b6a4dac711189526ce7128ca702ce3a2a39dc7190e752626031806919fd25de3a580c303960794bce4975914a00924b2cfc309723f2a4a7c08f011a54b44d9491d863e016412b891d0ee1250648e89248e7318e438e8739063a1d24a8888dd298d1ce63518738880f0c0c58943b7880e0edc9f2472385321c8a49fc4c90bdd06760ce8eff033a35dc70a493b8bf60b42495ce4d2bc20d6248fce5f1cb60034a808e5c923b1bf431d89118e3e281c01a487982be21e48bd8276880f1b1c31e82550cd10ede37e8407076d23ce4799370921b0794b3c48f3a2564e8a43cc71f2e411fde2e287f690c3476436d8e7a90a718dc9304843a28e2ae2416d8051275200636d91d920651f86a11954f0a8e112a3e6c3790c5318a438e8c9a8af71c643e6875b0af51f3699e80db01ae1c642b8914f0bde1cf43a595bf084a5a323dac71f2c3d1ecea1e846a8f5b2c344f1820314b505162e681451aea5f3a3b6c14507fa5f3a3b5c8790801082e38185b704151d8e8ec8def20060a9481947279c163ee2369c9e90da51c3620f8e068da71d8c3698bac8e0f602c05746d18a12575234cc08d01120b321fcc62b0d3102a605483f91e05182e38f831d04a60c7c58f8a5d0fc245541a4452986f20d121eec76d10010eae01080a0814f173c0539586804300542948021002a25cc1d5809f0492182c3b58709217e18cc1ee460b8756027c1248729114221c4a5883dc8a530eac00a8645180a1c3211cc2390d210eae00a872724be182c10a983307560eb46eb8f492826094c12c923d011a5e9c756803107d21e5494f84e308c21c1c29494d28c17497c05585cf0712065c9d381c9027a050c04592df0c164bdc01983e9082e1e5494f84eb294a43842a985290da11c9e00a8fad0e1b0ab400a47078bde440c2a946d19ea2341c7358ec91b92074c49f46afa5be1552356c6ad2d863072305c6c90b9e4b1c18d8f488a5310ec22094a28a2311c43594459a3da542c0e343b38d823d2a00ac01501410dbe6d2866f1bb5092e835866f1fb107ee22a9628802b) (ReplayFast.packedGroup 6 0x12da193c081041a3f1c7e584af01d6035406980cd064e3cb4084924519963ec4031854f1f8a0f34488918b03c63c244788fbe96cf10947e648f1999600e47d8820d1f8e03ac066948b196a2d9ca1587790f0623c404c4b67824e4b7c38f853f0a8e3f2448c8b3b82ea38c2488c20d1f8e03ac41884d9291623c623e84251f81153e665803900c63ec4040820d1f8e12bc07584730fc6136415288311f56462c0f18f0906ae3efa193cfcb03ae02041068fc7095e03ac19384b7904e5c64418858109b211bc23984b6864f07e410680cd00c6332c08584330862109c03d8fc90c4a23c40b9907b064e105c2a785471c6243cc48897a4966338c4593cb611f8912de2ac8fc4880b1d447df420d81d6041c0868d9b199600e425b820d00f10d8606a80d306c108362028fcf02223cb410681d703aa3f2cbea8fbe890b152c7e1420d8efa1f243bc87830eee1ebc25b810d1996044479681071b36044c7d880eb090a38c40cf820d23f60e3c7d58fbf06ae49ac7844485890a1de43c18777103612dc2028fcf021a332c0838d9b0072044479681131f6203ac0688b3b16623f0c5a6846f1d8610dc7e0976b1f962d8404a9253164d2d860cb819b1e12048ca774b4da05e532414f82a5164a3dba598c10d02262cc259dc10d02263f149158fc3166310aca69448588521212594c3571e112c9e8fd8f6f053e2c969698faa890b3f0c3bb879f096e10147e78485096625947e2860d0a763a8c9788b1ba94a3c22242c7771036103494b976507723f047e284852dc112de0868ccb02223cb40898fb102ee3f24220948a880b043466581071b3600e408880eb096e3f2458d8fcb080a01e4591c53b1f5d10165918fc309762c6c7e581131f620b6c0868ccb00c6041c6cd808102223cb40758777080a209c0e88f08964712dc7e48b1b0a6e3f2a58dc4b71f922c6c0898fb10d9a04346658063020e366c0888f2d097a075ca22918f0ef62996665942b1f5e14fc5328fc2896f044c7d882db021a332c03181071b3600e404081111e5a03ac8ca8777096e3f2c25e81d7104d12de0758113021a041c6cd81111e5a332c01c9195196a1de43c18fb101a61014784819b23f602547d5829f263910163bc87830eee2c6c7e081131f620b6c0868ccb00c6041c6cd80390102044479680eb080a46d44138fbf03a63a8c04c84791f8a5d840cb91fb096d026604c82a5096f0d5c7d5440581a2034c06684bb096e3f0c7e2943b0b32101487f4b1b82263ec416d810d1996018c0838d9b007202040888f2d01d610847e184bb086a3f248ca8777104e075c0e881d31f963c247518cb5024e0334959871f14f62372586cf2d19963ebc0b8916d1c612c1e418945695f70a7c156418ba43e3c1c0c685a7225e3c1c6e38afb0156062c4d2821b03960854583858b01ce0c2492d9413052a2c2623080de8b170a842c58240960f169c9c8499d86a649ea0c5cf0703162bec4ce8be900de2e7a4cec18b15f61b244ce8f06960b24b459480348317062c57dc2ad1e0d062e90f85a71e0e371c89785210156062c38c8f8d069e094c46e92f708c24a7a067c3ef019d02b61f7846101592bde1a7937e95e7317cbcb8cc295432a84a4f43d787ae3d121f8c3f1011e0fdc94f43f18d8e096c9b3868904da017c334814307e20a6401a4af1840a0d9440787c107324bd4ad643e183125a1459283e08eaf0a6427240a78d921d5c053879495df1d5c12049f5840627d2575c71f27560de41a68e4d06892b962a885530a12498a571cfe3204e0a0c6944ad98b325e1a561c3bd08f23544b96809695831bf40964ab1840616d43034aad810a4a92553c8d33051299694b8413209619bc7e0462986f20d343144941a9be43ac87f46b5851a1ad2243c5c925b6178c24386228e730c7412b825f0e722502196c711065a4d4489949f58ac223ca48fc39528ea347a44cc34f27e51fde12d802686d31b3c35c83688fd74ca49504407880e2e4a3b3c30316011cf6bdf90cd0c45129e1f786648677097412a803484632b2403c40afacee058a021c08505c2399a01bc8990fee129c01b8043015e111c5538ab1066e09fc56c40af894e013c87080cd015e1bf4492823d06b102be8d38899088a013c87084a70fee010c2238aa706760334057823114ca10cc0af86ff27aa195c677829f123e05cc5608dce8087226422282310fee469c223843300860c6c4fa4043806e09fc44c8433088e11141188037094e1fdc39e91a7155a1d9c3f58ac308fa010a561cfd520da0cdc0b68ece8fd741947e8816d066e3b2a021c04329921e2c3f58839235e41923b3c7671abd2ab67e99069066e05b476647eb8f0a205c8c783bb0fd60f94336927c913308c401b87f7234e419c6e88aad230204348378ae315863e6c44c82a9086254048354ae38fee0c6c556c23120ce469c6e88081006e129c3fb81f9155a32e47318443066e067c8378fd9251e019c16b878100fa14ec8394231887a10fc5568231087e10f401b87f71f3609fc44c4ac384fe3e6a44ccac31fb108c618d87f682630484028d1e7123100de01b8051087e4384085901a806f04c444c91c1021648ec8708037015e111455640afa0da05cc72f403794ca1fdc2538aa7066e2b64558823100ce00dc8d38aad086602bc0068e5d2a063982057c1731b9e020423e80af0f0a)))) (q (q (ReplayFast.packedGroup 6 0x35403e80d303c63cb43388fb10202332c04c902e85530cfc06680d500fa034c0f18f2d0ce23ec40808ccb08e240bc14f82a9054a3dbc7d5805d2a2e197ca4545db89563f12238c0cd01aa01f406981e31e5a19c40808ccb018a3f245ac81751c6204842a6854523ce103e48c8cb4867f01f41068fc708de11cc23e8fc52f263f020f1c101199600e40628fc900fa08347e385fd232a05dc3bc877d0efe1e0c3e4883925fa3c240f18fc1067e11bc2398470867f08347e380eb01a2535c04b84d91c6212ac59341e38202332c0628fc9007246543bf88390ef21e0c1068fc70bfa01f4068847d251e292ca6b8b3082532d847184101818a3f2403e820d1f8e03ac06881010212366c79685fd03c63f0423e8129032e067c0cd8e311e122d846a08fc50b0212ac323950e825304046cd820d1f8e078c7e0847d02523f0c0628fc902123cb42fe807d01d64a3c3c3878b0f9220e426c80c7251205b42a58ea283c704a42138fc2825304046cd80c51f9201f41068fc702523f040f1846f08e65e4c7e241e3841a3f1c25681091e5a03147e4807d235e20d4419918f10521e0c0f180090819078e0808d9b02123cb4a6b8e3101d6034404b840f032e066c2c08d411e1104a60848f2d0202366c1068fc708fa62648d740c5818a111c7e640c582523f0c03e80d501a6033466585db1e5a19c47d881e3291603141068fc701d6626479541e3819a035403e80d302523f0c19f85db1e5a19c47d88ccb1b3608340f18fc68bb7332c10683db1f8d153e7848471af823f12207c0eb01a2535c04b945316610f9621d94d287b714ec1e6cec51d450cfe03e81290202040c59182ff064f3f0421d8fcc85ff04046658fc301d600fc03c8777041a3f1c40d9768825314dc03ec20d1f8e3f2c03e85f90bea3cb47e48109021e332c7d881291f8610bca45412981a2034c06a820d1f8e3f2c2fc8f2d0bf6366c0848ccb021e3ec42fa8fc90252078e23e8fc10876522a094c0d101a603541068fc70bf23cb42fd8d9b010204246658063021e3ec4094829f05520a947b78fab25a63f3c2ed91b68253034406980d5041a3f1c2fc8f2d0bf6366c0848ccb021e3ec42fa8fc911261e148c7948b2ed2031621d8fc081330a7c15482a51ede4c747d5407d841a3f1c7e580c51f8604a46cd807d1e5a04240878ccb1f6200e404c8fc50a9e0bfc3f140998212332c0878fb1013208347e384af01d6078c26c8833196a1e0c449829f054a2c920f1c20d1f8e0354237847d10b101f60408069041a3f1c25780eb01aa078c03e883109b211bc239847d10b23f120f1c099041a3f1c25781e31996042c7d882d905aa3efc7d58327106a20cc8c78783067e5d947e2433f841a3f1c07580d3067e53247b7931d053e0d5c5ba809a867f11bc23e96e1078e3f02193c20d1f8e03ac06a84d908de11cc7e686811f89078e0eb820d1f8e12bc07580d503c620d442d84d908de11cc23e8fc51f824a9ca2441e3807201cc0fc820d1f8e0344066918f0ef650ac8ca8faf02e22c347e48e3102421c7c29a90070772246418e40999f9e02647d8810b021e3cb4034820d1f8e078c45c88350dae463cc3441e3999600e479681d7010208347e384af01d601f48c98777231e3f348ca8fc90876299204cc08100d208347e384af01d6035406882fd05b60d041ed883310623cb43c1882703c6462c0848cb503c23efc7848ccb0a9e3a8c01c8fc5024e0264237847d02c63f0419f8f7921e62362094c0c51f8601a47e5820d1f8e04140818fb11e5a0c9c7e2808702523f3c16d83da82533f141e081031e5a04147d88101199601a41068fc71f961b3409483cd1f8104a601f8a4b08e220d44198129050a205c41482d507ca2614a2043cd9f8a040c79681d7020a3ec40808ccb041a3f1c2078fab05aa0f3445e440f80ae04140808cb50576545c32f94d2864f040c79681d7020a3ec4034820d1f8e12bc07580d5064e13641a0846f1f9a3f3c3408fab268e2ca48c7840e8d0350b4b7095330d0224e2594c0d507762166b508fc0881f08347e381051f620d047e781011996103c1e6c66d28990c9e0818f2d00d208347e384af106a20c48c783272a7601f2193c1051f620404665820d1f8e035416d8fcf064e119c1dc840f0cda351a193c1051f620b547d582db1f9e040442c40c59f960c9c5948fc5079a03146cd8101020a3ec416d82d51f9e3eacb70885981464b4c65a40c5818a1e143c5877b107212dc7d8810f02162e2a062cfcb064e2ca47e283cd019a0314665810b02123ec479682db05aa3f3c7d596e108de440ca6494d70b823dbc71897d1047a3a7a062cb291f8a21647d8810f018921661e682db1f9e5b8423782ff112503165948fc5018a08347e384af01d62dac3bb877f10b220e49d24b7583363c225b5cf2d007201cc5b54b29841a3f1c2578b75106a20cc3bd882916523ec4082810f0216366c5c5cf2d199600e45b5d42b232a2daa594c20d1f8e0b6416a8fbf1f562ca47e0842529162e1e2138cca9653543c2c18b2896eb08347e380eb09b211c4478cb671f810c9e7e583271b36040408281031f6212dc6658f2d041a3f1c07588f102ee2dae7d789118a7e3f22478c063106a20c43bd807d000601e225bc20d1f8e0d047e7836186c23f32193c20d1f8e3f2c25780eb01020c9c751806503c2) (q (ReplayFast.packedGroup 6 0x1402a822503ce3a8c0f28f09010607a47df81cf21fa089c56a84ad00d2005c66580f902ce38c469c8e7108de3ec48db82d91f9e464c371918f116d015603e8fc3095a01a400b802d1e5a00140cb81bd036a07047188f09023604c466580f902ce05d47518fc903ce05c411581dd041a3f041dd853b1f9601547df840d010620748c787b123261f740c182d31f9e160c2fd84cb1f8901560e0975f25ae0e942a0853529a632d402a865d092e4a120eec1dd0a763f2a106cccb01f20834baf92cb1f7e45e47d594d3196a197c89b420d80ae00141064171802e00b479681bd1c6204c466581751f920704002861f0e9e05c47e08057041b46b424d93af196905c600b802d1e5a06d478481bd1c6204c466581751f92183c7e5861f0be205c47e28583133505c60168f2d002e07043a78131199603e40de8e31036a3c2408d819700fa3f0c25680690922558c5188fab196a45e49548fbe8263469c00b407d802e469c00b802d1e5a01f4718915b037a34e4002813103ce463492f82248263005c0168f2d00fa38c40de8ccb16b210bca6991a31f2101f6665816702ea2444751401780fa3f040b882c319962d642118d9b005a3cb400b81e51e1207ac7e58fc3058605c4751820d1f8a01f47e08ccb16b2059c718852300b604740f48fbf0262035c08180e500ca03cc16f8197042a45e406e8faa85bf052c58f8125311d0b0e03e81ed1f810836239896a802f05c403e8fc1002e2d6466581ed887e3f320f1c47321b1005e03e8fc1026205c4751802d1e5a001421e8ccb02ce38c4954801702660d6a00bc02d1e5a01f47e0813109aa05c4751843d1996059c71892a90a46016c00b86190c1e4d242ff814b063a19841618ce6802f04c40168f2d075a05c4751800500fa3f0421e8ccb02ce38c49548fbf03be01946cd80f3044a065c0d993ad1e12047400b8fcb095e45e47d582b90559005e0798081000a14dc7e184ad22f23eac174801705423f3c7e282e723364f420b8c171026200b479692df06b6079c0b18029074241143004171805a3cb40b88130836f0f241e5942282e34aa484e413180fa3f046cd802d1e5a00144588ccb007204c40cb81711f922d640ba8e3124da078c0db94d283c758c41e28fc526023f0a0dbc02d1e5a04c4002807d1f8222c466581711f9205d471881b31e122d64936871f0242065c6cd803900c63ec404084251f864c047e281b709fa15142828a251f960c74c2481dd08de46dcb4a8fce836f023c2074171800a01f47e088b107c904c66cd800500fa3f044588ccb007200b47968fcd087610947e48b5902ea079c7188225044649b402d90df0be21d7c64b92a309fa1c7c45283f50e7a5df49428fc5053e1f8a094c9ab1ddd01f66cd802d1e5a04a403e813125525ac2098c02d1e5a040c665806308fa03cc04092a91f7e04c414f92d90f161e0c41c88bb0be227540b88791039e079c8f58b5905be540415a8fc3085e3e420b8c02d1e5a0eb414f92d90f023efc08182150fa205c416f82e705723f3c3a793ad0f9e132c0db8e311f963f1492a8f0882e33efc0798081104e077c0ed8ea31e12049c8d04131805a3cb495480050be501f60948ccb1b363ec409888170252332c7d88d9b0262522c8c7847d008a01f4046808f1f563f1415283bd2ed21f8c1f18fc30ac210bc7e4413188fa1e1441a88932992516414f82a51ede2c947e7407d9f62332c0168f2d231e522c65a81311c620164bb48fc302e249b438f807d0a8e14fc87983cf120505c62178b58826305d40b38fc91d465da429f8fc28253366c7e6844708663f24a818fc2820712c42578fcf0f9e3f2a016c005005a332c0818ea302ca46047184105800a4382081c02d199600147e684471f9205cc4478e30805b07e403981771f5e3f2429f807303f23ebc0819167020601cc0fc81771f922c8c4b28fcb03ae05c47188faf024203d40318b0d0e3e14d4aa7802d1b36022402988d301123f0c18e90f3226e4a1416088dd1f563ec47e09895268d00b6090954f0a6a1c7c7848fcb01ea07e401c819b020a0244784831d02865c3409481c9005a023c2e78fc51f9a2b0c32b84091f8104a6879891911ba0f547e08ac31f8904162b78a5c820701cc0fc81771f922c8c4b28fcb03ae05c47188faf024203d40318005011607b496f91a1020a366c0408103032e080cada83570b0232cc7d597190bc20b8442e8fcf106e49cc2658fc71f8a11cc26c4105811606e40aa8cb3286e34da081c53525be048401c871f01163f0c18e90f300b2347446e92851f820a7c45a9296820311f4b97928e818b04747514099833e04a203ec5370a962d6201ec53707b63f0a002c20d1f8e01f404c8d9b03c63f0400284b1095a12ac7e78fc31f8a150c2a4848f285d001604c8d9b018a3f240808ccb02063cb40bb820d1f8e17f4c2281e31f8202646cd81031e5a0404665807d041a3f1c066803b007a38c47b780051f9e0d847e18ec51d4615342a28130800b00140048003018a3f240808ccb0132366c0818f2d02ee08347e385fd020a3ec403e82db0682539c41a8ea3231e152c2068fc28553018c8da8b0683c703147e48101199602646cd81031e5a05dc1068fc70bfa04147d882ff14921dfc41c84b68133040466580c51f9201f41068fc705523f0404c8b592a06121204cc33f019a) (ReplayFast.packedGroup 6 0x241068fcb032a3f047e3800503da3f0c00081df03b23efc7848123036634ec11482352ad2160418e975f1f8a46b491084731b3507b60ca88f080033f1c00b800100261ddc0f683e7199507b68ee8009832a3f040f680088027206c3cf840d002646a2004cfc71e5a08347e581951f82016c01e8fc919960b0c00481fd1b35002607e8017000a0224b3d8d3708de123c7e280870956136441a88330ef620a48ca948100123dbc22d91a3057650247d8858705523efa161cccb1f8e3cb41068fcb032a3f0401e8fc9002e065c16c8d9b03723c240e89289058656bc75142d981fa005c01c942b0ef21df43c187c9012e4f4497e846f0a9d0b0e0cb8ccb041a3f2c01e8fc91f8e005c0dc8f0903a24a243e4854b27c23f0a106c1951f8200f47e48fc7000a0b9c0cb820d1d46223c66582d905863cb216cc005015e0834751812105ce00f47e48fc70bea174c0ca8fc100b6005c0d981bf24da079c784939111ea0c740db8d1d213a08ac51084092ebe160c2468fc48587005cbb187c927c20b0a106cfc7032a3f0416c820d19950b6601e814d0ba6065416c8fc085cf3f1c01e85d3032a3f0402d80af21be3a8c1068ccb05b3109c2a9420d802e0834161cb671f85083607c81e1000212e4a9c41fd815e005c6408b75138d065601e8fc91f8e005c00282d91f9617d425781fd1e5a0654751888f1996601c065877f032e20e416f88ba832b075c07e84af0bea005c10685e10b020654784811d25e2477c3d4819710720b7c26c4195802e048c16182df032a13640f78835237a3efc3d1837302b10b0e0cb81b90202366a106c0fd002e217442f88370f9613641618e4483fb00141068fc703fa3a8c00b92f105aa43e47e1877d300e332c2198fcc83fb00140f3888f03f90b6616c8f2d23ba001416c8f2d03d63f1c0fecccb03fa089216cc3d9007a001416c8ea3111e152c22542d985b20b860c18cca85b33f1c01e8fc90bfa03f400b98070efa1dfc3e488391c8a065c16f84e08587065c16f403d9f8e0014161803d03b90b5687d9768807b0b547e08f2d01fa005cc03877f10720b6416f803d1f9617e418642df800a11bc23e8d371b350b6600b82d51f82601c3be87c91e5a03f40cb92b91b3606e478481d1041e17e401e8fca85ab3cb407e8017087a108c6658fc305aa065c16c8ea30a763f2c0eb85f9041e1f249f042d988463f0c21e8ec519950b562118fc3087a332c02d8f2d015e052c09083cc85873f1c19382c323ba332a161c017000a601c3bb879f03fa08940f381e500aa3a8a0fec017032e06f40fe420d9e1206cc34941fda572366a0b8c5f727b6465209fd0df1d45046e00b93e11d8a43e479692f11a763c22057cfcd0ade3f240b88fc70a1e005c94d811b1f86083409f9201087e0fac66593e121f2212c2b385fd0bea3cb47e58d3903d606cc6cd8f09005a4bc47e28ea308d607f4057420d82e215bc7e6811b1f864a6c7e48fc70a1e005c0028d371b3608347e0843f19964f8442585670bfa17d47968fcb03d60892106d769008a11f4383411ba5363f1c2878017000a10cc2128ccb1f824e1c900803f300e156469b87791f8a259c40a811a83bb46046654183800a46020b8c17103063f147e083bd0a1e005caa481c31b36011423c83e31026206440d877f2eca50ac7e181c1885a332a0c1d29b02eb00140ba4171a53600140b88175897e13c20b8c43919964a6c00284211f86148c7e4850f1f8a05c47e584c309e105c61e080171aaa00b479681319a72366a08dc3bd07c501f60168cca80ab4bc4784402da45650aa00bc02d1e5a01f4665811b16b23f240ba8e3124da005c7e380050306139c0988055011632ca02ac1711f6200b4796807d1996046c5ac81e7002e3f1c0c184e7000a04c431a8fab05aa184c7e585f11f9205d4718926d00aa366c07680631e125a9c26b8fc52c6211920c1c02d1e5a01f4665811b16b23f240ba8e3124da42740168f2d00fa332c08d8fc902ea38c40028b5903ce08940d98f09037e065c115926d0e3e01546cd803901da005c7e3837f2ebe238c92c8fc521a23f2c6628ac31f82124c8878661063905c60168f2d255204c60168f2d00fa332c08d8b591f9205d4718812103ce468208dc01701ef3f1c05cc4411f9902ce8ee8f2c80ab00b47968055037a38c403e8ccb02ce3a8c0ba8fc9002e3f1c8d2853b1f96079c04480b301720e842028fce8167005c7e3802d1e5a01540de8e3100fa332c0ba8fc90882534a03ec0171f8e015e2228fcc80ab005c7e3802d1e5a00148d38ccb00aa089430e8fc902ea38c42748d3880ab469c6658063002e3f1c9f58fc1005a3cb40e781e503d607a40f38f091f963efc751808302ce38c49678d391f6211bc24580f705b23f141de84b50f1e354200bc01700aa469c665405580ae015400b802d1e5a001403e82250c32171c7e48d37167501f602b8055002e00b479681e903ce01f4751822702ce495c7388e3080af001402a802d1e5a046c03e8057044501f600b91a7005a3cb40f38ea3002e332c5ac81670c3e38c469c90b722b5015e08d85f100aa01f47e184ad002e00b47968005043204c466580f902e202ccb17846f00ae1364c4b8fc082e300140168f2d002e015408d821902621d7c24b94fd058a32d2098d2eb14c6466208dc017234e01f47e1802d1e5a))) (q (ReplayFast.packedGroup 6 0xc9c01c80010be2005c16f9807240a22ea01cc0010be2005c0cb80391b36014c0de81b91e5a3c240e880551f82018c7e380fd041e1f1c3bd9807020a332a031c0551f8200e46cd81bd1e5a06e478481d10002065c2f8801700c6332c01f80f52ea2083a031c42d00023f0c27480551f820eec03480391b3606f479681b91e1207440418053032e000400280b100c649e41608d230c223dbc7d58fcb009208ccbb5881d0eca223c06240638be2005c7d880fb041e1f1c8c7976b1f960b1c222907a80ab00e46cd81bd1e5a06e478481d1032e000402a842100c610e466540638be2005c07a820f0f8e1f243bd806329023dba031d213092a274415d82c71f623eac4b2945c80ab00e46cd81bd1e5a06e478481d1032e00042f880171f8e03f410787cb107201547e184ad09bd01565c380391b3606f479681b91e12074400085f1002e065c7e380fd041e1f2c41c87c70ef601cca408f6f007a0c5421294d2807b11bc24785db09b100e600081970be200f47e08055199600e479680631f8e03b400b942b05b21df47e587c911a1018e0318f0900723cb402a8ccb007a3f040008097086a3f2204bc08b01da065c2f88017000a50ac3bc877d0f061f24107976303aa3f2c7df84c3121e14547d591fb1f61018e01c809100021724ae8403980aa332c01c803d1f82065c000801703663c2404b8ea324da5a9c0318fc7036e046c237847308d63f12031c0ed00c617c400b8613219a3f2c7e2802d09ae160c7e182d311de13042ea4097823a076400b92871996005c3bb942a80ab02cc04b8fc7000200f47e08055000a065c2f88017084e3f0c25680af111e3a8a057c1d31c8a004c3e14097807a10e47e0405581e6014621c8fc6807b00f407680ef0166332a01ec197000217c401e8fc900aa3a8c028844308623f1c7e184ad020101460cb85f1002e332c95c8fc70c3a3cb40288e4480ab00f47e48001032e17c400b80050a763f2c4478ccb25723f1c30e8f2d03ae083c028c7c70ef650aa01ec197000a00f4751805500a20116784855d008a00042f8801702364ae43c9942b08de3f1c7e2877d097e1f2497e8f2d0c2649b438f8f792d4e15642a84055807a3a8c0cb800503663cb402a846f08fa11e47e38fc5111e332c0658fcb0b325c4202ac045002e001408d8051911e332a01ec0010aba242c0228197002e01444108787007a4a3c04b8fc31f8e11bc23c8fc50ab2160402a8f0903b2165202ac197287606cc7e58f2d01960702028c197000217c400b90f90f924bc47228f0903663cb201ec3bb008a17c400b97692ed6104420697651f8e3f2c33680c709763f143098fcf1e5a4b8414f92ad1f620a94a998faa8003005c0028001007a3f0402880af032e02e4237848b1b36011408d8ccb085a223c7e18ea300aa025c3c287810f4612e49788b1b1f9501560008017015e065c05c846f00a2122c6cd803d1f82011408d8ccb085a3f0c002888f1d4602ec07792971e5a20840d990f900a9046ea1580ed256902e6000817500a102be0288001000a02bc2458d36815f00140ee8d9b0002014425f803d1f82001405c842b1f860eec08d84f100b2092400b942b0ef21e0c076803d1f820114057818b186211bc817809727fa0a7c1b386450d82545c7d582a5050e1f5c3fc411b81da005c0028f6f09e211bc817824d27f902e66cd800100a212fc05c811b02463c2400d802f002e50ac3bc878301da00f47e080450002014425f800509e204c423784891f6240bc04b82a5053e066c7d582611e5a2b5459c413182463c2400b942b0ef21e0c076803d1f8201140008051097e0014278846f205e025c14f819b240e089479640b980e602bc05c411b9b36005ca1587790f0600147b784f108de40bca64829f054e3ec49038696817307b40a5405180a23f2405c800080a33f34002811b111e332c7e28001002e10ac7e180511f8a00042158fc3096600f47e080050236223c665803f00c6021c0448131032e06f40dc8f2d1e1203d48ca80cb03a21ddc7e58827098607d416980e88263014c05790df02373f1401e8fc10002005c0028ea30236110421584451f923f0c665803f026200b4bb28d9b1042209469b90f90efe11bc978919524423c24796858103ca055208dcea31f8a046c7e481bf009a07b602c8f908237000400b84430852332c7e1802d2eca366c41094d31f2243e408d91a2837f3a8c7e2803d1f82000400b81bf085a3f0cbb2881d10421e0c87c92f11e1207b40cb81b303723cb46cd804501de53520f6c017000210b47e19765104243e49788f09015e32020dfcea31f8a02bc00b8ccb026206543bb879f25e2320478441959996005ca1594d31f22468c6cd4131807a3f0401f8017032e1e4c6cd81bd03723cb478488452329046e0dc805480a300b46cd403d800210dc7e64001815e3f1c01e8fc9032a3f0402d820d1f9600042fe8f2d03d6014409090df24da06cc0df871f063a29ec8f388d921ee496a028cea31f8e00f47e480010bfa3cb41068fcb032a3f0400b81ed1f86014421f8ccb02364f842c090f925e23c242cc8fc5244200b4237813080a300f47e481ed1f8e00042fe93c11e59002626880e8800308347e581951f823f1c00b800900a23a8c00084ad09563f0c7e28425084e023c08194d280a3048493688f50e3e0c742a280508003) (q (ReplayFast.packedGroup 6 0xfb41f7402582ae1e9c0278045007a109c21e8097004a01448708355289a01f2028c04f084e10f404b80a118590096027803d084e10f433083fb07ee10e40ab87a7008a469c870923b247a01446168099075e00941b593110f1230643ba90590bf23d9a04ccc2d0e120c6c04c80b1038a4bcc09380b3a1fe154a058cab317e63024aca8a3e81331a3c53e945518322acc51f82031ecd014602790e1289a0354069923d234e00c4017815700e6119c70b825b053a014204bc029005e1a32028c3890492014418d80990e125d740318097201e0dbc2398725114e1f64058907f1cda157c2b18212816319bc1444099a3b2025ebae8063210a39f47738dee80fb016c00040639fce4244337907c80b75ddc831403d807a013c87080d3005e519414e8051ace20c7a01ec05b007a15cc2b7843102ae1e9c022804f21c2034c221855d247a00bc0ab825b06360a741ac8509025a05fc06980d50dbe062c8d3803106d65b1c0c4846d093e5a0c02896610e5242ac807806308ee41445da40639ad2307c69f81650342273a028cc2d23b2385c3ac88c310a20e4460f805108ae2a7c5ef8a2a80a329145fb8135156d00f62848029005e055c3d3804f008a0144216803d0e3e057c475834b0ba60c6c1b5923d022e52e4031403d807a016e090812726ce442201ec1570f4e00f4028842d247a045c022831b00b6018e8ec86db234e018c4308f691de2059452340639cfa3bd483b8f6d212237bc0e9819f1aa5016e2848555063604b40f885d3247a028491d805b0ebe538c1da405b8a125b1c999403d80a210b491e802f02ae1e9c02780450df219ec2a486633052189436d86c72bda0c6c02590e101a60a7401e91d91356015631286ac807b39f48458ef520ee425c7b68def212a05a40f085f70079014602790a2808b15dc38b804500a2006c284978102421bfc1908659215d014602296e50e2e15dc877874900a20154a568abb1162198a02ac57714b643bc3a4805100aa013c87080d1069e058a02ac66b0cca0ffc45880cd11a5014602285772dca1c5c877874900a2113c1ff83f708a2130c27880cd15761bbc469854521e61992028c0450aee113c1f690ef0e92296cadd85530cca0d3c81183ee808b37ac022841721de1d243ae87170aee5a948b5855521d214242534045808a097c87787490aee296c38b84170a860114a54866314ea152c3a596e50636014499997232d8e00d2028c0d703e22b0401a40458a86107c20d90ef0e961d2438b88c10eba5b9433580451bf6109c1ff805100aa43fc2f79305152a038c13b8cc280ab5e54640832080a3109487787490eba1524c1a805100aa1e8432c8a5480ab0144212853714b60c6c9908051084a43bc3ae98350a6e109c1e2840901be296c2a1854906366154705826d1b09014621290ef0eba60d43a587490a6e15242a1854b0842109c1e28403260607c4a529333160a43ccc2a8045081209046c240458c7a542201fc02723b1004e03c80130eed00f623c9294807300ec00bd195235649ba002c58108d9000618f8001007200f47e080051d46048400b8fc705be310ca8e8ccb00c64adc6cd4017808a3f0c2158fcc800b01147e18039002e00140918f09030600fc7e3842b108a065201fc183199600140918f09007a3f0400b8845300d001601f8f0900b60b84796803d1f8201547e48039000217c400b800500a21df43e492fd1b360224029967b1a6e052c0708a7080b700fc7848017000a4bc487c877d03ba00f47e080390002005c002980728563f1c6cd86212cf642dc69b403f807a015401c803f1a764e1c02b403f80b63f2c0f080551f9201147e1803d1f8200042f880171e5a18942168ccb007e01440b887770efa1e7c3e4815904220c941c480a080b700f402a80390002165c9ca80578296016418e4051807e4652022c001008a00f46214045807201446cd8053027e01540a68045000a00e40288d9b2cf61b24205803d1f82000400b85530bc617a40aa86111e120b547e34051808a000402884e91f8d01160228fc5000a00e469b8d9b002e00b40ee4045800a00e469b8d9b00a23f1c20580010be2005c0228ea300ae25943098f2d00b65ff4784405bab5e4bf2022c0511f8e01547e4803d1f8200e400080172a3a332ca15877710365dac7e5861303ea5d8479680990089015e00280391a6e366c0288fc7007a3f0400b9297104a1dfca1580571995014601e8fc1007200042f884ad05be03ccc4c84d8807b00e400b8b671f8600f47e393eb1b36016c7e2807d007a014202dc03d2e263f1a01ecb671f8600e400b8005007a20d43bd8e0d1f8a016c6cd942b03b9016e2478d36807b2d9c7e18097016201547e484ad09aa016c01c80010be2005c0c18ccb01f200f426c8d9b08de50ac204877d08a2212c32f82650ad102c601c8b1e812f3f0c02a84ad007200042f88005012e0f1c0708fc5260a366c07981e2812f147c2878fc300aa3f2425684d5000217c400b8567108e212440d88352eca3f1405785e3012d02beaa58624812f1324bc3944b08de366c07984d880c7005ca15877f10721df43e487790f0603b401c80010be2136425784b109563f2c7e78fc52ad2023c5a68f091f624bf40818f2c807b00e49f58fc7000a34dc00085f101f200f202ac055085e3f3202acfc301ee00148c08ccb095a) (ReplayFast.packedGroup 6 0xf160af871f078a14248df83c9063634921e4c15f0e3e0f14bc084250a1246fc01f911e878b1c7c284815f19d2174c091855d087610f42b98577078a5df4113831d06b60dac19887e90eea12021e2c573087a10d4211843b02be0c6c1e4822707890f2618d815f06f24d7a1e2d05b1a0e3b247a88ec5209d0f0632c8924877b608c15643b98caa00fa02ec05d009e112a125c71b083e0074125862b1c0d0ece31883b2876f4bfc72c83f12d3500260f58008875f34ac7f2828320510eb611e95e32215014662f954100a10ea613587d4874b5e9caa082ca8743284c37882a487234b7c917855286e71414852436faa5e0ed21b0d1a724fe0b421aec02f003644744664341844a2cd219fc33f291e33d219fcdf90ed1011e28980470ad621343ce433d9866432a197c99d0d465faa193c4fd21b50c5665796ff1d2503ce51b89c916a627b2076cf291e6e09fc7a0409b81da356c04d878b1072136c4d940ed81da03e40798c4081db329c0768d8a8627569460b430d86c61b043f2940f2e7d05d60ba81b512e10c1e1358e3c85ff1c548a442f98b8a431429742db8d7e21c42db83df05b50bae17c94cb26da0bac44388710e121c842f891c71156278451d863307561924a5882492efa0c843b08a03025e0bfc89486c9115a28a457889ce85ff0994990952885f34db417587f713c10bae3809247053e17c415689ce85cf27ac516866d146a1aac0108355266e501a170c25b1f190b7e35c93e6828f1a2c3ad85c527b2051c189971685bb22740a3853285b725448e9865085b35bf446942d5923a18e43b842c789fa43cc6f842c386b20d6c18f831d047a39340c980590dc105d60f2817485835a9462e40978036025a155c13513e90aa6a9f89c4854f0fec1db42a58b6e1002151c43f27850a4e2e6852c83db1d7c0f642918b564b12143c639151909b62d59702849719045b9424180e6340a119d727278908a62838e38844b16dc8e842138ade430a106d0c1031507f6b528ec683db03442c941278c721b1ca598127188906861a28347047606848cf41e3ac221d2c94841dda9c60d2a0edc6b911590766b528ed705e5075644296ba83a32d2c1b88b8880ef18dc03b40b1907a214405841c58d764dd20e0c5970dfd06fe5ce8ab925f612041b28399100e389c4358bf90e0624cc61441b79d7633dc0b38e5282030404051845f19650696af483632a8a201a0d0c959125502ee99b80ba83371a8cbf44195a82a50120c1c36f1bdd05d60da929c8207040c563417188de0cba022c6a900890556bd39159059504fe36791632f065722098cab7153e115c543412d942a2912093d64f0cc9046e96e8cfa822f0a6cae94105805e33f2081c24d16ad040698397ef125903f614b80a681ef107c38d90f50ade5e02077c41f0e36156c37e8c4481b717ac63b40d9a1061d4412540d78ac63632065c29706f60d72063c6c507e20ab467180a113064d2a062c4d5034902ee13580008173590c8b98696816313d41484099aeb6208a047c3cf0aa1022614989c080fb513c92d4067a66e000202dca270ac6274a02ad68f1839010e02187a7007e24740218001064a0094045808d00fe02240478dc91a0e3fd482a8f1501da0b7402a807d1d92418c0ec811d2b19015601280430f4e0154000808d1fea0b7468380891b9203b40458f15011e4154033804500fa016c4a7952d0a7e152c47e905d20c2159426b407d81b6036402187a70dc9015604780db011a268ca6990d52a59010e01f80250476010c336841f0fea0c944c4805501160234044808f1b92341c7fa9055209e3c5407697b9096620848c790f9220a3b2419e904103b661e202ac0430c7200fc11d87710fe9010e01f953f1b4e036448e403f807e1c6c8fb86390f4e0be402a8505007e1c6c31c87a723ee0be402a80431f0a00942d891ff1a8a0d7c15690a480ab4ee4a21403f80aa011401f4055804a015436d805080ab010c012830f243a43547148c5e80a340cc69a82851f51010e02280250d8e52ccbf3863905d6009c8ec8db6804b011401280270086023404480510d8e0b3a028c089011a3fc40648936808700948d380431162042c29c83ed1bf60354233843d07f60ffc2138027008a18ac8fb880122ea5df419097a5295a154c33287490e9a22c406a80d1273243fc92d818d1901010e012866b0e9a2584a2f8667008618f4069807b053a017c5b283208087492c870403d87521284b614025804a013c87080cd007a04340218449082e0fba021c043004a013c87080cd11a600f4331874d12c22454069931d154e5a0c0ab87a701aa1b7c086923d2476469c022855d086215cc03e80510ec62c72028c18b0e16018c028805480fb055c18d807c80a3198c3a681cd00a239b43378e3c80ab41dc8428def2066400c75882a32a010146bae836f07de067cb5f835f294a420c2fc95a51549010e012804f21c20334469803d0cc61d344b08749122a034c98e8aa72d06055c3d380d50dbe043407580d1247a48ec8d38045134e30b4028855d086215cc0c583ef1a3a0ee40b180a10e121ca4b488389076a5f24758889f06d6429c71d8775097a59b402180551fe636d416d82ab060d0156b4897e5155a3b643d18f5d2dd23b82021ce6d1c8e010c7344051889218b420b95ed0f1200d453a8054807b009402790e1019a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f640c18bb1141e2e942b184f51d222f2a0c1c2db17e505ee0bd888b02f6057458b8183049a308a0c1d1c71156203c0c18a372c322aaa0c1c7090d8242fc317967682f72c5c0ae91c702f6308c450887106c604b4b2286c10b5610645f9417b9156203c45087e515fa300c18183632bd20934360931482e30d949f385af181105765758b96825b2bec00a8709025a1b04a12862f217e092494d8264825b0a7c32283ab0e3e04b4098d77d069a5e6c294412d853e04b41b1899102622be452b4131875604b41b189910d820934520862f2cee1c84096836313221ca445088710ec2387494189bb16f60c04b848b62825b062c36093e682230c348f040f982e2092407c86bf022204b41b387ec825b04440b8824901f204b453783630606471c15988a0825b05c412486bf2c4e00542d9830105f629ac1b18ad30e12471c38e94f923c61bc4b568a6c822305c412480f9002a1afc0968a510e1216cc18094f90222473a096c0150d7e05c412485bb05f63454384830129f20446535862f284903e62378d172cb603e45298ad11512101c23787010732201c570886a81f31b0c237965b1a2e4f9a07bc4e9135903ce1bd932c815f4af44d9409ba5b6178cb8995ed015d00f6b52856f0136094c99d80f312e604441fe83eb07f60f6494d802909fa324c01a90ed063e24d43a6874b007a19b438d80f7083e3f6cadc8e110f664b7c0ae85d321fe434c1aa862f0bde4c148708b37095204b40108aaf18a6361c0ce841301f220943bf823122223052096cf0106aa1b4c1248c290c9a21bc427887b025a05ec55b8c0f1c461622096c12d0262314c4c087c5050605dc6848d8282f758fc359403d8136094c08883eb19260c7c01483fb09fa353c38b83550ade4cec94d967f2a7e24d43a5874d07fa00d487680f30d5614f46b58d090bde05ec15d829701d200f491e936525be273451d8021148d00f636d803d022a0ed4213836b1832018c0c18e1708e62ef45e086cf215505ee355835527520d7ca1f92df16ee00f41738c1881370c84b52811107d6324c4b9811107fa4a6c0bd92eb303e34dc1cb80292646034c13d944d12e64a6c132811107fa0fac1fd856f11ae4ca49c086ab013505ee18e802912e604441fe83eb25360e5c0bd88d705320644164839b049503ce4b9811107d615bc94d802909fa10dc210843927d603cc132941526460c84a0282a90df21c5cb528c93048e0a548dc8a8a81e715bc088897327d610e421b83fd07d60fec01482532676063c7f78935063e078cb5280f301ee433c7ed40f3806a0d543a5874d055235ac30d8d0927c6555c14b91b9115e070c010983728a205cc07941c3a3b23464523418f8ade094c99d897302220ff41f58141031d04462b780291886552476f938704261d343a581c306ba1a6408882b506aa1404538841701661aac77d40b3a4fe5e940594111aa921d341ae86991dbe070c3a5856f06365f24538909b12ea105c088844a86bb070c0148213188615bc94d923b06de4e04185835d12661aaa1b7c0291dbe55243a581c3056a15bc91d821318864a6c280939d0d56114a15ac31b26fd070eaa4874b0ade4e1c621802909fa070c1b7838b26fe50548f9816305690e2e014935906df070c94d802904263b7c621856f27020c2c49986ab23020d7695d844e838755243a6920125363b7c3a58029042613f4621856f270e0b2c168827d25d6070c69b844b01a245b465a82b505a234e41da836b04ca4e046168d37081603541b7870f21d24764a848c290c6219cc44088c70eb10ad61aa8717266509cebf7803484974ca49e694c0831f5a941d68034813747646278800805300a4051808f0e3e13f4879856f278e46fc0af96a511b9023e2b7871f09fa310c76f938700b243cc04d8d4f082e023c11490ff219e49fc225409b8ade13f48df8fdb2776057c0b090f70bdd00a64b98028805b09cc125402980525df42b7929b09fa0994016852719560fac04d93bf0569026e04d929b0146509432186db23b21aac1cb8a09044e12047b6402d805215bc051871f09fa1d342e285bf0a4a24c4a1283970dda190c00f83d10452023c86790ff2b4d00a62b7929b01461c7c27e8935005a3b7ca1284030e9a0ff4014893112fa063a15ac4fd284a239c48983c481474d9ca1286c704b624c468d409b81460fec04d40a3814658442b8871f069e3e342bd82c68147026c2b8871f09fa1d343a585cb0b9a16fc8a78737284a479c051818f8c86353c00e872681471c7c343867f0cfa025c8af8590813715c4b46874b228100b61f58ede80530f14284815f006200a438f8ce907920ee41e083cd0aba15bc21d8423086a15cc2bb924f08de028c25484c909a20f8c190831f284618bc01683310d360d72016c249053e2fbc0c5822706b20ad415d802d01361ca45bb88a1299621ac520838b13f9026e1138481148e026c09a8bf8805b089c0068b7718da39b40168e728147006c05183b9078a1c7c28483da8147057c01483c50da21c7c2848ce903e2028c0c780e881470f342b983b90ade493c21a871f02be0f14368850919d200a41f186c90146034c0f894a512810f8e1dc83c50a121c7c00d83dba50a0c820c7c383031d0f360af8509237e0ee468043c1884e10f4bc043b98782006c0178029077224921e0c01b005200bc1e043c9aefe) (q (ReplayFast.packedGroup 6 0x26641b285bb0b7a55dc9be899e81631d6c4cc404b800602c405b8917010e02141b293170f7a1f04442804a816f1aec4b440478242254a00bc12112a6141405b8017136e048403f8083010200bc00d8031032623547dd93890202011a00bc0b70ba626dc2e086c926e602e40c580170ae2038205cc003010e021448b8999135e4c3400b8365040a1f04abb886d133e031430140b7936e170436493732bee16742308017936e000c03f8087010a245c4cc89af261a0d942da87bd2aee22144cf95910676005a053c57907b9002e2e1818d26d61ff41f08299125a09ccb1893d6800726dc0908003001502960b389d28017002c156404b8d661b9c3a34047869e35ba007c0df0395002e023800f00960294053893f0015029e0418081010a034407281871ada269434f835a8017003c023804b014a173c1388083010202140058d6d1af626940e582972852454c6be815b014e0e1c3a88d70814f563ca2795c28017012c941800f032e02dc0058081010a029c1ab94131b6636a4b3c950b0e6636046ae91df1b61029ec1180a701a6039c0fe40a7809601fc0c480a6814b01fc0438081010a36bc1778297030e2bba025c0470096003c04080a5001a011c0418087010a36bc17783571b9a02f4a2781cd1b12169c2e680bf1bc202e447088ed11ca23a447d838d0d7609a205fc083010e020404287511bca13146ee85f9129a257c4bf8995071a1aec37440bd801e020404382ef010a36bc1ab8dcd030e011c05e40b9810e02040b281731ac614ec6ef40a5814a02e205ec081010e02146d7920b0bde37943a88de08173003c1778087010202146d78189052e0a6403f80df0102021c03f801f204a23fc1e889a70db64bb413b8da0814b011c025d5a108d5011e007807f031a0bbc0418085010235b414c80470b860634bc487171409011e58491f480730b3c166890d00270c6c97b400f801e004c0418087133226349a0885510ae2214464835b06be0dac15d90112c72005e14389a68027003c05280ab0b8601fc8e1978904e6142cac78520801f063405280ab010e061c0c4800f0ba617bc2688969002626bc35d9647134e1a9cb6b401380fe23fc46989a71e02021cb2389ae801f003c4cc8717131a0624052807f0106021c04293410bae21547fe888505760d5c14c90110f6e234c8f38682801f02acb8782bb031a31ec234846b01ce0f4cac78eda8007065c09080b7001602f40418087010a17c43ad85c900064d3c00782bf00263c340dc81b51c863cec2ba8ffb0c5a05cc01c820f19ca1f1c21c879b1c7e3fda009c75b3066172400b85e30eb6172424b8013042e427c19040138b921d6c2bf8626801f1d6cc1985c9001e4fd47ff95ed00263ffc00bc75b2e2a5c44ac5400f8aea005c177934f057a1d6c2e4800f0c4e06cc190400f8102021c00b934f057a365415c8dbb0eb6003c6ea808701020a1462384331bc5003e17781f10102021c6ef85c904fe3684178800f130e18b4a018285021a311a007c2ef016e030405e80bf00fe021c04081b3222a00346b18169001d005e2e480170392087410b85c9052e0a844719740802f4d3c15e875b306617240c6971508d25c443d980d50c46507c39781330645004e2cd85992b81000e09080030b921d6c401857f002e004cb7b80470096484c0da862c809717240438081010a073410e88b11b5e311c72680b91b420a0c6dd40478afe1d6cbe083c72be6188a009c803002e051c4d3857f0006449c9a785c90be2065c04080850026072c00692df008e012c6d88f852a6657b46d18ded0cde3762025c6b7010202140258dad1ac23e140b48d9f04d6237a025c121010202142898921129224f418183710349011e04380811ba6377c6b18169008d004e2bf8197016e002c0418085009603dc0da80132ac6383c7878f0b0272325207bc57f0b925ea49bc97db0ff5004e05b800b0106021c00940178eb648c40ae40139e32326470981391e2d000e9a7875b002615fc001801701ee12340d982ee82bb0dd44cf40178b9206f424c40138b921d6c2bf8dc5000613a407b93f72e86112c0d9909f099a0bbc243841708d9000e3ad857f228217246e281430be2065c00980030366189c4c3801715b20f548ae40139a72258a001c0b70006030405e8083010207241778d79187e49b46ac95ed02de004c6b94017800602f404380811bbe362400b8c4682434e5c4db40b18b6a16cc4834057816230b47c6912700b21c641a78aeb2d4a0574129892b06920d140f98121006a50f41e78af70e921d2c02b875b0a0e4f5c0bd835f03720b344ef817082f74f5c15d83570392513c0b8c5ef2b55015e0588c2d02ba00a438c8f8d04a6449c1a7892b0692048402b415d82ba02c46168f8d224e016438c82612a2e4a1488595e502e259746a04171869e4fcc156415d816230b47c6834f2d4a0b52058d6a5016205c40bd802702ba0dac0c1415d82ba02c48c490aa82bb05748e388ab101e370c058817b004e05c4b52818386b6062468e4171a38e2acc058815d02e20c0c58b41719156203c57580b115a605741cc8201147d02c63fb8c2318561fdc05891c7114221c40ae86b929620924190812f0052251458f86432cee05c44e58a8f27262a62058c183051e01bc8e38c0917e622842d580b10ac628fa0c1c7f71846471c450806f0052) (ReplayFast.packedGroup 6 0x6163608b0082fb02ac36493f709d21172088cc1102221fdc6038185181a30448e388a110e205f4a58418598221c2408891c71142221c438804903b63032088d69d182204448e388ab101e22843f28871170630345808363018a5fe4af48c0706d60db401340a78eda029a0bec24900922ed499082db17b904460888c11004202fe3ff80bf2ef9044660380490222049e920848282230444156804882231fdc608408791fe23dc04340bf869a2bac1bc871d0341017e12d805f0d121b1c18e933f03460a64b54882f01c102c6352812680cf0854ae3404b8d521c64b9c404980924e5c02480670162012c8a5874b1d71012e128804b153a019c02480b11006044405f818b02fa2e0c0c58371041e2c020becabf16422d041819645040a5a1a05fc0bf168502c60888c071812019c0258b01168a1f6c5c1406780960124088834f0e3202c42be857b1f1a45043a582c71269012e024817d10061a9c4ce804b153a2d145c18067180105f60249397170606ac025c04b0d9201249cb834f12ba05f4014860a82fb3b54024404b8222012c60340bf8cda267435380bf16fa019ea9891ef100a174c85385772c2a486a025c25102fa012c0148184809706c40be86d3009209446008a9d176a30245a2804b04d6203c0339531170506c60be80490afe1d6c9c0914104e106ae6048269168906165da8c0904162f720bec04910061b4c5da804910060944025880f180201240be80490d4e2a74a988deb168905f64ce8b8282f31c0c3a387c10ff21eac1018561026a06ac9e5879902fa05e40d881e109f2224c3c087af030909c66048b45170609a609f8c0c80930124608411180920114608403f849200fa024c269002a471c455880f1142221c43886290c8a1c2412882711dca0a340888cd329620b7c9898249009211d4190882b23fa143c6df411195fe2a6c0888b8084e309a400a91c7113e429c450888704e2015c8048c0c84e309a400a91c7114221c4b52825104e23034a5882df04923a0c4fc83210e4615e46354271981a09a4128850305bd09a660387f7238e227c85388a1110e0944b4e8a9d181a4f9c9da8e812d12302212ec6790cee1d44911425184a20974603425184a209a46084251953a0d9400a8271063a1f341288b8084e3005454e8365069a2e0a134ca9d272e0d945c1425d84ba2a6c134825d06ce2bfa134c25d0fee519454d8c0f06ca0d4c5c0425d84d24cfc134825d0e8609c41b28277170a30b4575807f168d09dea3282e106a62dfc03f8b2084e309a412e874315322a7c170807f14c109a612e8a9d06ce0d94581939715990976b5287430e12009c3fb825f04ae1c94450889f110e429c9da80f715fa0d9c54c4251a38e228443882492962094454b83650c522df2128c743238e227c85388a1110e1fdc12b93b527165b3c02b408faefa096c901977d04b6094cbbf87ff04a200d412e83cb011e052a12ed77d04a61ffc492425194465dfa125c0f914d1091e919950484631b3c6124213a21a114a041c0832399083e38186c12e0d07ce9a782ac836f0a344294167831a170c065821b119d05561bc815480eb60dc0b38075036d07362d7886a8387479c25241bd9e3e3c142fc8f1a833b06b431c96a5033a24920dad16b236652b42a985052e0256a20d6c2550e4504aeb0793110ebe04acbc282192aad069e2e38dca834b1c04435419d84ba009a001c00309b9066e00194e6831f000c8b741838006483a0bdc0030f2d05c600191ea80871a94021415dad4a1ce20a3d2f31dc904e6491832082675f1c4a3412180662492080c5c90c4503de622863904c10386a9f83a4819f141c20b95aa818f4ca404440c58ece2e0a060c3bd0f6d02fe601880317f5019e1a9899d00cd02f6ad8902c81730af4a8b40b7982609ac5a440b389860942043c1890da10216b52935d09fa05043c6814911a60fec9f2929b0ade2f8ca1283ef082e4fbc059844b131612fc8b685ef0aa5020e4b781c481030d34a3287b480ff458c43e8881110e231c9da4047912a21d4c0d4017862a05b40bb8c8c8007011c0018017135d011e4d780032aa602dc00180470712028404089a700fe020c0438085133e25a401386bb238e1acc45086f110a242cc4c689092d9d02de00180470712028404089a70106021c4cf91c711422144b6780b7131a4c3c650897a816f000c03f80c70a1a142c0674081810e0214ac840478006011c39287090005011e4a988a1110e404445088511146000c3fb80270492095c12f8047131a02044cc892f00061c044d782ad248e245a040c92f00061c04042807112d21a148508916808f000c03f8083010e4c3cb2a897b1e9a266200bd1c726324c6a001c047016e005c0018365136e020c04088db040202e448d9607100e1eec98b81ad034e24a42d785b9025e249c9c289208173005c05b89b7069e02e49f989288173005c05b89b7069e236c001820106ca01fc0418087262e1ee43df884f101a4d041ca892706d60b0c84e40b780060d940418081010a0c0c05c80b7055e1d040d687bf101a478205cc0030402240205bc7e710164782058c34f1d2d005e00b898d0162223442b8083010e4c3c01e897a816340444d789b7010e0214ac880b08007000c48b40b18336269a025c7031fb9005e0238017135e012c4b489b70162000c0438085122e))) (q (ReplayFast.packedGroup 6 0xe409689ab274504b61d591c7114221c4a5882492efa221c35c80150c6650841ec917f253641e2054d77d0d92171c274849d03f60362030d6a5253600548e3889f214e018404b80d7015200e455a8709148656545fa40d7875602fc94d80150e421d84894803912963072054c5c1015200d446b8cf12bed018636485cf01561ff4015c33907c200d2010c4e9089a469c78140158056005401091c7114221c403094b116310186124977c8093167401c402b825a005401091c7113e429c322977d0ffe0064673826106d60e041bf802b07864d4c016c34d0ebe5544789985c80331d7cbbe834d07625e6c6738343240e468200ac64500320054b3e93e6802b0054156818b2536471c450887104ca0c447434015803219143808015227200e405084e5238e2b8445088a310e21064016973b174e5fe456d4015802a471c45088710c8a0124b3e84188093012401c91c7114220f400c86450e0201842d781cd2c8a399406b8af480c3012400c90c713f24f9a024c015238e228443886452cee18bc024967d0c9601841268a5880c300648e388a10c8a59f40d288710b7201844eb97f91439018600c91c711421914b3e81a50b722dec455880f0402289c1cc4049a53613fc2e280150c8a099412480490e3a471c450887100ae14649f2402d8b564f9a00cc89100320c7c19083ab0e860924b1380570e3a471c45088710ca20f64325862f2d4a107c27682ad005a4424b7781870d420184b0e857325dd01861d5871d0839006609e96a5028600641d5806102fa00d432287210e3e318c20b91e709da00b42ae8f5282fb5a943228033022e05f41ad8359055a061c3ab8f85078613b40168e9d048a1f84a72942282fb045c01996a50c8a1c841c284ed055a1394016855d07863a7464e844b083e1aaa030c14307561d0c322831d0492098411f823b2c4e427402b836b0e3a59d4b12854721590066322929b003225cc12540198e124a6c3a186450af200640be8725270e2bb445083d900c2099200cc57925360be400c93d904c209920bed29b0e86191400e8725114221c416e82652a2e3b920abc55308561892059c1e90c0224ea011c75f0b92008c8d3970b0ae63712011c0b3132e11fc0fb85c9043e3dfc011845924be49040ab809f148e2e6c30683c305ee27a20abc0b300461d7c2e4865a81670c241859241043e172498882c5039215cc89080b323f102ee19280bb1859051e1b889b48017002c29040fd843e15cc34740f9a8e600e2066cc6304e5012e02580a380522fb2025c0cd0146012c5f3933f17e618dc1708bf9238e1c2c45088a7113e403c4438881214e42ac9da86732fba0dac35d92210d6a0d62025c0a300962fe40ce80a317e62fe48e388a1113e403c44390a721564ed41b5960906b24afc14684552b210366ae9895a81931b1c06440cd984a028c5fa40c984aa0a64b5493ab04dd02662e780ab00ce497c1ac83bd01f9025e129894480c7210c610405b8dfa2492016c55d0e42025c27e802d085a150c0ad81090c4a04a2016c02d012e13f402d855d0aa60ccc19b8ca50db60264031909681331b6c39080d9232d018e016809700b615742a98337194a141401c85dd0db61c2427991c7113e0c94380908521563fb4171823700c602642094063805a157402d8553066e025c65284fd0db63fb485582e30a0a00e42ef85dd238e228444380c900ee018c56e903280c742140348fed234e37bc13f80f11f52060c93f810d00c50326521856317e9016e04b84fd0dfa00b42e98545069a469c38f8073238e227c85388a70fb2529ca5c86cd06d65b5c1a5826302ae091c72682c900b60a2a04bc02d004a1c7c07c8417083e109c2168d01019a051ca1191a70e3e15743218097048a090c871910701920b244ec86250ba6152c0ee4147a536480413240f9805a009438f855d282e155ca1185d3066e03e491b869a81f318bc04b90e1021a11241ec83cb0c8609149e39107234e032416491c7114221c4b3e86491625025e00e801f0c8500b638f855d0e4210cc04b802d01f21aac95786fd18c6033492588fe819b49fc06693d481f3195c013402d8aba10cca118097088a1c7c8d3817d0546056c066807b0212249407c80d10aa62aec0a38721004e00b435541478a0a0c6c09d8253047a051a07cc4fd0aba0ccc2a28625177e0d340c2813b04a60ab407c4185877a09920bed4230a0a1c7cad980d502b7460409fd27f064104462e08038818b2cf452f924715790126b2b9284807304442bb93811706012408888030d4e00e41c481a0809306ac01cc111007201247c69127027a301c4c78d1c80733034024811100721c6432280c51f1a5b441c4834f027e4e7c893812f17ba2ed4124834f0e3219142db83df29d6255c3b588770aba13cc43490e50e76353c36d80cf2096174c8c3922d2b4900e601c8b44818b00e45a28049022219141c496d11f1a449c1a78143030a0c3c062924327e642740c5836b067a0d8c580413f8b9e1b24055817d03865a6497b4039827e00e4088864517ae012209fc03916021c0c0888039009244d40c28371142e5c1c2e993f7031500e602481110712068c5da898f0b9e1b2405581b10ffa0f84606813f1812318c47c815b007106c636485cf26e5068e35f83250712303403f8c0902221a9c08887152e72068620f85770369) (q (ReplayFast.packedGroup 6 0x30a2031c00b00c5076e0058a46839b002c1db41038016040a0dfc00b037d06d60058c2c8363002c9a641ab801629e20d2c00b1d65068e0058fbc8343002c158419d80163c720ccc00b22e9061600584808307002c58a417d801647620b3c00b2d3505460058aa88287002c97f413d801626e209dc00b0ad104ae0058b9c8243002c5d5410580162ba207ec00b16dd03de0058bd281df002c5e040db80162ae2066c00b165903160058b1c815b002c61040a380162fe2050c00b013e069c97f409f80163962040c84f214e193c89940718ba603ba02ac00b09ca48c4614404b801630ba013c00b16bd00961188c22803f2c5c1818b96802b0c0c595400b80161fdc005801507e6002c00a878d0016005401383fb04ae47f476f4015802a0094005802704ae1fd200ac00b0fee012c012801f00160ab48e388a100e2015483a82ad2d4a1d0c710807f002a306202ac2ad03161c0443580552412005601380152e120fdc01c9271020a02b2038d1c711420ab40c59683034a471c453888120ea38848b1806f962e0d9c559404b804a007c0c5870117ce471c45088a71102012c15680c5201e5b244358ec12c0a146a015c02f10f1009601280810015009600f800b004e009435b86c50cc201bc013825727ce062c2b7820c804b0094005801f0056169c3fb968327ce01be005801f0fee0ab400587f7112100ae2d387f7238e2284380929b0b9e170401c802b112221aa015c0552e125b22012c01f0e4249a200fc7090056012c012806f003e5a0c7418891239d01be00580270016005401280a10a0a1c7c87985bd0bc615cc897850511d50096025802b0016009c00a8071013e01bc2de8c1b0cba178c2b992db004a3b0c9ad409fa546002a037c0390e12002c015804b00de00540389683239e009c12b91c711422144179817f20ea027c1b38ae717422bd204fca8517422a4a038c75f0d8a0fdc116962f09ed01be03885a712c2386a025c7f7001500ae00587f70055007e005801f013d00ae00583f300562c645fa89b100965a0c5e785b727ce0d8c2418b988097002c01589b107e6009c00f92bf2d1213a401c8455220601bc2e99551014204ec2b994168057002c015804b013f1b1495f83f7045a13a488191a70ae6112a037d1c7114221448788291201d012eb4181270016009c12b8015238e227c85388a1110e0284b5293b501ee015a015c01f01fa2824050401f89d2002c36283f7045a16f42f196a70ae618949ad81748017002c00f8aaf013e01bc025802b27ce4a6c570409f809613f400f800b0b4e16bc01c809f2cb624d404dcc430ada026a04fd29b009501be025802b003e002c68b91c7253602fc44f8265013e429c70c92df12860d44a8b835906d6450c2e993252bda15bc2a9404b803e002c557800b003e00ac05191c7113e429c45088870e12012c037904906ce2c449da8b0f1eaa00e4aca89da8147012c05193e7003e002c2dc8aae8147002c5f6406f80162abc0c5800b27ce0d9c589404bacfa00ae015800b184900ae00f802b00162abc38480a3014200a40258a3b2b2a01bc04b928d0071028e0058aaf1342471c44f90a71142221c384925f04ca3c0412c82531e9a4ed45f68c23147601beaca80608057007c09e802b238e22840058721155e01bc2878121007202fc3b090c922523c02037c13d003e002c051802b801600ac01c85d7155e444451d402b8142002c8e388a71102228441e8b5522c6308c01e8bed0abe00ac5f68aaf077e0f64bc68a3a8057002c8e388a910d22abc450803d17da157c4d08887107a09947808bc704b2094c4968c4511f218bc0c9835f05d60a3455885112f19007e00f802b0046002c60a87fd1cf200f45f697090072054406d81668057049c156401f8016007c203967d238e22ac40788a100161c045c98a3b16260d8caf4963310d60dac60a934b007216ac6328bec803f028403786c90156173c4ae87fd003e00aa037c06f007203348e3812b027b002c60a40cd8ffa1724b5283e10526002c0508c251e02471c44f90a71142221c428800b276a464402b817f0199027e884809e8257228c00585d72caa194c01e8beb08ae2e8a090c55f0e5222a443488a110a220f40cc402185763aba00ac25f004d002e005803d0029002e1d580150042191478091c7114221c4090812b027a192c12482650c9220f419093bf025e54a42b193a3001600e209ec13d004218cc5e7412b8242471c450883d10e205f40108015013e04ac15e93aa825700848e388a110e204843228f01107a005412494b10c964e6c31786f117964eac38e81430dfe0aec565812b177a157c103851682fb081c1d041438b4e4c440c5413da38e0b6c450412180422ea48e3889f214e22844438871002a0484b528bf5296240241248bf3025b1c8c6318eae824300847f491c7114221c413282490c9618bc9cd94b111460054380825904a6015c38e8acf007218a4b9d8a9106ca2de206bd1c1234e0b42030cf55007100861d580610e42191400a83e90d92035c2e384e92bf6497488183d300424eec35540d7802a471c4508871110e4a6c03083e9025a035a00fc3e9253e0f5400f8120825b1ae431994b104920c848bf8b1e80c3018439083ab238e228443894b104925df400a86b90e024a6c443942107b202a40c5886b064204bc41e87612252) (ReplayFast.packedGroup 6 0x156021800f2dfa5a94002801100660ab402f874d0e9206246fa8573022e27da021c005055a049c007800500220c3c9ac8fa70cba3a240698355004749fca69402180860782008c005055a338c09580110042028c2d58055039a019c38287470046203c2c7802680cf00141568ce3039a012c02a800f00460d8cb7e9359019a095c03f81d918c606d202ac0672c1e008c02a81cd0042028c38280110b56019c1ad836b000a583c09581992195019e03e96b500cd01f60c496a505b2003a033c1890022008405196a5001e012c0e683ef276252bc420883b03aa06d2010c085001f0084007405f81a2085c0c3941a8043017c002802080bf001402f86cb0021017e0ee800500461b043818c0500be03f41b1824d264e16ac632812080bf0014602804b0b5a07740118067049a017a033c3d907be310c051405f8c661b0491c805586c604aa019c749000a0152011c0050189008627281dc80230634b52800500221bf437c8e008023003c008823702a900460078021042a1d3c002801100722f4430a81c906be558488d863506b500460078021042a0014116835f22120bcc233829b0eae446c2ea81dd03920044334402199c60014072824702aa115426384cb06b64e2402581cd05e60dacb37964b0369003e15680058096003c033802300420d5c0c38005279a504c1c382f7208a46c402f81dd0d720dac0c4818d2d4a03dc22b964b036a1ff4386400580be077431986b9001e00840338357031a061c0bf96a5070600f438f800501ee028c22b82072d260924096817c800b172401186c90156504c0e190eb13be0012010c00f03120a4c007818d02fe019cb52805f03ba0d64025828d0c6600cc0508021111a215c85980f6806713d4051400f80ce5a94007807d028a020c1398033014d020e01780a680fb019cb5280a100be07740d2805f00fa07741af828d009618cc010888910e65082010c1c501ed003e28380672d4a0d7c14c80210b92003a03ec0672d4a17241ad87fd07c20d7c1398297045a097c01c824b03ee175488b860480cf020c0c6807d0d9202ac94187611cde1a64033407d810608540c6807d0196086c0d3407d810608540c687610e9e0d6c02f81dd0346020c10a818d06d6021c15f81c92d5607a4045807d02a9022e02584552c9606d438e943d1959021e0c6835e8107017c0ee804b01fe068c0778083027a02b407b85d708ae591c0da808b004e0d7c14c87fd010e3112045c0f708ae175c02f81dd0c661c0c388808b0dea16141ad885706d62324b954083810602b2045c0f708ae4b2427a803d0145020e045818902fe03fc2eb804b004e020c4618851216207b40c2408380be0774319972b01ee0dac1ac828d0526020c051408b8bae062402f81dd0116026442a8851110a21940fd829303b604ac91680a283f707ec9d54099811605fc0f6804a8117062404580f725061d841bc809883db115c9a08ba1007a2f9a0d3c1ad034e00e2033c5cf0156019c0c689a50196086c2c580e904a205520d3c23f0486233a0c2c03d024105560c6821504c1041e09197ba8207036c04d80d301ce0a5cae982c1004e06143e9812a81ff5a9436485cf01561ff4b4283390f2a138c27581fd01fe03a431a82ed282503fe0c397cb0d3e2692050c0ab0b9e1b241f087fd0672455c01a402d8032096c01684ef00321b1c08181a700461d7c9be86170c1202843358683085656ea050c6c712620ffc21b93051f7252cc4bc86ef01fe35fc3e8402d80321b1c0168103034e008c988820d0096099436d817d01420c2c0f682d102aa4bac07b845719763f82050c10300321b1c0168931043209bcbe580190d8e00b449881032622086413782a702fa06d40258637041a0284083828d0d62222441f8fbb0c4a15749d180a28433088410c876f1df9040e00c85e704b6139c00c81a70d8e1d7c36d81030c764c44106826309f5040e27386c72fce19a4a8486fb07da134c131820c805b096c00cc02d24be1aac0da8107009605f436d90631cfa006418d8fa90206068403f402d81ee1aac083802d02fa1b6c8318e7d0b8a1d7c1a6831b0af23714028402d83ba1aac016817d0db6418c1a68048805b06d43188107014613d41124019aefa00641a68ce706fe418c9739293005901261068237035a15cc0248e1f007107ee0fd804a820f3dfca788107014509be074875f06f65b541ac421fa5be566c54041079efe041c0ed813501b5041e23f812f0ae6087c3af826f076a5c2c890821f0b92071c0f8875f130e041c920881e84df5c2c89081070ebe172410f898724821dba00bc017062a3bc40b58d3081df16a42d680ee84d316042f742658b0211a2131c58108d500e62cf803884c3168401c425f8b4600e212ac5a50071094622f80388323064401c424b88c600e2123c5e5007109162cc8038848717ac01c423f8bda00e211bc5e30071064e0c98038831b063401c422d8a1600e210ac5c30071083e2df8038841b16f401c41ad8a0a00e202dc05b11d503fe046876e800703fc00140c9835a0322035c70300d5017eb52805e83db03540f640038962000a0d8cc1b0071054609a81da813708340a8820f036213fc04d8fee841f4a6c106c0a30b72036a0a8c1512536062a103c4f5213107ee319828d038907860be96e2817747a410081da8017002c05d41dd8016)))) (q (q (ReplayFast.packedGroup 6 0x14448283d68017001418e872d0dfd00160108033003a04f40518705001a003c06d819d012e014c013800b03b604d400880ad020604a41558275000a092418d825904b6077400c81b50d560c1a00cc1ad027a23e4025819312ae0d6c07b839f02224372008c0a3001e036c019800d0016076c09a819d00a6009c3a2803f007a00b401480f703ba0a9400c883b0102174c2b9841f0f4a56ec10f400b801a003c0ce80db00a6009c38880970e8a028c09e831d063e002c12c8011006a076c52e8c81024a0d6c1b5801b08f602b200dc13d0ac2080c038916080230034007819d00a6009c631800a801b028c382804303160074056889b0036014c013800d0bae13d4040400d827a006c002800d053e010c0c580a3015a007400880db08de096c03381dc8087003401fc5c7008600ca01ed33f005900660308018805313d4030400d81ee012c051800d03ba007438285b7008d00360518705003a03dc2db800d007a0314031802921761a9401f403d80960074051870501ee16dc44a8885027a4cfc12d81b502fa01dc002400d85fa003400780da801b028c38280f70b6e00f40064063851a0d641b58062805300a4062403d80960074363933f04b606d40be81b7059500360cb803d01ee03140498197014639fc31c80b503b604d4006814b0e364c22031c04b014603dc2db8705003a21ac46180630d4a18e4a8380a301ee16dc3828033003a22fc375871124c2009c14693aa80c706d40be8d1e8067018c00d401180660042033c17903b5007600e809e80a702fc031401d8286073402980630039014e0e686b72d1206d40b3925f04b64d9c047809728ca02b436d817d01ae09e403381da800b018c002819106f90016031800506f6605a002c063000a5df4190831d03b6014c363933f0362035c0da86db02fa42e40568067aefa036c013820304d63ce47bd8cdd074e2932029c02103ba0c74190812f00c65df402581db000a026c0a7828d00ce014c03d886711124c4c22a80db0146080c2b0860709aa01fc03e80f680ff1b2408884a280fb18cc5e4407b83ba076c04d883f0146158428e83d9034a1b24088823280a7018c0028b1f012e04bc0ed809b057e014c01a8c81024a0d6c1bb81111a6e035423382550ba601ec41f80a30ac2069428e407b90ce036c0518561228d019e03180ad24be0122031c0630286012c0ee8703000a026c06d812b06ca225444d87f90e8e2214853883f0f82019c80481b50096008400280db06ca1c0c04d80a302a201fc056807b07b2069478180a901220aecb3581ae80f7028c136806080cf018c0a1800501360774381812b01b60d9401383710175018ea3283552d4a001499f81db036a05f4031836b01b604ac1b28201123d018e12d86c701b20a5c9b38085000a2c7c064835b0246320437781ff18164b0c17e89df00c6355c04f81be80c7076c00d800500425a942b9806300ce01ec9b386c704b602c406b80d902fa1b6c14b83c3116603a403e835b1a663204bdd809d046e549a03ec0830166005a03dc021003615cc0318005012e01f4041807b0662293caf0407b8ae6008400d8063000a025c03e8083010e5a940338383078622cc659807b083e52b4315978e80f7008400d80630e3e0014041822903ba5a94355808b06be0a34025817d1a022614139824900f62bca045cd012f75021e0d682371d7d020e1998a5c80fb019c38f857306b601f40af97bb035a08dc03086ff2c92190a03ec71f0ae60d2c495841f00c25e04bdd40678e3e3eecbe58161070a1e9450d406383b600141aa916b063a0c7c12c8c8127125aac8e586908087006c002875f1b96006438d96a50ae6107c05f839106fa032c416401b801e008400d803d8136028c062819d0e0a00a60da804b02ce05f471a93b310a5007600d809b0356066418781b50096059c0be86db187201f200dc01b0c72566c89f81ad00863e143d3401b813600840ee8bef0342006c0d5808280375a94014801b003900a60108509035a00a4033401d8e36008447c92851c02019c0c9401b80423a5c0ee80a3083e1c6c09881a1003a006c0ff82f323aa30f41c892df2f7615cc0d6855b0ba6090c043803d06b250fc16097f700f655cc08a403d8aba076c02586331f0a0a7434d957301e610ec3d6803d10ee21a40314087a3624462041c0c52e3604aa03fd38d2ca21742014d10900524754bdd407d912a075444d4067864225141798e8f020d01569b091f0807b284c325824d020900be0f297ba805300bc885823d2f965eea010c0550ade008427e8a7f005200f42b781b5010a44c404d819d03ba0ecc06240558ade4d5c10784fd080614ac9ae803d07fa4d8c190951700875f2cbdd835e80531a2c38b85712702008427e9135005205241938043141600f4113830f250a5dbc02a968d0e964a44219805f954233e202ac425084e330a021c571004200a427e8a7e805315c429581e30d161c5c01084fd007a109449181948043021438f802909fa00840a48043250a5df40ee802912e613f438f80210292010c0d5870309fa00a438f802112e605240a0804301364a6c0c1889b214e21ec54181b5276a012a021d2851f19008638f802909fa04e476f400f801e004400296a5008659cc0cc830f00425bf401982ad00be1d343a4805506b610541c1833511a60f0c37f89f10a61) (q (ReplayFast.packedGroup 6 0x379c565902715c6005491e8f6080f300ac974407786d600ac971804106423e84029cfe7050209fc69691c12055008e01f832100563d1c50691810045010600280010e6a3e747f1828104fe010c81391c1064100ee01f802b00a600ec020807106d628441ad8029005f048c0d9802f006501c60028001063600ac03b80711a163e5c02cd1c12302405c069827f20de01647ea4071807e001403b805100564ca47d38029230233544f5826b00e234b203bc03f000a0144000831b0056016c9948fa7005227ac0368f7504d63e84038c6a7145d01b601f828505024a847db405b80b60012028c00500020c6c01591dd00a2342c02dcf97050a0a0480b8fd520de1a9caa04051807e00ac9948a0c8083000418d812f005605bc0b68041000a01447928ca701a6042c79e827f1eca3cc402cc6a704f5010601f8001063600ac8ee8cbd1f4e283466a810f297500ee029803f0aba00ac7d3832100b2016c020803b00cf0e744e0403b80b650e403382831c6e3cc408c803b00f2485c3bb4067a872016c79e8e4f03a6046401d80790eee1de43be879f22ca1f240a9940b026e56641084041800a00fc190802b1f4e010493f8cd51a5a1a9c031c047147d018601f802b06520e3c4f24041807e0c8401580d31db60e74020405b82d205b47124041807e00ac994863f01a63b6c190800100c6016c0308e7702320102031c03f000a00ac9948001202e33cc50880612dc9010601f802b01a63b6c99480eb0642000402d91a700c237a48378f650082067c1c7916880c3001401f91a7005603449c4872d086628cc01592f30721016e00281151a5a1aa489b4059807e0c840158fa7247a01646338cd502d2046402d93291a160ca44f9405b807e48f401596ab02ea312402081e50112088c679819701e204dc3cd8785140e025202cc03f00565aac0ba832102de2b2402d80891b7a016202dc16f01d6016603c877d109604ea029c03f0056016c0298fa7064245ac754923d190a0a0c02c810f1d6d016e02d8053807e000418d802b2d4a3e9c7a38ea91d36014c13f828101a6034406a8eb730fa321202dc03f00ae00ac02d91a7064245ac91d8e8b1d9e380c6b28eb702e6067c1c78a1125e626fa02dc0570056016c56f8c8480b700fc02b802b1f4e0d64190916b1d520a0c1ce8eb680b300fc0158fa7064245ac754808929ed015e01f802b26523e9c8b58ea900a60c84044927f1d6e0a0c642405380020c6c8c08e9b05023212028cca723023892025d06d0e6a41ba021c005000234b439a8d28803b00740c585af0065007600e8bed007b0114002402b800a0d3c000401d80562f9c01f8005003a0d3c3818b7b167e287c10087d30d722fd2019c005007e15d438b875b041a06b411b8fde805700fc0028b7b040a1c0c3228001069e2cfc3e9956f17e9008e002924d19621cd4a3d8d2c8027175c0d64001800a000401980452df61a9c7c682490046004c02b8a3b06d2290a011c0052df61a9c00e8c19000a00047c68249008a00740198c1d06d23052009c00500260004b7d86a700423e341248045006615845f98bed06d22fd2009c00500025bec353802b00424dfc2bb8f8d30ba00fc00e9835224e016438c8033207a455402b803d297a0c3cbcb8013079e01b2000c31d000a0004021954d009626743539329018e008a025c0050aee0014021800100964e0436e9329070e49fc0f48691147d0006000804300a209ec0028033045e4f3c82084472702548a000c04300a209ec00080330096007436d9043062600142bb96fb272e00cc029811b088a48f48a6405380664b0c8ed914c80a3001401986a72081012e00280430cda09ec0008033003a4e5c9bf96fb0aee1d2c025912d207a01449c190432eb20b9420d8433084a10ac2a58269119e33ec77b903520763af40759807096245c43bb8f1110220914a87903880a319b401980e5039e07c40fa81eb23e61b8c7888ebd1e8640148219759023a05b407d82d70856063c258903a809700142bb93970e2e010c067804b0dba5a941c3831f21d207bc18e910b00b22332025c0050cda1b6c2bb96fb008a4dfc9cb8021008609ec0008033003a40f4bac903f086610942159035207617d45f380b707be4f3c08d826b23ae1eb45974043800a4e5c0718043063a0c7c9c4819300b20634010814a808f09ac4f940438086011c00e85d71465010e07180e7003a09a4019903f2ff60004176900d01a60c7493f8042808f00149cb801d2d96034c18e927f0aee45ac348404385063412019c005272e00ca01fd397000900ce00280331daa0014019836b0e320d1c1a280051c9a00fc00e802126fe15dc0af81611f1a1d243a5985d1c8208ec6d39699224e039c02c912501be016c16696310372496a01fc15d000900f600286a7088e10cc870944d00d900ce00285770065006e00286a9003500ce002831d063e01641b58359047a0d6c09196a500661bbc35488d32d7a1cfa019c31f1e8e00141b58359063a0c7c02c96a506b6048c11e8035006600f43958228807b296c002403386d60d6418f831d047a016405c96a506b6048c01a874f004206ec58f402d831a3202014c0050afe00a43ad89e30c5900a644c8004804f00143ad8dc4803b4fcc002401b8d7a0ab200cc1b3044d0046076927f28a1003e00285770d4e1a72006c2270fd2) (ReplayFast.packedGroup 6 0x19b43668013163202ec12d945f29661af421e82790019004e58c825b0d8e52cc35e9367015609e406b80a10019000e02b82310c620dc4387826b000601940349812800703e4135837100060cac0a687030c62040418c831704d6014c1b886d50dae1c3c01080130cee21f44418881107a203c4638393072a559418281f903ae066c2e9817b02ca05b4104885f0bc24e8c0ab8be68027053404f80530816154c2ab85d3035a44eca3b956503a6066c18288c3118a08040b5817110a21f5c14487b1049e06046a6858c80071c0c31880f902020c5c135809f00a60dc419286cf0daa1b5c387866d0fde1fcc3b987f110e22204465880930a255941c983950816174c18281d702f61f7c41280210aa206b403596390006004c2068445086e0eec3268285199e09f467041018e1e225c3f7918281f3027c02983710e1e13cc37a826b23060cb43f985d311026034c2840db8bae03e2046c09d15c90026046809b289a0bd491f80fd00124b9c06d80a1020103ae6378c8d02d234c2000d0bd0001001e0038000813f027c000405380a60002020c0410001026e02e809a818b469c8ee80c503ca072a04dc0bb010a0ab405d80b70236021404d802b2d4a03ac3fe80f30d2a06241fc41398176021209bc0fb067d04c60508146825b0284313412b80860dc45a741298172019a093c3bd06b20a6c2ea40a381460002092c02b24c5007600e8a8e824700840094083937a0dc4041403f8412158404a4029807e00a2090c03f1419003601f800c803f00fc00f400583e6001208ec03f24c9033e0678004823700fcb654119865e001208bc2ff0009045601f81d0821f00fc203410b807e30d2082c03f13a9040e01f89de81ff270c00240fd807e28f207dc03f144d03de01f8a1081eb00fc8f940f3807e5aaa078c03f12ed03be01f8ef881d700fc7d340e9807e2702073c03f1d49039601f904481c700fc89140df807e45aa06ec03f099d036e01f897081b300fc06e40d3807e2a82068c03f1b2d033601f9522819700fcbcb40c9807e5f62063c03f23c9031601f979c817f5ea400240bbadca001205cc03f265102de01f944e816b1b6400240b3a69e0012058c03f271102bead58004815b4fdc00240aba6ee0012054c03f2585029e8778004814b15fc00240a38e620012050c75b0009027e3968004813b1c5c002409b8e2a001204cc03f14e5025e01f8b94812b00fc5bd4093807e2552048c03f16d1023e01f8b6c811700fc53b4089807e2e4a043c03f0455021601f8226810700fc4df4081807e280a03ec03f13f501de01f8b9880e300fc4ff406d807e2e3a02fc03f172d0176353800480b700fc5954059807e0c3a02bc6a90009014e39a8004808b00fc56b4043807e2e32020c733000900ee01f87ea805b0c6c0004023803a2a4a00ac01d14bd004e011801500260014000831b00f201040214019805a0d6a009c03f007600ac2f8804522d601e41ad8019002646048e591c1009a0354640818d0bae09a47758fe51ec640a40b68060802700fc2f8803b06b60064015916b00ae004c0b781771d15004e01f802b22d6157401d801300a5015e01f85f100760d6c00c8001005645ac18d8cbd190a329c0b68012803300fc00c4053800a01e4000831b197a3dd41418fa11f121cb4114800a8027001401f804500f20004015916b0aba0c6c01d80530e5a1a9c35482291df20934005801313c2012e1ad83592d4a0a6432180df0381002e002803f0d521a9c1ad83592d4a47cc18782990c86037c1b9800a808b000418d803b0056016c002800106363e5c0158058802b008c01d8015008a00fc015916b06b2001401f832100f25a942bb80511596409c73a8d291dd209640524045800a00fc00a8321007601e41ac802b22d65a942ae8acb0e2e08a4028805d0026001401f802b22d601e400780450e2e150c6a74013800a1c5c2aa8013075d005601d803f000a0c8403c8359005645ac02b80150095015e01f804f00f20d64015916b2d4a1574028c005047a1c5c0228229001e190c466403b807e17c4015932900ce01e4000805700760c6c063927f00a2017cc1b806d03ee07bc1d785d7286a06f2036c03f00ae000418d802b00f24ca493f80c7306e04642f8806700a2074c8b580af070e0b4c03683af0bb2066c0c780f519e501b601f800500564e24994927f208a5a9413487170aee06b40c9845321e62372033c03f25a9017e002803f00564ca403c927f018e000439a8ae30d4e1aa4396916b208a17c42fb83af03ee09a411481ad1a9d014679894c3194d00ee01f8005005601e48b5932906d617c400083212302014401d855d00ce1cb402f8555035a175c7cf806d1a55017e01f802b00f241140fb8269279a4e240c6805e80cf00fc6618c3b03ee4f3201dc005007e00ac1909329230201e401d80438aee423201dc00500021cd4021806d1f39008e01f8005000200ac01d807700ce01e403e932906423d1c506918100e2008c39a82410085008e011908c80fb01e4020906e80f300fc0158fa680b7016c6854067800a01dc01580672a7e4564353906e80cf01dc0158067009700fc002800124fe4ca40254067807e00ac03380050aee2b8a03bc005007e00ac000836b00ee0c6c03c916b06b200562bb801480f715dc00240159fc639d47748329211a001401f86a9226e))) (q (ReplayFast.packedGroup 6 0xb44f44011945e02a403e400980c60124004800f8186001c2ae8a39005a01e44f4400980c601240178025001e00f400480070aba004c04e8c7900f231d413f8c73005a094c12c8c510452028c63f851300225a943db400f807a00ac003855d013a0064092926d006214246a783208013004c00481e701350026003855d001e00241ac4025802600ac003855d003202b42f385e901fe009406886e315be003e003855d003232340078c78804b00f4003855d00321b6c04d8c8d00ee009204dc03d0056058c8b691ba809302f405a8049009603d4015803b00a20d6c0838320809700ac05980c901d101260158048805f00f4006809d000e157400c814d01360dac0178059017a055c51c8229009502f601580d901d100be04d800702d20534015855d003201e40178c5906522d6c00186db01d500be003809b017a0dac017835a817b05b40a6855d00f202ea04dc00702da0534015855d0032026c06080b12562004c05d40b1818202c401580070aba00644ee802d196e09fc66697910179030601580070aba006401d80cb017b000c688409b800e05b40a6802b0aba006403c809b0162007c07f8049017603cc0f2801313ba06cc08340138056004a05dca39005a33e2058c02b000e157467680130265026e015803b01d203644c940638056001c2ae80190276211c3cf807901be018c04d8047947e00ac003855d0032011c66680e52452000c66e409b807a026c01580070aba006407781df016246a40ac86310632047c135871300061bda031c06318e902c6015807106e227ba031c02b000e157400c8062814f00ac053400780f6001a054c02b002e27aa03ac26b00b5001e00c80751a1a00ac07292291a62000c00c80751a1a00ac958803b166602e4061802d147e001c51c407586d600ac03c835901be335c6438329005600644f980751a62032c00482391665029e00b89f28043008409b403f804200fa00ac0210029006600c8116814700849cf409b80422862049c021163d021e00c80e2810700846ff407f8032437203bc01906e901ae00c928280c300643a7404f803260ca00ec021003900a60108bec804700845f9401b8c460066051800c802f000c13583712b921d5446286f31e9d00460108022801f000c00f40058c8a001427286ca801b030c03c8021002200ac007810301ea00ec02c800d002e02c41ac80510192036415b82e90642035c054802901ee30eca528269013a01ec114807f0425005e00780171546003c015803b00a22dc200bc00f005600ec01691c116e1003602c802b26ce096c08c86bd2382032c05d800c801f005c015800f025e01dc8c080b9005a280200bc021001e04bc008807723020434091802d23ba03b401580b901aa01348e58019005209a407b85f9009d003e190800f06d60d6401e91370036024c00b404fa0623fac77980611ed5005e190800f06d60d6401e91372d4a006c008804f002e3132027c02b0105003e00780110056013c0729229147e0044015804700063fb2027c3212d4a557c00b835880374ef409c802b002203cc0f2809b031a006c06a821d01725134134955f01ee00442eb9187212d006e01580f303ca02ec0434011802204bc015801b0076030c06080bd16ed006e008802b025e01e4b52832106b2037c00d80bb010a2ddc00bc04f002d006e008812f06420d64028802b01be01e4035801b226e029c03d80f11399030e01580de818300ac05c813e817b025401580b90252047419080df00d5025604d802b2a7e0c82049c0c3014d01ae05289cd234e48f4979405180562b2c074404181b6458201bc02b00f201aa00bc07b00a10046008802b002e01e406f803706d60d6414b8093019a0104190927f247a18ac715838f1d7638bc72a832900e9010603c802b005a46048ee810d008203b2049c011006e0dac1ac829700f2005c01580771596036405483210fd201060148209025500de01580df00f200dc03b810301ea00ec07480c90d2e2b2c06c80b102260c847ab899300520104ade80d280ef01dcc1b4037805600dc05c815a802f004405d8093020a00ac03c80e901be01ec14b800f0db6033402f8003002d024e01080950176010c2b08093002200ac03c807b014e037c98f8749234e0b44166825900a10046010803d01c203ec087802b00f2037c00880450176016c0738043049a158417e807b001e02f41d4801e8023038403c802b05fa0c0c5628371018202e405d80071616082400840e181760164729802d005603847a082ad01a5038604d811b23ba2f12060c059018200de01b8e6323ba3d5a060c9e7005a398a055c08f0d7e0222050c18d042a072201cc09d0d5e00e203bc02d198501d6001807901be003c5ad406b81be003a034c021031501960108b3e80af008404a400380061b3c0158b5c8007000c36780768007000c1b18371060651dc1c988090fe221fc1358371065605342e9870f04ba102c03d855280071b3c58c8021013a1b3c0018365064a19b41358a4313622ad45fa87fd00f2037c01e807b004a08a431880572de203fc02485c9179e13d41f08225025e099a02bc5f1041215840608f33002702e400340038d9e2c6400980030d9e19b402b86c9179e082c010900e80af09ac1b883250cda03847ec803b0172037c1b08cc319b600b403a91848027000c11883250d9e) (q (ReplayFast.packedGroup 5 0x401597a5004e0134a5685c90105002e0008087021202fa001c001001a10cc01580130022002c00c801b00061c3c3a988c5119221fc43491f1245a016a00dc00d0016017402f8001001a10cc00c805d005600449168863214e55945ad400b801a01740058a3e8033174c2eb81ad015d004e007803d011200dc00b8012802300f40148037004600ac2f880030e1e006400885d70ea6231443f91f100c9006602b80170029004600091a7042a0314050400980e6000601b8009004628fc004800100bd001601e806d0b92083404c84f5026a06a404b4001805600243828011000200cc00c85d3015a001200cc03d0b5600ac382800701fe171c00f806f004251dc93b8b50800f1c140158005807a2d6c1b88ab3179a4d541d140018056004400680a5000e172400d85e90002012c0028a39026600b4142896c800b172496f916d038d000601e800900221c1401585c901661adc00c85ab00420d8c006801b013e029406380010896028c07f8005161d000600880090056172400c85ab01661adc382821d000200841b1800d0036179c20b802b13522c5c09087fd024e0372010c0a502622d6a00dc0a5003604b4215808c8033029411b81ad00710046004802300123064004805f0022158400c812f026a00ac0088209001a014c034800916b62acc388837100820254094810521cd00660048069002200ac1048561001a027c47981ad16b61c441b891610ba6030c7244013807a308a008ca3f0013002c003800900561c3c001800f29da0044015806500b609341408ac50cea21f44388c891eb2299c0278b34802300ac0078631001a014c38780030c964074437840b01be429c3a985d30aa5003e01e802b16a9002601e80170112005c02b800323e2015443e88711eb2011404780ff009e01fc08880430556022a003c079000e157400c8009147e0024005c0a701010026006809f001e002c06180090be2001c2ae8561007e02ec05b80852d4a0d6c0c48127045206cc01a87fd0041003e00580c3001217c401580070aba006495880b900ce003c01f80ba801f001c2ae801900564ac41b58046801700ac01d802b01d20d6c0068051019201841908235019e002a004c0c3001e001c2ae801900120044006802b0026016401d8105009e28e4049802d0015004e00780070aba0064004801100f201ac0428012801f001c2ae801900120044015800f025203f40858105016e02140618025022a407c00180ea804b002400780070aba006401580c3025200440588c18801f00ac003855d00320024008800d013a030c51c802d0452003c01d800a801f001c2ae80190012003c00840139472) (ReplayFast.packedGroup 3 0x9809d001a0004007807b006e000c005800700220c8491e80b5017e0024048800500e1002601e800d013a0004001807b0012001c0158011064248f405a80ab049201d43ea400d801a10cc000400f801a11140004003800e000c021400b80ae001e01b8003000e002c0158017169d002e00080070056029400684450032002c2e3820d002e005427a89f30056005c00a800f0c62006c09a8340803700ac00b8a6680330004052801b0019001e0008019014a0034003801b888a172405f90e3247a1fea003c001003a0064052800d088a002c2e38007147d00660018c188023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39746 : (runProg 6 (evenMask 217) (s39746,get4 s39746 0) p39746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h56 h63 h64 h76 h84 h90 h93 h94 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,(R Z7683 u52 52),(R u1 Z3 1)⟩,⟨Z770,(R (R Z4834 u76 76) u117 117),Z770,Z770⟩,⟨Z1755,(R (R Z5820 u56 56) u120 120),Z1755,Z1755⟩,⟨(R Z2477 u64 64),Z7047,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7829,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z973 20),Z5006,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1943,Z6757,Z1943,Z1943⟩,⟨Z2644,Z7188,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u20 Z1187 20),(R (R Z5289 u56 56) u120 120),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2117 121),(R Z6843 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7303,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z620 u29 29),Z4624,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1585,(R Z5628 u117 117),Z1585,Z1585⟩,⟨Z2295,Z6934,Z2295,Z2295⟩,⟨Z3372,(R Z7512 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7716 u52 52),(R u65 Z24 65)⟩,⟨Z804,(R Z4876 u76 76),Z804,Z804⟩,⟨(R u100 Z1845 100),(R (R Z5850 u56 56) u120 120),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2500,Z7075,Z2500,Z2500⟩⟩,⟨⟨Z288,Z3859,Z288,Z288⟩,⟨Z1077,Z5036,Z1077,Z1077⟩,⟨Z1973,(R Z6783 u28 28),Z1973,Z1973⟩,⟨Z2665,Z7216,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5435,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2175,Z6869,Z2175,Z2175⟩,⟨Z3071,Z7398,Z3071,Z3071⟩⟩,⟨⟨Z664,(R (R Z4684 u56 56) u120 120),Z664,Z664⟩,⟨Z1640,Z5710,Z1640,Z1640⟩,⟨(R Z2345 u125 125),Z6965,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R Z7559 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R (R Z7739 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z4896 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1861 100),Z6716,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u121 Z2548 121),Z7107,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3881,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1114,Z5215,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z6803,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),(R Z7250 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4356 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1387,Z5481,Z1387,Z1387⟩,⟨(R u107 Z2225 107),Z6889,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u62 Z3191 62),(R Z7442 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z693,Z693⟩,⟨(R u1 Z1672 1),Z5736,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),(R Z6992 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3458,(R Z7589 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R (R Z7766 u28 28) u52 52),Z88⟩,⟨(R Z913 u84 84),Z4958,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1902,Z6739,Z1902,Z1902⟩,⟨Z2605,Z7141,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z329 71),(R Z3999 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6821,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7276 u52 52),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z538 107),Z4528,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5598,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2255,Z6909,Z2255,Z2255⟩,⟨(R (R Z3315 u120 120) u127 127),Z7479,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨(R Z2423 u43 43),Z7024,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3521,Z7622,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z7692 u28 28),(R u1 Z7 1)⟩,⟨Z777,(R Z4851 u76 76),Z777,Z777⟩,⟨Z1763,(R (R Z5829 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2482,(R Z7051 u52 52),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,Z7839,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z5013,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1953,Z6761,Z1953,Z1953⟩,⟨Z2648,Z7193,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z365 71),Z4082,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1210,(R Z5294 u117 117),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6849,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7322 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4637 u56 56) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R Z2319 u61 61),Z6940,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3378,Z7517,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7724,(R u65 Z28 65)⟩,⟨Z808,(R (R (R Z4880 u56 56) u76 76) u120 120),Z808,Z808⟩,⟨(R u100 Z1849 100),(R (R Z5860 u56 56) u120 120),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2504,Z7079,Z2504,Z2504⟩⟩,⟨⟨Z292,Z3863,Z292,Z292⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨Z1977,Z6789,Z1977,Z1977⟩,⟨(R u100 Z2706 100),Z7222,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z428 65),Z4227,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5439 u117 117),Z1358,Z1358⟩,⟨(R Z2185 u122 122),Z6874,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7409 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z674,(R (R Z4700 u56 56) u120 120),Z674,Z674⟩,⟨Z1650,(R (R Z5714 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u62 Z2351 62),(R Z6972 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R Z7566 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3727,(R Z7743 u28 28),(R u1 Z45 1)⟩,⟨Z864,Z4922,Z864,Z864⟩,⟨(R u100 Z1865 100),Z6726,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R Z2581 u52 52),(R Z7118 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3885,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5236,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z6807,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),(R (R Z7255 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4431,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1391 u89 89),Z5488,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u107 Z2232 107),Z6893,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3201 126),(R Z7447 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4745 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3472,(R Z7593 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,Z7778,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z924 20),Z4980,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R Z1921 u117 117),Z6744,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2611 u122 122),(R Z7150 u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4011 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2067 100),Z6828,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z2936 57),Z7283,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z550,(R (R Z4543 u56 56) u120 120),Z550,Z550⟩,⟨(R (R Z1521 u26 26) u29 29),Z5603,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6915 u52 52),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3322,Z7485,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z739 71),(R Z4805 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1739 100),Z5772,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u107 Z2434 107),(R Z7029 u52 52),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R Z7628 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7696 u28 28),(R u1 Z15 1)⟩,⟨Z783,(R (R Z4855 u76 76) u117 117),Z783,Z783⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5835 u56 56) u120 120),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2488,Z7061,Z2488,Z2488⟩⟩,⟨⟨Z247,Z3825,(R Z7848 u52 52),Z247⟩,⟨Z1046,(R Z5017 u117 117),Z1046,Z1046⟩,⟨Z1960,Z6765,Z1960,Z1960⟩,⟨Z2657,(R Z7200 u52 52),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z369 71),Z4099,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5299 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2147,Z6855,Z2147,Z2147⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7353 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z641 93),Z4641,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1620,(R Z5639 u117 117),Z1620,Z1620⟩,⟨Z2325,Z6946,Z2325,Z2325⟩,⟨Z3385,(R (R Z7529 u28 28) u52 52),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R Z7730 u52 52),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R Z4885 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1853 100),(R Z6409 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨Z1101,(R Z5047 u117 117),Z1101,Z1101⟩,⟨(R u7 Z1987 7),Z6793,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2741 u61 61),Z7234,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z444,(R (R Z4244 u56 56) u120 120),Z444,Z444⟩,⟨Z1372,Z5458,Z1372,Z1372⟩,⟨(R u107 Z2216 107),Z6880,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3115,Z7418,Z3115,Z3115⟩⟩,⟨⟨Z678,(R (R (R Z4712 u56 56) u117 117) u120 120),Z678,Z678⟩,⟨(R Z1654 u94 94),Z5727,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2360 62),Z6978,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R Z7753 u28 28),(R u65 Z65 65)⟩,⟨(R Z889 u26 26),Z4930,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1869 100),Z6731,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R Z2586 u52 52),Z7124,(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),Z3915,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z5241,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z6811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2839 63),Z7261,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z499,(R (R Z4458 u56 56) u120 120),Z499,Z499⟩,⟨Z1427,Z5494,Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6897,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u63 Z3231 63),(R (R Z7451 u28 28) u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4749 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),(R Z5748 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2396,(R Z7007 u52 52),Z2396,Z2396⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R Z7792 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,Z4985,Z956,Z956⟩,⟨Z1925,Z6749,Z1925,Z1925⟩,⟨Z2633,Z7159,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z337 7),(R Z4021 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5272,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2080 u120 120),Z6833,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2945 57),Z7289,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,Z4570,Z557,Z557⟩,⟨(R u63 Z1560 63),Z5609,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2271 107),Z6923,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4809 u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z5779 u117 117),Z1744,Z1744⟩,⟨Z2454,Z7038,Z2454,Z2454⟩,⟨Z3575,Z7639,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,Z7701,(R u65 Z20 65)⟩,⟨Z794,(R Z4862 u76 76),Z794,Z794⟩,⟨(R u100 Z1794 100),(R (R Z5844 u56 56) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2493,Z7069,Z2493,Z2493⟩⟩,⟨⟨Z270,Z3837,Z270,Z270⟩,⟨(R u93 Z1054 93),Z5031,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1966,Z6773,Z1966,Z1966⟩,⟨Z2661,Z7206,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z389 1),Z4114,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1251 57),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2160,Z6864,Z2160,Z2160⟩,⟨(R u121 Z3048 121),Z7384,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,(R (R Z4663 u56 56) u120 120),Z653,Z653⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2336,Z6959,Z2336,Z2336⟩,⟨Z3413,Z7535,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R Z7735 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R (R Z4890 u76 76) u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1857 100),Z6529,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2535 121),Z7103,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1106,(R (R Z5054 u56 56) u120 120),Z1106,Z1106⟩,⟨(R u7 Z1995 7),Z6799,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2777 62),Z7244,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z462,Z4326,Z462,Z462⟩,⟨Z1376,Z5466,Z1376,Z1376⟩,⟨(R u107 Z2221 107),Z6885,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3119 u122 122),Z7422,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z683,(R (R Z4724 u56 56) u120 120),Z683,Z683⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u62 Z2367 62),Z6983,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3451,Z7584,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R Z7759 u28 28),(R u65 Z69 65)⟩,⟨(R u90 Z907 90),(R (R Z4934 u56 56) u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1893,Z6735,Z1893,Z1893⟩,⟨Z2596,(R Z7133 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),(R Z3982 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),Z6815,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2848 u56 56),(R Z7270 u52 52),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z518 u43 43),Z4463,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5499 u117 117),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2240 107),Z6901,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7466 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4777 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5763,Z1712,Z1712⟩,⟨(R u63 Z2409 63),Z7018,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3512,(R Z7603 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3783,Z7818,(R Z163 u36 36)⟩,⟨(R Z967 u84 84),Z4989,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,Z6753,Z1931,Z1931⟩,⟨(R Z2638 u52 52),(R Z7168 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4030 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z6838,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),Z7296,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4578 u56 56) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u93 Z1580 93),(R Z5613 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u100 Z2279 100),Z6928,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3352,(R Z7499 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z758,(R Z4828 u76 76),Z758,Z758⟩,⟨(R u100 Z1751 100),(R (R Z5786 u56 56) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,⟨Z3601,(R Z7671 u52 52),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7687 u52 52),(R u1 Z4 1)⟩,⟨Z771,(R (R (R Z4835 u56 56) u76 76) u120 120),Z771,Z771⟩,⟨Z1756,Z5823,Z1756,Z1756⟩,⟨(R Z2478 u64 64),Z7048,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3792,(R Z7830 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z976 20),(R Z5008 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1948,Z6758,Z1948,Z1948⟩,⟨Z2645,Z7189,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z362 71),(R Z4042 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u20 Z1193 20),Z5290,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),(R Z6844 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7304,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,Z4626,Z621,Z621⟩,⟨(R u93 Z1590 93),(R (R Z5629 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2310,Z6935,Z2310,Z2310⟩,⟨Z3373,Z7513,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,Z7719,(R u65 Z25 65)⟩,⟨(R Z805 u76 76),(R Z4877 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1846 100),(R (R Z5854 u56 56) u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2501,Z7076,Z2501,Z2501⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1078,Z5037,Z1078,Z1078⟩,⟨Z1974,Z6784,Z1974,Z1974⟩,⟨Z2694,(R Z7217 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z418 65),Z4221,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5436,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2177,Z6870,Z2177,Z2177⟩,⟨(R (R Z3092 u52 52) u64 64),Z7400,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z665,(R Z4696 u117 117),Z665,Z665⟩,⟨Z1641,Z5711,Z1641,Z1641⟩,⟨(R Z2346 u125 125),Z6967,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,(R Z7562 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R Z7740 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1862 100),Z6718,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R Z2556 u117 117),Z7112,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z312 7),Z3882,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1115,Z5216,Z1115,Z1115⟩,⟨(R u71 Z2012 71),(R Z6804 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),(R Z7252 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4358 u56 56) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1388 u89 89),Z5482,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u107 Z2226 107),Z6890,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z3192 62),(R Z7444 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z696,(R Z4741 u76 76),Z696,Z696⟩,⟨(R u1 Z1674 1),Z5738,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2384 126),(R Z6993 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7590 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z917,Z4959,Z917,Z917⟩,⟨Z1908,Z6741,Z1908,Z1908⟩,⟨(R Z2607 u122 122),(R Z7143 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4006 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5263,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2057 100),Z6822,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7278,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4534,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1515 62),Z5600,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2258,Z6911,Z2258,Z2258⟩,⟨Z3317,Z7480,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z4782 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z5769,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u107 Z2428 107),(R Z7025 u52 52),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,Z7623,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7693 u28 28),(R u1 Z12 1)⟩,⟨Z778,(R Z4852 u76 76),Z778,Z778⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨Z2484,Z7052,Z2484,Z2484⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R Z7842 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z5014,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨Z1954,(R Z6762 u52 52),Z1954,Z1954⟩,⟨Z2649,Z7197,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),Z4090,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5295 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6851,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3020 57),Z7335,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,(R (R Z4638 u56 56) u120 120),Z632,Z632⟩,⟨Z1608,(R Z5634 u117 117),Z1608,Z1608⟩,⟨(R Z2320 u61 61),Z6941,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3380,Z7518,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7725 u52 52),(R u65 Z29 65)⟩,⟨(R Z809 u76 76),(R Z4881 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1850 100),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2505,(R Z7080 u52 52),Z2505,Z2505⟩⟩,⟨⟨Z293,Z3864,Z293,Z293⟩,⟨Z1090,Z5042,Z1090,Z1090⟩,⟨(R u7 Z1981 7),Z6790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7223,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4239 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1362 u28 28),(R (R Z5440 u56 56) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2186 u122 122),Z6875,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3102,Z7412,Z3102,Z3102⟩⟩,⟨⟨Z675,Z4701,Z675,Z675⟩,⟨Z1651,Z5715,Z1651,Z1651⟩,⟨(R u62 Z2354 62),Z6973,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3434,(R Z7568 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R u20 Z868 20),Z4926,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u100 Z1866 100),Z6727,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2582 u52 52),Z7119,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3886,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z6808 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7257,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R Z488 u76 76),Z4438,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1393 u89 89),Z5489,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u107 Z2233 107),Z6894,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3202 126),(R Z7448 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4746 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5743 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),(R Z7000 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3475,(R Z7594 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R Z7780 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z926 20),Z4981,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1922 u117 117),Z6745,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2612 u122 122),Z7153,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z334,(R Z4018 u76 76),Z334,Z334⟩,⟨(R u71 Z1161 71),Z5269,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2069 100),(R Z6829 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2939 57),Z7284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,Z4546,Z551,Z551⟩,⟨Z1553,(R Z5604 u117 117),Z1553,Z1553⟩,⟨(R Z2268 u36 36),Z6919,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3326,(R Z7486 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z740 71),(R Z4806 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1740 100),(R Z5775 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u107 Z2438 107),(R Z7032 u52 52),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3550,(R Z7630 u52 52),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,Z7697,(R u1 Z16 1)⟩,⟨Z784,(R (R (R Z4856 u56 56) u76 76) u120 120),Z784,Z784⟩,⟨(R (R Z1790 u36 36) u43 43),Z5838,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2489,Z7062,Z2489,Z2489⟩⟩,⟨⟨Z267,Z3830,(R Z7849 u52 52),Z267⟩,⟨(R Z1047 u29 29),(R (R Z5018 u56 56) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1962,Z6766,Z1962,Z1962⟩,⟨Z2658,Z7201,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z370 71),Z4102,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5300 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,Z6857,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7356 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4642,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5640 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2330,Z6950,Z2330,Z2330⟩,⟨Z3386,Z7531,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7732 u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1854 100),(R Z6493 u28 28),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u57 Z2512 57),Z7098,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,Z3874,Z297,Z297⟩,⟨Z1102,(R (R Z5048 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u7 Z1990 7),Z6795,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2744 u61 61),(R Z7238 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z447,Z4245,Z447,Z447⟩,⟨Z1373,(R Z5460 u117 117),Z1373,Z1373⟩,⟨(R u107 Z2217 107),(R Z6881 u52 52),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3116,Z7419,Z3116,Z3116⟩⟩,⟨⟨Z679,(R Z4716 u117 117),Z679,Z679⟩,⟨(R Z1655 u94 94),(R Z5728 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u62 Z2362 62),Z6979,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3445,Z7579,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R Z7754 u28 28),(R u65 Z66 65)⟩,⟨(R u90 Z895 90),Z4931,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u100 Z1870 100),Z6732,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2587,(R Z7126 u52 52),Z2587,Z2587⟩⟩,⟨⟨(R u71 Z321 71),Z3935,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨Z2024,Z6812,Z2024,Z2024⟩,⟨(R u63 Z2840 63),(R Z7263 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z514,(R (R Z4459 u56 56) u120 120),Z514,Z514⟩,⟨(R u90 Z1433 90),(R Z5495 u117 117),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u107 Z2237 107),Z6898,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7456,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4771 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),(R (R Z5750 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2401,Z7010,Z2401,Z2401⟩,⟨Z3505,Z7598,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3778,(R Z7794 u52 52),Z141⟩,⟨Z958,Z4986,Z958,Z958⟩,⟨Z1928,Z6750,Z1928,Z1928⟩,⟨(R Z2634 u52 52),(R Z7161 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4022 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z5273 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6834,Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z7290 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z559,(R Z4573 u117 117),Z559,Z559⟩,⟨(R u63 Z1571 63),Z5610,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6925,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3339,Z7494,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R (R Z5780 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2458,Z7039,Z2458,Z2458⟩,⟨Z3577,(R Z7641 u52 52),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7703 u52 52),(R u65 Z21 65)⟩,⟨Z798,(R Z4863 u76 76),Z798,Z798⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5845,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2495,Z7071,Z2495,Z2495⟩⟩,⟨⟨Z271,Z3839,Z271,Z271⟩,⟨(R u93 Z1060 93),(R Z5032 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1969,Z6779,Z1969,Z1969⟩,⟨Z2662,Z7210,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z392 1),Z4195,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1328 90),(R Z5308 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2161,Z6865,Z2161,Z2161⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7390 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z654,Z4666,Z654,Z654⟩,⟨Z1637,(R Z5648 u117 117),Z1637,Z1637⟩,⟨Z2339,(R Z6961 u28 28),Z2339,Z2339⟩,⟨Z3415,(R Z7537 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R Z7736 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1858 100),Z6713,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u121 Z2541 121),Z7104,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3878,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5211,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6800,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2780 62),(R Z7246 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z466 u26 26),Z4330,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1377,Z5468,Z1377,Z1377⟩,⟨(R u107 Z2222 107),Z6886,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3120 u122 122),Z7428,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z685,(R Z4734 u76 76),Z685,Z685⟩,⟨(R u1 Z1663 1),Z5733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2368 62),Z6986,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3452,(R Z7586 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3753,(R (R Z7761 u28 28) u52 52),(R u65 Z70 65)⟩,⟨(R u90 Z908 90),Z4935,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1894,Z6736,Z1894,Z1894⟩,⟨Z2598,Z7137,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z326 71),(R Z3983 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z5258,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6816 u52 52),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7273,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z519 u43 43),Z4514,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5500 u56 56) u120 120),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2241 107),Z6902,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3302 126),Z7469,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4778 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z5764 u117 117),Z1718,Z1718⟩,⟨(R u63 Z2411 63),(R Z7020 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3515,Z7614,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3784,(R Z7821 u52 52),(R u100 Z180 100)⟩,⟨(R Z968 u84 84),Z5002,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,(R Z6754 u28 28),Z1936,Z1936⟩,⟨Z2640,Z7169,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4035 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R Z6839 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4579 u56 56) u120 120),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u93 Z1581 93),(R (R Z5614 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2280,Z6929,Z2280,Z2280⟩,⟨Z3353,Z7500,Z3353,Z3353⟩⟩,⟨⟨Z762,(R Z4831 u76 76),Z762,Z762⟩,⟨(R u100 Z1752 100),Z5817,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2469,(R Z7043 u28 28),Z2469,Z2469⟩,⟨Z3606,Z7674,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7688 u28 28),(R u1 Z5 1)⟩,⟨Z774,(R Z4836 u76 76),Z774,Z774⟩,⟨Z1757,(R Z5824 u117 117),Z1757,Z1757⟩,⟨(R Z2479 u64 64),Z7049,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R Z7832 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z5009 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1951,Z6759,Z1951,Z1951⟩,⟨Z2646,Z7191,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z363 71),Z4062,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1199 20),Z5292,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6845 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7305 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),Z4630,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1591 93),Z5630,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2316 u61 61),(R Z6936 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R Z7721 u52 52),(R u65 Z26 65)⟩,⟨(R Z806 u76 76),(R Z4878 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1847 100),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2502,Z7077,Z2502,Z2502⟩⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,⟨Z1079,(R Z5038 u117 117),Z1079,Z1079⟩,⟨Z1975,Z6786,Z1975,Z1975⟩,⟨(R u100 Z2695 100),Z7219,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z422 65),Z4222,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5437,Z1341,Z1341⟩,⟨Z2180,Z6871,Z2180,Z2180⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7406,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z667,(R (R Z4698 u56 56) u120 120),Z667,Z667⟩,⟨Z1642,Z5712,Z1642,Z1642⟩,⟨(R Z2347 u125 125),(R Z6969 u52 52),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,Z7563,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4899 u76 76) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1863 100),Z6723,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2560,Z7114,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z314 7),Z3883,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,(R (R Z5219 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z6805,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),(R Z7253 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z484,Z4362,Z484,Z484⟩,⟨(R Z1389 u89 89),(R (R Z5485 u56 56) u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u107 Z2228 107),(R Z6891 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3193 62),(R Z7445 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4743 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5739 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),(R Z6995 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,(R Z7591 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,Z7772,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z919 20),Z4960,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1919,Z6742,Z1919,Z1919⟩,⟨(R Z2608 u122 122),Z7146,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4007 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z5264 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,Z6823,Z2058,Z2058⟩,⟨(R (R Z2877 u117 117) u127 127),Z7279,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z547,(R Z4540 u117 117),Z547,Z547⟩,⟨(R u62 Z1516 62),Z5601,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2261,Z6912,Z2261,Z2261⟩,⟨Z3319,(R Z7481 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z733 71),(R Z4800 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u36 36),(R Z5770 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2429,Z7026,Z2429,Z2429⟩,⟨Z3528,Z7624,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R Z7694 u28 28),(R u1 Z13 1)⟩,⟨Z779,(R Z4853 u76 76),Z779,Z779⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R (R Z5832 u56 56) u117 117) u120 120),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2485,Z7055,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3808,(R Z7844 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨Z1956,Z6763,Z1956,Z1956⟩,⟨Z2652,Z7198,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z4097,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),Z5296,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z6852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z7337,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4639 u56 56) u120 120),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1609,(R (R Z5635 u56 56) u120 120),Z1609,Z1609⟩,⟨(R Z2321 u61 61),Z6942,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3382,(R Z7520 u52 52),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z7728 u52 52),(R u65 Z30 65)⟩,⟨(R Z810 u76 76),(R Z4883 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1851 100),(R (R Z5866 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2506,Z7086,Z2506,Z2506⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1098,(R Z5043 u117 117),Z1098,Z1098⟩,⟨(R u7 Z1984 7),(R Z6791 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,Z7224,Z2735,Z2735⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4242 u56 56) u120 120),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),(R Z6876 u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3106,(R Z7413 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z676,(R (R (R Z4710 u56 56) u117 117) u120 120),Z676,Z676⟩,⟨Z1652,Z5725,Z1652,Z1652⟩,⟨(R u62 Z2356 62),Z6974,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3437,Z7571,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3732,(R Z7750 u28 28),(R u65 Z63 65)⟩,⟨(R u20 Z877 20),Z4927,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u100 Z1867 100),(R Z6729 u52 52),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2584 u52 52),Z7122,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3895 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z5239,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z6809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2825,Z7258,Z2825,Z2825⟩⟩,⟨⟨Z493,Z4443,Z493,Z493⟩,⟨(R u90 Z1421 90),(R Z5490 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u107 Z2234 107),Z6895,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3207 126),(R Z7449 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4747 u76 76) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5744 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z7003,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R (R Z7595 u28 28) u52 52),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3764,Z7787,(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,Z4983,Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z6746 u52 52),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2613,(R Z7156 u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R Z4019 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z5270,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z6830,Z2071,Z2071⟩,⟨(R u57 Z2940 57),(R Z7285 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,Z4558,Z553,Z553⟩,⟨Z1558,(R (R Z5605 u56 56) u120 120),Z1558,Z1558⟩,⟨(R u107 Z2269 107),Z6920,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3327,(R Z7488 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),(R Z4807 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1741 100),(R (R Z5776 u56 56) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u107 Z2440 107),Z7033,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3572,(R Z7632 u52 52),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,Z7698,(R u1 Z18 1)⟩,⟨Z787,(R Z4857 u76 76),Z787,Z787⟩,⟨(R Z1791 u43 43),(R (R Z5840 u56 56) u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2490,Z7063,Z2490,Z2490⟩⟩,⟨⟨Z268,Z3833,(R Z7851 u52 52),Z268⟩,⟨Z1050,Z5029,Z1050,Z1050⟩,⟨Z1963,Z6767,Z1963,Z1963⟩,⟨Z2659,Z7202,Z2659,Z2659⟩⟩,⟨⟨Z386,(R (R Z4110 u56 56) u120 120),Z386,Z386⟩,⟨(R (R Z1234 u84 84) u120 120),Z5301,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2157,Z6858,Z2157,Z2157⟩,⟨(R u121 Z3046 121),(R (R Z7360 u28 28) u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z647,(R Z4659 u117 117),Z647,Z647⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5643 u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2332,Z6953,Z2332,Z2332⟩,⟨Z3388,Z7532,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R Z7733 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z823 1),(R Z4887 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1855 100),Z6509,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2515 57),Z7101,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z298,Z3875,Z298,Z298⟩,⟨Z1103,(R (R (R Z5051 u56 56) u117 117) u120 120),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6796 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2745 u61 61),Z7239,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z453,Z4247,Z453,Z453⟩,⟨Z1374,(R (R Z5461 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u107 Z2219 107),(R Z6883 u52 52),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3117,Z7420,Z3117,Z3117⟩⟩,⟨⟨Z680,(R (R Z4722 u56 56) u120 120),Z680,Z680⟩,⟨(R Z1656 u94 94),(R (R Z5729 u56 56) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u62 Z2364 62),(R Z6980 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3446,Z7581,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R (R Z7757 u28 28) u52 52),(R u65 Z67 65)⟩,⟨Z897,Z4932,Z897,Z897⟩,⟨Z1871,Z6733,Z1871,Z1871⟩,⟨Z2589,Z7127,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z322 71),Z3967,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z6813,Z2030,Z2030⟩,⟨(R u63 Z2842 63),Z7266,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4460 u56 56) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5496 u56 56) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2238 107),(R Z6899 u52 52),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7457,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4773 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2403,Z7016,Z2403,Z2403⟩,⟨Z3509,Z7600,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3780,Z7807,(R u20 Z155 20)⟩,⟨(R Z964 u84 84),(R Z4987 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,Z6751,Z1929,Z1929⟩,⟨(R Z2635 u52 52),Z7163,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4024 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),(R Z7292 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,(R Z4575 u117 117),Z561,Z561⟩,⟨(R u63 Z1572 63),Z5611,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u107 Z2274 107),Z6926,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3341,Z7496,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z749 71),(R Z4811 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1749 100),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2459,Z7040,Z2459,Z2459⟩,⟨Z3579,(R (R Z7650 u28 28) u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,Z7712,(R u65 Z22 65)⟩,⟨Z799,(R (R Z4864 u76 76) u117 117),Z799,Z799⟩,⟨(R u100 Z1797 100),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2498,(R Z7072 u28 28),Z2498,Z2498⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R Z1072 u117 117),(R (R Z5033 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1971,Z6780,Z1971,Z1971⟩,⟨Z2663,Z7211,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z4209,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z5310 u56 56) u120 120),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2162,Z6866,Z2162,Z2162⟩,⟨(R u121 Z3059 121),(R Z7393 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z657,(R (R Z4682 u56 56) u120 120),Z657,Z657⟩,⟨Z1638,(R (R Z5650 u56 56) u120 120),Z1638,Z1638⟩,⟨(R Z2342 u125 125),Z6962,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3420,Z7557,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R Z7737 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z4894 u76 76) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),Z6714,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2542 121),(R Z7105 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3879,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1109,Z5212,Z1109,Z1109⟩,⟨(R u7 Z1997 7),Z6801,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2781 62),(R Z7248 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4331,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1384,(R Z5469 u117 117),Z1384,Z1384⟩,⟨(R u107 Z2223 107),Z6887,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R Z3121 u122 122),Z7439,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z689,(R Z4736 u76 76),Z689,Z689⟩,⟨(R u1 Z1666 1),(R Z5734 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2377 126),Z6987,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3455,Z7587,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R (R Z7764 u28 28) u52 52),(R u65 Z71 65)⟩,⟨Z909,Z4955,Z909,Z909⟩,⟨Z1898,Z6737,Z1898,Z1898⟩,⟨Z2599,Z7138,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z327 71),(R Z3990 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),Z6817,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7274,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z532 107),Z4524,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,⟨(R u126 Z3303 126),(R Z7472 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4779 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,(R (R Z5765 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u63 Z2415 63),Z7022,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3517,Z7615,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3786,(R Z7825 u52 52),(R (R Z188 u76 76) u84 84)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨Z1937,Z6755,Z1937,Z1937⟩,⟨Z2642,(R Z7172 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4036 u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,Z5287,Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6840 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),Z7300,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4582,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1582 93),Z5626,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u100 Z2282 100),Z6931,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3355,Z7503,Z3355,Z3355⟩⟩,⟨⟨Z765,(R Z4832 u76 76),Z765,Z765⟩,⟨(R u100 Z1753 100),Z5818,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2472,Z7044,Z2472,Z2472⟩,⟨Z3609,Z7675,Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z7689 u28 28),(R u1 Z6 1)⟩,⟨Z776,(R Z4849 u76 76),Z776,Z776⟩,⟨Z1758,(R (R Z5825 u56 56) u120 120),Z1758,Z1758⟩,⟨(R Z2480 u64 64),Z7050,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R Z7838 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5010,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z1952,Z6760,Z1952,Z1952⟩,⟨Z2647,(R Z7192 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z364 71),Z4079,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1206 u56 56),Z5293,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6846 u28 28) u52 52),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3018,Z7306,Z3018,Z3018⟩⟩,⟨⟨(R u93 Z628 93),(R Z4634 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1604 u127 127),Z5632,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2318 u61 61),Z6939,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3376,Z7516,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,Z7723,(R u65 Z27 65)⟩,⟨(R Z807 u76 76),(R (R Z4879 u76 76) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1848 100),(R Z5858 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2503,Z7078,Z2503,Z2503⟩⟩,⟨⟨Z291,Z3862,Z291,Z291⟩,⟨Z1082,(R (R Z5039 u56 56) u120 120),Z1082,Z1082⟩,⟨Z1976,Z6788,Z1976,Z1976⟩,⟨(R u100 Z2700 100),Z7220,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z424 65),Z4223,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5438,Z1352,Z1352⟩,⟨(R Z2183 u122 122),Z6873,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7407,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z673,(R (R Z4699 u56 56) u120 120),Z673,Z673⟩,⟨Z1649,(R Z5713 u117 117),Z1649,Z1649⟩,⟨Z2348,Z6970,Z2348,Z2348⟩,⟨Z3428,(R Z7564 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R Z7742 u28 28),(R u1 Z44 1)⟩,⟨(R Z859 u89 89),(R (R (R Z4901 u56 56) u76 76) u120 120),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1864 100),Z6725,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2579,(R Z7116 u52 52),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z315 7),Z3884,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5220,Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z6806,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),(R Z7254 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4429,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1390 u89 89),Z5486,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u107 Z2230 107),Z6892,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7446 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4744 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),(R Z6996 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,(R Z7592 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R Z7774 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z922 20),(R (R Z4963 u56 56) u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1920 u117 117),Z6743,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2610 u122 122),Z7147,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4010 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2061 100),Z6825,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z2935 57),(R Z7281 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z548,(R (R Z4542 u56 56) u120 120),Z548,Z548⟩,⟨(R u62 Z1520 62),Z5602,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6913,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3321,(R Z7484 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z736 71),(R Z4802 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1736 u36 36),(R (R Z5771 u56 56) u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u107 Z2432 107),Z7027,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z7625 u52 52),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R (R Z7695 u28 28) u52 52),(R u1 Z14 1)⟩,⟨Z780,(R Z4854 u76 76),Z780,Z780⟩,⟨(R Z1788 u36 36),(R Z5833 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2487,Z7056,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3823,(R Z7846 u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1044 u29 29),Z5016,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1957,Z6764,Z1957,Z1957⟩,⟨Z2655,Z7199,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z4098,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5298,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,(R Z6854 u52 52),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7339,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4640 u56 56) u120 120),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1614,Z5638,Z1614,Z1614⟩,⟨Z2323,(R Z6944 u52 52),Z2323,Z2323⟩,⟨Z3384,(R Z7522 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,Z7729,(R u65 Z31 65)⟩,⟨Z811,(R Z4884 u76 76),Z811,Z811⟩,⟨(R u100 Z1852 100),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2507,Z7096,Z2507,Z2507⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1100,(R (R Z5044 u56 56) u120 120),Z1100,Z1100⟩,⟨(R u7 Z1986 7),Z6792,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2740 u61 61),(R Z7225 u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z440,(R (R Z4243 u56 56) u120 120),Z440,Z440⟩,⟨(R Z1366 u28 28),Z5457,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2188 u122 122),(R Z6879 u52 52),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3107,Z7416,Z3107,Z3107⟩⟩,⟨⟨Z677,(R (R (R Z4711 u56 56) u117 117) u120 120),Z677,Z677⟩,⟨(R Z1653 u94 94),Z5726,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2358 62),Z6976,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3441,Z7572,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R (R Z7752 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R u20 Z880 20),Z4929,(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u100 Z1868 100),Z6730,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2585,Z7123,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5240,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z6810,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z2836 63),Z7260,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z496,Z4448,Z496,Z496⟩,⟨(R u90 Z1424 90),(R (R Z5491 u56 56) u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2235 107),Z6896,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7450 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z705,(R (R (R Z4748 u56 56) u76 76) u120 120),Z705,Z705⟩,⟨(R u65 Z1700 65),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z7005,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R Z7789 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4984,Z954,Z954⟩,⟨Z1924,Z6747,Z1924,Z1924⟩,⟨Z2632,Z7158,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4020 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z5271,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2074 100),Z6832,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2941 57),(R Z7288 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z555,Z4566,Z555,Z555⟩,⟨Z1559,Z5606,Z1559,Z1559⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6922 u28 28),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3328,(R Z7491 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R Z4808 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5777,Z1743,Z1743⟩,⟨(R Z2451 u127 127),(R Z7036 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3574,Z7634,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z7700,(R u65 Z19 65)⟩,⟨Z788,(R Z4860 u76 76),Z788,Z788⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z5843 u117 117),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2491,Z7064,Z2491,Z2491⟩⟩,⟨⟨Z269,Z3835,(R Z7852 u52 52),Z269⟩,⟨(R u93 Z1051 93),Z5030,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1965,Z6768,Z1965,Z1965⟩,⟨Z2660,Z7204,Z2660,Z2660⟩⟩,⟨⟨Z387,(R (R Z4111 u56 56) u120 120),Z387,Z387⟩,⟨(R u57 Z1250 57),(R (R Z5304 u56 56) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2159,Z6863,Z2159,Z2159⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7371,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z652,(R (R Z4662 u56 56) u120 120),Z652,Z652⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5644 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2334,(R Z6957 u52 52),Z2334,Z2334⟩,⟨Z3390,Z7534,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7734 u28 28),Z35⟩,⟨(R u1 Z825 1),(R Z4889 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1856 100),Z6521,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u57 Z2518 57),Z7102,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z302 7),Z3876,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1105,(R Z5052 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z6797,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2772,Z7243,Z2772,Z2772⟩⟩,⟨⟨(R Z461 u26 26),Z4248,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1375,Z5465,Z1375,Z1375⟩,⟨(R u107 Z2220 107),Z6884,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R Z3118 u122 122),(R Z7421 u52 52),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z682,(R (R Z4723 u56 56) u120 120),Z682,Z682⟩,⟨(R Z1658 u94 94),Z5730,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u62 Z2365 62),(R Z6982 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3449,Z7583,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7758 u28 28),(R u65 Z68 65)⟩,⟨(R u90 Z899 90),(R Z4933 u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1879,Z6734,Z1879,Z1879⟩,⟨Z2590,(R Z7128 u28 28),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z324 71),(R Z3974 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2045,Z6814,Z2045,Z2045⟩,⟨(R u63 Z2843 63),Z7267,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z517 u43 43),Z4461,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u93 Z1487 93),Z5497,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2239 107),Z6900,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7459 u52 52),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4774 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5762,Z1706,Z1706⟩,⟨(R u63 Z2404 63),Z7017,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3510,Z7601,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3782,(R Z7817 u52 52),(R u20 Z158 20)⟩,⟨(R Z966 u84 84),(R (R Z4988 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,Z6752,Z1930,Z1930⟩,⟨(R Z2637 u52 52),(R Z7165 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4026 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5275,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R Z6837 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7294,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z564,(R Z4576 u117 117),Z564,Z564⟩,⟨(R Z1574 u29 29),Z5612,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6927,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3351,Z7497,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z751 71),(R Z4827 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),(R Z5784 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2461,Z7041,Z2461,Z2461⟩,⟨Z3598,Z7661,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,Z7713,(R u65 Z23 65)⟩,⟨Z800,(R (R (R Z4865 u56 56) u76 76) u120 120),Z800,Z800⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5848 u117 117),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2499,Z7074,Z2499,Z2499⟩⟩,⟨⟨Z287,Z3858,Z287,Z287⟩,⟨Z1076,Z5034,Z1076,Z1076⟩,⟨Z1972,Z6782,Z1972,Z1972⟩,⟨Z2664,Z7212,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z402 1),Z4211,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5432,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2171,Z6868,Z2171,Z2171⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7395 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z663,(R (R Z4683 u56 56) u120 120),Z663,Z663⟩,⟨Z1639,Z5709,Z1639,Z1639⟩,⟨(R Z2344 u125 125),Z6963,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7558,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R Z7738 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1860 100),Z6715,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u121 Z2547 121),Z7106,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3880,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1112,Z5214,Z1112,Z1112⟩,⟨(R u71 Z2007 71),Z6802,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),(R Z7249 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z473,Z4338,Z473,Z473⟩,⟨Z1386,(R (R Z5470 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u107 Z2224 107),Z6888,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R Z3123 u122 122),Z7440,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z691,(R Z4738 u76 76),Z691,Z691⟩,⟨(R u1 Z1668 1),(R (R Z5735 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2380 126),(R Z6990 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3756,(R Z7765 u28 28),Z87⟩,⟨(R u90 Z910 90),Z4956,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1899,(R Z6738 u28 28),Z1899,Z1899⟩,⟨Z2602,Z7140,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z328 71),(R Z3991 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6818,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7275,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u107 Z535 107),Z4527,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5506 u56 56) u120 120),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2254,Z6908,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R Z7477 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4780 u76 76) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5766,Z1729,Z1729⟩,⟨(R u63 Z2417 63),Z7023,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3519,(R Z7621 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z194,Z3787,(R Z7828 u52 52),Z194⟩,⟨(R u20 Z971 20),Z5005,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1942,Z6756,Z1942,Z1942⟩,⟨Z2643,(R Z7186 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1183 20),(R Z5288 u117 117),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2115 121),(R Z6841 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7302,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z599,Z4623,Z599,Z599⟩,⟨Z1584,Z5627,Z1584,Z1584⟩,⟨(R u100 Z2285 100),Z6933,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3359,(R Z7510 u52 52),Z3359,Z3359⟩⟩,⟨⟨Z768,(R Z4833 u76 76),Z768,Z768⟩,⟨(R u100 Z1754 100),(R Z5819 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2475 u64 64),Z7046,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,(R Z7680 u52 52),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39746 ok39746)
