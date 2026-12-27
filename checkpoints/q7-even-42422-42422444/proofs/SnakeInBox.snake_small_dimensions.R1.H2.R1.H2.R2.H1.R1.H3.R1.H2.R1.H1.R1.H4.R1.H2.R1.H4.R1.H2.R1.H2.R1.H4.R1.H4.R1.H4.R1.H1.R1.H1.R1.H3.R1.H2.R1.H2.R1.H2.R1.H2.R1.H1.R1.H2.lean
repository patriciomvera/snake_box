import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s25449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328481304) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 864793388808405050) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 8191210135125922136086) (lf 55531042086981) (lf 55531042086981)) (lf 15973761194)) (node (node (lf 13758734477) (lf 981886982677020730) (lf 13758734477) (lf 13758734477)) (node (lf 3288719403) (lf 119860458373196) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 936849888971980842) (lf 7449862223) (lf 7449862223)) (lf 25233924214)) (node (node (lf 117110136283283) (lf 864793387331960856) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 765696601867108360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1558297154224209946) (lf 3195157)) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (node (lf 35738356211759) (lf 6272640659568023879692) (lf 35738356211759) (lf 35738356211759)) (lf 141302345375905) (lf 3424585))) (node (node (node (lf 1335435) (lf 837764092583575563) (lf 1335435) (lf 1335435)) (node (lf 15503515811) (lf 119859250413626) (lf 15503515811) (lf 15503515811)) (node (lf 15503843523) (lf 8191120065332397817882) (lf 15503843523) (lf 15503843523)) (lf 16040911023)) (node (node (lf 1695883) (lf 1026932871938015243) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 9372062998708729348180) (lf 16040452267) (lf 16040452267)) (node (lf 12396644407632502292496) (lf 8560172060188781084734) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1720444884563640414)) (node (node (lf 100066162565266) (lf 14227767320) (lf 100066162565266) (lf 100066162565266)) (node (lf 135802505322663) (lf 107764488110088) (lf 135802505322663) (lf 135802505322663)) (lf 1810651) (lf 3244321)) (node (node (lf 1318945) (lf 1026919677798449204) (lf 1318945) (lf 1318945)) (node (lf 140200686117023) (lf 7453340366678639755276) (lf 140200686117023) (lf 140200686117023)) (lf 7047258211) (lf 3359063))) (node (node (node (lf 11074117765) (lf 837768490630152203) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230564) (lf 9371954901322555981888) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175256455500821782538) (lf 855785095008075808) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 2023651)) (node (node (lf 10805715085) (lf 1008926169741606919) (lf 10805715085) (lf 10805715085)) (node (lf 12953460881) (lf 139652607492186) (lf 12953460881) (lf 12953460881)) (lf 14698586323) (lf 17249018049)) (node (node (lf 14698143899) (lf 17046683672) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 5534689831825006821388) (lf 16711688377) (lf 16711688377)) (lf 69825364418639) (lf 3211569)) (node (node (lf 1008911880453079184) (lf 7527109351664846848054) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028256) (lf 7674584206371291693076) (lf 175926223028256) (lf 175926223028256)) (lf 1099005867796758692) (lf 3391845))) (node (node (node (lf 352267) (lf 837769590141796363) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 14630469704) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 7010555471708161441828) (lf 114912724082885) (lf 114912724082885)) (lf 8523800679)) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 134702523793446) (lf 1482805) (lf 1482805)) (lf 52232641470487) (lf 3178761)) (node (node (lf 12684894357) (lf 112161729380396) (lf 12684894357) (lf 12684894357)) (node (lf 846779546229620890) (lf 6272568601973985820684) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332689952801) (lf 3440955)) (node (node (lf 1351717) (lf 9371864823832450269238) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 8560226080294565445652) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1908841) (lf 3408249)))) (node (node (node (node (lf 548869) (lf 116553869885451) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 12482838586) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 6272613645666841002010) (lf 117111747289283) (lf 117111747289283)) (lf 827469)) (node (node (lf 647185) (lf 1116994971498381370) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 9371972922318135263308) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1044936280431722544) (lf 16040730831) (lf 16040730831)) (lf 16712130793)) (node (node (lf 117110136283269) (lf 12885426200) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 936833390257324040) (lf 101717107957927) (lf 101717107957927)) (lf 122610245066955) (lf 3227927)) (node (node (lf 6375596055) (lf 7084369478396991160372) (lf 6375596055) (lf 6375596055)) (node (lf 69823216672815) (lf 828755799320117260) (lf 69823216672815) (lf 69823216672815)) (lf 6778806339) (lf 3244363))) (node (node (node (lf 1597603) (lf 918828891312324652) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 9371972912422530613306) (lf 127005875298467) (lf 127005875298467)) (node (lf 1884366) (lf 936849887898239002) (lf 1884366) (lf 1884366)) (lf 1144045712428351662)) (node (node (lf 927837191354318986) (lf 1144026463994478603) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1450033) (lf 15033172054) (lf 1450033) (lf 1450033)) (node (lf 123159329751244) (lf 7674755369545411149892) (lf 123159329751244) (lf 123159329751244)) (lf 141304358887615)) (node (node (lf 18143619751945) (lf 704536) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 127555697704968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3227941)) (node (node (lf 53330676293657) (lf 112162266251316) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551866527) (lf 8781559983183671934988) (lf 140200551866527) (lf 140200551866527)) (lf 7047258181) (lf 3539287))) (node (node (node (lf 13221798021) (lf 918833285130780683) (lf 13221798021) (lf 13221798021)) (node (lf 127555698294948) (lf 139650862661696) (lf 127555698294948) (lf 127555698294948)) (node (lf 13758980291) (lf 999900283084193824) (lf 13758980291) (lf 13758980291)) (lf 1859763)) (node (node (lf 14027071633) (lf 14630871130) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (lf 14698569875) (lf 3219847)) (node (node (lf 120409073901723) (lf 8043600165833586163756) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629418) (lf 6124985642184786214924) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 123710025195679) (lf 3391797)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 7453250299084138692628) (lf 106115691389105) (lf 106115691389105)) (lf 108203214782563847118798886) (lf 3309929))) (node (node (node (lf 1400971) (lf 981884780365135883) (lf 1400971) (lf 1400971)) (node (lf 3020251173) (lf 1035953265466703944) (lf 3020251173) (lf 3020251173)) (node (lf 121509793800333) (lf 828759099599880230) (lf 121509793800333) (lf 121509793800333)) (lf 7986798647)) (node (node (lf 12013756563) (lf 17046683659) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 765688905285599240) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 16711950549) (lf 3293449)) (node (node (lf 12684796045) (lf 116559775957036) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 6272586616372495335436) (lf 12685107373) (lf 12685107373)) (lf 123710025212113) (lf 3244351)) (node (node (lf 55528894275589) (lf 981884780365398070) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713411) (lf 7010483406417541988374) (lf 13624713411) (lf 13624713411)) (lf 66527500738633) (lf 3506553)))) (node (node (node (node (lf 286731) (lf 196619) (lf 286731) (lf 286731)) (node (lf 56628540203047) (lf 112162668904506) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 7453223280784909303834) (lf 117111747289221) (lf 117111747289221)) (lf 69826438291535)) (node (node (lf 647215) (lf 105558888153099) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 1035944469373567060) (lf 7449468967) (lf 7449468967)) (node (lf 1827023) (lf 936856486981271620) (lf 1827023) (lf 1827023)) (lf 16712016057)) (node (node (lf 47832447000599) (lf 119852807815192) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505339063) (lf 936836688792256520) (lf 135802505339063) (lf 135802505339063)) (lf 999920078253867210) (lf 3490073)) (node (node (lf 12819112095) (lf 7527109350565335220276) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405495) (lf 8781415867995595816972) (lf 106115691405495) (lf 106115691405495)) (lf 15369789635) (lf 3211601))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 1409359877) (lf 1409359877)) (node (lf 15637733541) (lf 8412634137495366893632) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 7674728324857902694426) (lf 57729259970569) (lf 57729259970569)) (lf 811091)) (node (node (lf 3288473613) (lf 14227767303) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 16643981398) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 123159329734800) (lf 8560226109981379395658) (lf 123159329734800) (lf 123159329734800)) (lf 1153061708850118878)) (node (node (lf 50031738740763) (lf 1035947767908483096) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115288719541) (lf 999903577189629960) (lf 106115288719541) (lf 106115288719541)) (lf 53332690034775) (lf 3260711)) (node (node (lf 87046201075363972919787536) (lf 12080300084) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751548590) (lf 8559964871516177481748) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 13134550210374361710628) (lf 3490139))) (node (node (node (lf 40133852274697) (lf 981883680853491723) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520702000933650442) (lf 14227767368) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 8191291205416773091360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007269)) (node (node (lf 1543675923) (lf 1026943869671735392) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 136354877866086) (lf 12148170915) (lf 12148170915)) (lf 186922681647124) (lf 3293443)) (node (node (lf 10805797005) (lf 7527109346167288709164) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559979) (lf 7010429357724455305228) (lf 105016045559979) (lf 105016045559979)) (lf 140202699612319) (lf 3522869)) (node (node (lf 12013838499) (lf 8412580088802280210486) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744801) (lf 882806691967041556) (lf 141300197744801) (lf 141300197744801)) (lf 131407277777063) (lf 3482023))) (node (node (node (lf 9887797105876965343236) (lf 12214255627) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 16643981384) (lf 97318390292621) (lf 97318390292621)) (node (lf 990904631520952460) (lf 936849888703545382) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712130743)) (node (node (lf 29138736029715) (lf 1026915279751708696) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002857885867424759972) (lf 936830091722391560) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2031828) (lf 3244301)) (node (node (lf 990895282853200012) (lf 8265123224305089069100) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1581245) (lf 7453178237092054122508) (lf 1581245) (lf 1581245)) (lf 141302345490641) (lf 3375425)) (node (node (lf 15369281699) (lf 8412724203990356328502) (lf 15369281699) (lf 15369281699)) (node (lf 1728707) (lf 6493992586751244533782) (lf 1728707) (lf 1728707)) (lf 16712016103) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 981886979388653626) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 954875284410613892) (lf 828755800259641370) (lf 954875284410613892) (lf 954875284410613892)) (lf 13503584176538181550126)) (node (node (lf 1433745) (lf 589835) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 936859785516154954) (lf 53331750395977) (lf 53331750395977)) (lf 1810621)) (node (node (lf 100066162565266) (lf 1026932871938015256) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642841255) (lf 792723697592205320) (lf 105015642841255) (lf 105015642841255)) (lf 999919527894007962) (lf 3277083)) (node (node (lf 14966579355) (lf 7527136372163099492404) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 909828289194442764) (lf 106115691372719) (lf 106115691372719)) (lf 15504007331) (lf 3391829))) (node (node (node (lf 4630618117) (lf 1026915282369413164) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 12885606464) (lf 12416589989) (lf 12416589989)) (node (lf 1477237857751474184) (lf 8560199061995336056858) (lf 1477237857751474184) (lf 1477237857751474184)) (lf 2023669)) (node (node (lf 5435957257) (lf 123151745466379) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 125358956118106) (lf 12953460911) (lf 12953460911)) (lf 5704933443) (lf 17249067257)) (node (node (lf 10404369013426501148682) (lf 1144037459110920216) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136902151184567) (lf 936859778536783880) (lf 136902151184567) (lf 136902151184567)) (lf 69825498701903) (lf 3195179)) (node (node (lf 12953329809) (lf 9371972909123995729972) (lf 12953329809) (lf 12953329809)) (node (lf 9371806279240076607646) (lf 7674566191972782178324) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1099005867797004484) (lf 3408225))) (node (node (node (lf 9740205143287027277830) (lf 12080021515) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550774955) (lf 704584) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 828755800930730020) (lf 44535388921869) (lf 44535388921869)) (lf 8523817079)) (node (node (lf 5570224147) (lf 15301640199) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 1103463281961631756) (lf 12282388627) (lf 12282388627)) (lf 14295916693) (lf 3449251)) (node (node (lf 12684845205) (lf 105564659515436) (lf 12684845205) (lf 12684845205)) (node (lf 102816351084699) (lf 8191020978444014092300) (lf 102816351084699) (lf 102816351084699)) (lf 9371954918371161129118) (lf 3473719)) (node (node (lf 15235080355) (lf 1144014369366540342) (lf 15235080355) (lf 15235080355)) (node (lf 141300197630113) (lf 7674701299961603538964) (lf 141300197630113) (lf 141300197630113)) (lf 16577847527) (lf 3506547))) (node (node (node (lf 112711552868493) (lf 954865381221548043) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123788) (lf 981896874993303628) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6376005711) (lf 7010555475006696325162) (lf 6376005711) (lf 6376005711)) (lf 1144050661371723958)) (node (node (lf 10182836929063844724740) (lf 837769590141796376) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 855766396733407240) (lf 1499191) (lf 1499191)) (lf 52232909905947) (lf 3244303)) (node (node (lf 2214846491) (lf 123156845821996) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 6272631652368769122316) (lf 1564735) (lf 1564735)) (lf 123709890896033) (lf 3522881)) (node (node (lf 12148121765) (lf 9371972910223507357750) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 882806692101259286) (lf 1613893) (lf 1613893)) (lf 16040878251) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 100059182202891) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 8265006138411358617658) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 8560145016600784257046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15973564586)) (node (node (lf 7527046280383705464964) (lf 1026922976333217803) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 123158993305676) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 999900283755282474) (lf 14027448523) (lf 14027448523)) (lf 25233924200)) (node (node (lf 12147925125) (lf 12482723864) (lf 12147925125) (lf 12147925125)) (node (lf 11437512780695877238806) (lf 101165404733448) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1558295504352788506) (lf 3227925)) (node (node (lf 4228112411) (lf 136350985551916) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956087) (lf 828753600296828940) (lf 69823350956087) (lf 69823350956087)) (lf 9445746397716005126304) (lf 3457353))) (node (node (node (lf 1597579) (lf 837764098019508268) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 123157785346106) (lf 12282355879) (lf 12282355879)) (node (lf 1687746) (lf 7453277323980437848090) (lf 1687746) (lf 1687746)) (lf 17114718415)) (node (node (lf 1433759) (lf 1026932874555457612) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 1026940568519524438) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 8191291221909447508030) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1720444884563640382)) (node (node (lf 18143619768341) (lf 119852807929880) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322647) (lf 111063023042568) (lf 135802505322647) (lf 135802505322647)) (lf 15101305045) (lf 3277089)) (node (node (lf 35736342749209) (lf 12080185396) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911309487) (lf 7453367388276404027404) (lf 105015911309487) (lf 105015911309487)) (lf 57731139264549) (lf 3408215))) (node (node (node (lf 13221601413) (lf 837768496066019380) (lf 13221601413) (lf 13221601413)) (node (lf 127555161342116) (lf 125357211287616) (lf 127555161342116) (lf 127555161342116)) (node (lf 120410416455883) (lf 882806692772347936) (lf 120410416455883) (lf 120410416455883)) (lf 2023635)) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 125359358771296) (lf 864788446912544912) (lf 864788446912544912)) (lf 14295916739) (lf 17248821441)) (node (node (lf 12550627475) (lf 7527082324569524437036) (lf 12550627475) (lf 12550627475)) (node (lf 1116998273120780468) (lf 5682263784414951669772) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 105784551419033653416149022) (lf 3244337)) (node (node (lf 1335331) (lf 837769592020877366) (lf 1335331) (lf 1335331)) (node (lf 175926222913568) (lf 828753600833699860) (lf 175926222913568) (lf 175926222913568)) (lf 1892455) (lf 3359079))) (node (node (node (lf 614411) (lf 837769595577647158) (lf 614411) (lf 614411)) (node (lf 26941055131685) (lf 1144034160575987784) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 1044936279626416164) (lf 114912724082829) (lf 114912724082829)) (lf 8523800663)) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 134705745166440) (lf 29140480991253) (lf 29140480991253)) (lf 1540295950055694418) (lf 3211529)) (node (node (lf 14832378005) (lf 9150503889449974857772) (lf 14832378005) (lf 14832378005)) (node (lf 855786745484361882) (lf 6493929530858903093260) (lf 855786745484361882) (lf 855786745484361882)) (lf 193520556818512) (lf 3506491)) (node (node (lf 55528894275619) (lf 8043735279319965663286) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033730115) (lf 8781587009179482718228) (lf 5033730115) (lf 5033730115)) (lf 66527500755045) (lf 3424633)))) (node (node (node (node (lf 286727) (lf 119852807421959) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 7822338323837052616762) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 7453205266386399789082) (lf 125907840311491) (lf 125907840311491)) (lf 827437)) (node (node (lf 253963) (lf 1144016568389681163) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 126457528238156) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 882809992917844030) (lf 1695947) (lf 1695947)) (lf 16712130745)) (node (node (lf 954862087049461892) (lf 1144019866924613656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 1044919782924828680) (lf 101717107957911) (lf 101717107957911)) (lf 122610245066907) (lf 3277079)) (node (node (lf 6375858207) (lf 100067638165556) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672799) (lf 7010528436916257636364) (lf 69823216672799) (lf 69823216672799)) (lf 6913024067) (lf 3260747))) (node (node (node (lf 873787397950750852) (lf 954857684640038923) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1035927981531652258) (lf 136351925076026) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15436726466) (lf 1044936278955327514) (lf 15436726466) (lf 15436726466)) (lf 974947)) (node (node (lf 1187857) (lf 116554004594699) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 15301640278) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912791199888) (lf 8560199085085080240196) (lf 114912791199888) (lf 114912791199888)) (lf 141304358756543)) (node (node (lf 1261025489527685140) (lf 139646433148952) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076626847213796245654) (lf 130854232637448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1810645) (lf 3162407)) (node (node (lf 53330676293649) (lf 116560312827956) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833775) (lf 828744804740546580) (lf 140200551833775) (lf 140200551833775)) (lf 7047258149) (lf 3359067))) (node (node (node (lf 73735) (lf 918833289358835764) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 9372062987713613070400) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1044936279357980704) (lf 14698520779) (lf 14698520779)) (lf 1728691)) (node (node (lf 14027202705) (lf 1117012563684425818) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 981901281160872082) (lf 3227907)) (node (node (lf 120409073868947) (lf 8412535047308448284716) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629402) (lf 6272559594774731063308) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 140202833862863) (lf 3424565)) (node (node (lf 3422871587) (lf 7527136373262611120182) (lf 3422871587) (lf 3422871587)) (node (lf 106115691389089) (lf 7674611227969055965204) (lf 106115691389089) (lf 106115691389089)) (lf 13208400238713586335782) (lf 3285391))) (node (node (node (lf 1663115) (lf 1008906378532012043) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 15301640264) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989769924) (lf 855785095410728998) (lf 990906280989769924) (lf 990906280989769924)) (lf 7986667575)) (node (node (lf 14161240211) (lf 918828887084204056) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 792710503452475400) (lf 169328347742228) (lf 169328347742228)) (lf 16644833492) (lf 3326217)) (node (node (lf 846764701211852940) (lf 9371900847131911159852) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1548475) (lf 6493947545257412608012) (lf 1548475) (lf 1548475)) (lf 15101321425) (lf 3277119)) (node (node (lf 10773348923200854310916) (lf 12214517814) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 7674566193072293806102) (lf 14161584323) (lf 14161584323)) (lf 1621361843598311496) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 1138712) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 9371864826031473524794) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311429) (lf 6272640667264605274138) (lf 125907840311429) (lf 125907840311429)) (lf 69826438291503)) (node (node (lf 81605370723245044590002182) (lf 1026926274868150283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 14227783764) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 999906881764573252) (lf 1958095) (lf 1958095)) (lf 9445854497302812360888)) (node (node (lf 84022336846697872777953286) (lf 125351037042712) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107859607) (lf 999887084514967560) (lf 101717107859607) (lf 101717107859607)) (lf 999920078253867162) (lf 3162395)) (node (node (lf 14966595743) (lf 8412553066105004310580) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405487) (lf 7010555458514021908492) (lf 106115691405487) (lf 106115691405487)) (lf 15369789603) (lf 3244369))) (node (node (node (lf 2483101701) (lf 1008900880973791243) (lf 2483101701) (lf 2483101701)) (node (lf 12416589991) (lf 112163071557696) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 8560172040397571784730) (lf 57729796874249) (lf 57729796874249)) (lf 811059)) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 17046683734) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728595) (lf 8560289163674697580624) (lf 1728595) (lf 1728595)) (lf 1153061708850118846)) (node (node (lf 50031738707987) (lf 14630469656) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 1044939574134423560) (lf 12416639157) (lf 12416639157)) (lf 53332690034767) (lf 3309863)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (node (lf 9371810785588751548574) (lf 7453178241490100633620) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 128108474425541) (lf 3539291))) (node (node (node (lf 9739988966106397196292) (lf 981883684142137396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745468587) (lf 1144030862041055304) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 6272640672762163413028) (lf 1679437) (lf 1679437)) (lf 2007253)) (node (node (lf 1812111379) (lf 15033171979) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 139653412798566) (lf 12148170899) (lf 12148170899)) (lf 1531270608053633044) (lf 3318163)) (node (node (lf 12684894363) (lf 8412553061706957799468) (lf 12684894363) (lf 12684894363)) (node (lf 105015911276715) (lf 7231790286609372577804) (lf 105015911276715) (lf 105015911276715)) (lf 1144037465621479630) (lf 3359031)) (node (node (lf 15235063971) (lf 105565330604086) (lf 15235063971) (lf 15235063971)) (node (lf 106115557105825) (lf 936849887495585812) (lf 106115557105825) (lf 106115557105825)) (lf 16577798375) (lf 3359091))) (node (node (node (lf 81000834017446539126980612) (lf 12214951990) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 17046683720) (lf 103915460059301) (lf 103915460059301)) (node (lf 990906280989720716) (lf 999900283486847014) (lf 990906280989720716) (lf 990906280989720716)) (lf 17114783975)) (node (node (lf 46732801122323) (lf 11543085080) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 999880487445102600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2031840) (lf 3260685)) (node (node (lf 990895282450497676) (lf 119858310889516) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685058221) (lf 8191048000041778364428) (lf 12685058221) (lf 12685058221)) (lf 123710025113761) (lf 3408193)) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 828753600967917590) (lf 1859779) (lf 1859779)) (lf 16712016101) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 810742500255236140) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1026922976333447226) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 7010528444612839030810) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13503584176538181550126)) (node (node (lf 1695889) (lf 1138760) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 53331750363153) (lf 999913478834339920) (lf 53331750363153) (lf 53331750363153)) (lf 140753864720572)) (node (node (lf 10604437650) (lf 13690830872) (lf 10604437650) (lf 10604437650)) (node (lf 105015642841239) (lf 101166210138120) (lf 105015642841239) (lf 105015642841239)) (lf 15101305051) (lf 3326235)) (node (node (lf 12819095703) (lf 8412580087702768582708) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 936849886958714892) (lf 106115691372703) (lf 106115691372703)) (lf 1859779) (lf 3424597))) (node (node (node (lf 2483200005) (lf 11543085063) (lf 2483200005) (lf 2483200005)) (node (lf 15637880997) (lf 1144019866924793920) (lf 15637880997) (lf 15637880997)) (node (lf 1663051) (lf 8560226083593100328986) (lf 1663051) (lf 1663051)) (lf 2007267)) (node (node (lf 3288604689) (lf 125351037157387) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9371972930014716657754) (lf 12953460909) (lf 12953460909)) (lf 6107619411) (lf 17249067233)) (node (node (lf 85232590957989897410068490) (lf 15301640216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 1044946171204288520) (lf 16711622839) (lf 16711622839)) (lf 69825498701855) (lf 3309867)) (node (node (lf 15100813457) (lf 126455917625396) (lf 15100813457) (lf 15100813457)) (node (lf 1581121) (lf 8560009907512451268628) (lf 1581121) (lf 1581121)) (lf 1099005867797004452) (lf 3440993))) (node (node (node (lf 1138699) (lf 12080734260) (lf 1138699) (lf 1138699)) (node (lf 12550791339) (lf 139646433149000) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 7010528450110397169700) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495)) (node (node (lf 10134659219) (lf 15301640203) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 1103509462121775126) (lf 12550824099) (lf 12550824099)) (lf 117112149942421) (lf 3514795)) (node (node (lf 12684845197) (lf 9150449846254446313516) (lf 12684845197) (lf 12684845197)) (node (lf 855787295844221098) (lf 8559955859918876213260) (lf 855787295844221098) (lf 855787295844221098)) (lf 1144037465621381278) (lf 3522871)) (node (node (lf 12013887651) (lf 918834385313693750) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545776) (lf 7674728321559367811092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040911015) (lf 3539315))) (node (node (node (lf 11610988677) (lf 954865384912748602) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 1008918473160179788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747535) (lf 7453277332776530870314) (lf 7449747535) (lf 7449747535)) (lf 2039929)) (node (node (lf 10182981044251920580612) (lf 864791188308672536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638307581975) (lf 936831191234035720) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3260687)) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244535) (lf 7010501415318493364236) (lf 35738356244535) (lf 35738356244535)) (lf 17248821457) (lf 3547567)) (node (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 936849887629803542) (lf 46734412161093) (lf 46734412161093)) (lf 16040681643) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 102263909990424) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 8412580091001303466042) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 8191291199919214952470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15168258218)) (node (node (lf 139271) (lf 12482723851) (lf 139271) (lf 139271)) (node (lf 4228259887) (lf 125358016593996) (lf 4228259887) (lf 4228259887)) (node (lf 1712335) (lf 1044936280029069354) (lf 1712335) (lf 1712335)) (lf 141303956300009)) (node (node (lf 14295408773) (lf 1144016568389681176) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503480342) (lf 882790193923571720) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12765570287405265141786) (lf 3162391)) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 7453232280287582666764) (lf 34638576148527) (lf 34638576148527)) (lf 1859683) (lf 3162443))) (node (node (node (lf 1335443) (lf 864785690750451723) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 9371954898024021098554) (lf 15503581351) (lf 15503581351)) (node (lf 15436726466) (lf 882806692369694746) (lf 15436726466) (lf 15436726466)) (lf 17114718383)) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 14630469718) (lf 16040452263) (lf 16040452263)) (node (lf 123709085573325) (lf 8560226103384309628990) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563509310)) (node (node (lf 13745439023113) (lf 123151745466392) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 114361557975048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305037) (lf 3178789)) (node (node (lf 53330676293663) (lf 918833285802065972) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309471) (lf 8191264172823892541452) (lf 105015911309471) (lf 105015911309471)) (lf 6778806341) (lf 3424599))) (node (node (node (lf 11074183301) (lf 864790088797028363) (lf 11074183301) (lf 11074183301)) (node (lf 127555698213028) (lf 9371972915721065496640) (lf 127555698213028) (lf 127555698213028)) (node (lf 13893214411) (lf 909828290536620064) (lf 13893214411) (lf 13893214411)) (lf 2023603)) (node (node (lf 14026940557) (lf 1026940568519524363) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 9371972933313251541088) (lf 1466419) (lf 1466419)) (lf 14295916691) (lf 1157564758855778496)) (node (node (lf 14698111123) (lf 98967589650476) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 5903624713299868942348) (lf 1531963) (lf 1531963)) (lf 123710025195727) (lf 3309873)) (node (node (lf 2617548835) (lf 8264979114614571089974) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421873) (lf 7674593213570546450452) (lf 106115691421873) (lf 106115691421873)) (lf 61029942616103) (lf 3457383))) (node (node (node (lf 1155211) (lf 918834384642424843) (lf 1155211) (lf 1155211)) (node (lf 26941055131661) (lf 15033172040) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 6494019617145101828134) (lf 112713566560397) (lf 112713566560397)) (lf 8523800631)) (node (node (lf 12013723795) (lf 16643981323) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 666609712007053320) (lf 169328347856932) (lf 169328347856932)) (lf 12618104422856248672278) (lf 3227913)) (node (node (lf 12684894349) (lf 9371864818334892130348) (lf 12684894349) (lf 12684894349)) (node (lf 12953559227) (lf 7453160222693544607756) (lf 12953559227) (lf 12953559227)) (lf 193520556818464) (lf 3522875)) (node (node (lf 29140078338053) (lf 116560447045686) (lf 29140078338053) (lf 29140078338053)) (node (lf 5570601027) (lf 6272586621870053474326) (lf 5570601027) (lf 5570601027)) (lf 57731273498697) (lf 3449251)))) (node (node (node (node (lf 548871) (lf 119852807421963) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 918836584336949306) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 6272631660065350516762) (lf 125908377182403) (lf 125908377182403)) (lf 630829)) (node (node (lf 385035) (lf 918839882200645643) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 136353133035596) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 909831590682116158) (lf 14966972619) (lf 14966972619)) (lf 17249018089)) (node (node (lf 1237015) (lf 112155286896664) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 101165807435784) (lf 105015777091751) (lf 105015777091751)) (lf 122610245001371) (lf 3293463)) (node (node (lf 10805829787) (lf 9371765743541136310324) (lf 10805829787) (lf 10805829787)) (node (lf 96114251527134608588390430) (lf 7453250294686092181516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 15504023779) (lf 3342667))) (node (node (node (lf 1089541) (lf 954857688331354156) (lf 1089541) (lf 1089541)) (node (lf 11879637157) (lf 12885491776) (lf 11879637157) (lf 11879637157)) (node (lf 57729796874309) (lf 7453340374375221149722) (lf 57729796874309) (lf 57729796874309)) (lf 974931)) (node (node (lf 1140957193) (lf 981901273039798283) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 1144039658134208598) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 8191291225207982391364) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 140204310388927)) (node (node (lf 1261025489527685128) (lf 1008926169741606936) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 882809985133166600) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810637) (lf 3211559)) (node (node (lf 10625612834976808763408) (lf 1026919677798563892) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200551833759) (lf 7010438369321756573716) (lf 140200551833759) (lf 140200551833759)) (lf 57731139018789) (lf 3391835))) (node (node (node (lf 188423) (lf 954862082686615563) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 1026932871938015304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 8191210140623480274976) (lf 14698537163) (lf 14698537163)) (lf 1108019663920054450)) (node (node (lf 936845490254913676) (lf 1144034160575987723) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12282405043) (lf 136354743648356) (lf 12282405043) (lf 12282405043)) (lf 1744981) (lf 3260675)) (node (node (lf 8043618172539877081226) (lf 100067101294636) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414164371814563866) (lf 6493920523659648335884) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 140202833862815) (lf 3473717)) (node (node (lf 11208532131) (lf 864791189785149494) (lf 11208532131) (lf 11208532131)) (node (lf 106115691323553) (lf 7674638249566820237332) (lf 106115691323553) (lf 106115691323553)) (lf 15638257891) (lf 3309935))) (node (node (node (lf 1155085) (lf 1026920777309929483) (lf 1155085) (lf 1155085)) (node (lf 3288703013) (lf 1117018059967332424) (lf 3288703013) (lf 3288703013)) (node (lf 936861435992506508) (lf 882806693175001126) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114800375)) (node (node (lf 7748434236364146507923) (lf 981879282806915096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 909804095508938760) (lf 101716973740181) (lf 101716973740181)) (lf 1835220) (lf 3178765)) (node (node (lf 990879889287708812) (lf 981879282807259180) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953559221) (lf 828747003226963980) (lf 12953559221) (lf 12953559221)) (lf 17248821471) (lf 3326271)) (node (node (lf 11611185315) (lf 1144014369366655030) (lf 11611185315) (lf 11611185315)) (node (lf 15235326147) (lf 8560009908611962896406) (lf 15235326147) (lf 15235326147)) (lf 136904835916005) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348770959384) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 116560715481146) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182341) (lf 828753601236353050) (lf 125908377182341) (lf 125908377182341)) (lf 1648378493358686254)) (node (node (lf 1187979) (lf 12885426187) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1044942878038360132) (lf 16040845519) (lf 16040845519)) (lf 2105565)) (node (node (lf 84023517438318590189256710) (lf 589848) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802102669479) (lf 1044923081459761160) (lf 135802102669479) (lf 135802102669479)) (lf 999920078253801626) (lf 3195163)) (node (node (lf 10671579287) (lf 102266661453876) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405471) (lf 7453277316283856453644) (lf 106115691405471) (lf 106115691405471)) (lf 1892579) (lf 3342673))) (node (node (node (lf 4630585349) (lf 1008900883859898412) (lf 4630585349) (lf 4630585349)) (node (lf 15637815463) (lf 9371864829330008408128) (lf 15637815463) (lf 15637815463)) (node (lf 1477237857751474244) (lf 7674755346455666966554) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 679987)) (node (node (lf 2214731785) (lf 1117009265149542484) (lf 2214731785) (lf 2214731785)) (node (lf 11879702701) (lf 8412724223781565628506) (lf 11879702701) (lf 11879702701)) (lf 5839167571) (lf 1153061708849987774)) (node (node (lf 10404224882845061103626) (lf 1144034160575987736) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297269) (lf 909834881834975240) (lf 136901614297269) (lf 136901614297269)) (lf 69825498701915) (lf 3326247)) (node (node (lf 15100813471) (lf 123157382692916) (lf 15100813471) (lf 15100813471)) (node (lf 9371810785588751483038) (lf 7674539170375017906196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 125909316706469) (lf 3277151))) (node (node (node (lf 79791760533807327459983364) (lf 1026919677798285323) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102815948431523) (lf 119852807929928) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 828753601907441700) (lf 44535388921925) (lf 44535388921925)) (lf 2007221)) (node (node (lf 5570207763) (lf 1117015860944044043) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 139654620758136) (lf 12550856883) (lf 12550856883)) (lf 186922681532436) (lf 3326211)) (node (node (lf 14832378011) (lf 102266124582956) (lf 14832378011) (lf 14832378011)) (node (lf 105015911276699) (lf 7453151215494289850380) (lf 105015911276699) (lf 105015911276699)) (lf 1008928926708908190) (lf 3408183)) (node (node (lf 11476983971) (lf 1026920777310076982) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 999900282278887444) (lf 106115288670369) (lf 106115288670369)) (lf 15638257831) (lf 3391859))) (node (node (node (lf 11611021453) (lf 1116992772475125814) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 116561923440716) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1044936279760633894) (lf 1695823) (lf 1695823)) (lf 17114783927)) (node (node (lf 29138736029701) (lf 1026919677798285336) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857884217955877012) (lf 1044916484389896200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16644833492) (lf 3162383)) (node (node (lf 990895282853150860) (lf 9371927868729675431980) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548469) (lf 8781343810401557757964) (lf 1548469) (lf 1548469)) (lf 15101305041) (lf 3440961)) (node (node (lf 125905692565667) (lf 9371954895824997842998) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 6494019608349008805910) (lf 14161633475) (lf 14161633475)) (lf 136355080093924) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 819749693805658123) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 12482953274) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276495052932) (lf 7453250302382673575962) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114718439)) (node (node (lf 1302667) (lf 954875276826345483) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (node (lf 101553310987325458780586000) (lf 1044949475108126800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2089087)) (node (node (lf 12215050386) (lf 981901273039798296) (lf 12215050386) (lf 12215050386)) (node (lf 100617327796375) (lf 792726996127137800) (lf 100617327796375) (lf 100617327796375)) (lf 14832853205) (lf 3178785)) (node (node (lf 14966579351) (lf 105565196386356) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117047) (lf 999900281742016524) (lf 140200686117047) (lf 140200686117047)) (lf 1859747) (lf 3490133))) (node (node (node (lf 4630683653) (lf 11543085067) (lf 4630683653) (lf 4630683653)) (node (lf 15637881009) (lf 119859653066816) (lf 15637881009) (lf 15637881009)) (node (lf 99739700883462732043010058) (lf 828753601639006240) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007251)) (node (node (lf 5436088337) (lf 704523) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 126458467762266) (lf 11879686289) (lf 11879686289)) (lf 5839151171) (lf 17249067201)) (node (node (lf 10671579283) (lf 15435874328) (lf 10671579283) (lf 10671579283)) (node (lf 12953526453) (lf 999913472794427400) (lf 12953526453) (lf 12953526453)) (lf 52232909938767) (lf 3326251)) (node (node (lf 15101075617) (lf 136351522422836) (lf 15101075617) (lf 15101075617)) (node (lf 35738356162593) (lf 6272631656766815633428) (lf 35738356162593) (lf 35738356162593)) (lf 9003056068993060733092) (lf 3490145))) (node (node (node (lf 106507) (lf 1116991672963498036) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 1008926169741606984) (lf 12550758563) (lf 12550758563)) (node (lf 5436448837) (lf 7453250307880231714852) (lf 5436448837) (lf 5436448837)) (lf 8121147479)) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1103509462792863776) (lf 12550824083) (lf 12550824083)) (lf 14295802005) (lf 3547567)) (node (node (lf 14832328845) (lf 11543314476) (lf 14832328845) (lf 14832328845)) (node (lf 855787295844221082) (lf 8781316788803793485836) (lf 855787295844221082) (lf 855787295844221082)) (lf 1144036915530023070) (lf 3359035)) (node (node (lf 15235113123) (lf 8412634131997808754742) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545760) (lf 7674755343157132083220) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16577781927) (lf 3252619))) (node (node (node (lf 13758472325) (lf 102260353220619) (lf 13758472325) (lf 13758472325)) (node (lf 846773498580074636) (lf 13690912844) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989323) (lf 8781442906086034505770) (lf 6375989323) (lf 6375989323)) (lf 206716307161192)) (node (node (lf 12147925139) (lf 12214255640) (lf 12147925139) (lf 12147925139)) (node (lf 11437260579116744491030) (lf 999881586956746760) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1558297154224275530) (lf 3293455)) (node (node (lf 4228128799) (lf 9150611975841031946284) (lf 4228128799) (lf 4228128799)) (node (lf 35738356244527) (lf 7453223273088327909388) (lf 35738356244527) (lf 35738356244527)) (lf 15101206689) (lf 3195205)) (node (node (lf 15369347237) (lf 139650191573046) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 999900282413105174) (lf 55530505183301) (lf 55530505183301)) (lf 15235375275) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 112155286503435) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 105565599039546) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 8560226081394077073430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 130857051963562)) (node (node (lf 385041) (lf 12483387450) (lf 385041) (lf 385041)) (node (lf 7449485359) (lf 9150611993433217990732) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 909828291610361904) (lf 14966989007) (lf 14966989007)) (lf 141303956299961)) (node (node (lf 14295670933) (lf 1008911876090232856) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091763) (lf 909811792090447880) (lf 105015777091763) (lf 105015777091763)) (lf 121510733373595) (lf 3211543)) (node (node (lf 4228112407) (lf 6863008549512073887796) (lf 4228112407) (lf 4228112407)) (node (lf 69823216705591) (lf 6494019602851450667020) (lf 69823216705591) (lf 69823216705591)) (lf 6913040483) (lf 3195211))) (node (node (node (lf 1597587) (lf 918828887084204043) (lf 1597587) (lf 1597587)) (node (lf 15503646887) (lf 125356808634426) (lf 15503646887) (lf 15503646887)) (node (lf 1884354) (lf 909828290133966874) (lf 1884354) (lf 1884354)) (lf 140203773452495)) (node (node (lf 1695919) (lf 13691347020) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 1026943867054456918) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 8560289153779092930622) (lf 123709085556881) (lf 123709085556881)) (lf 141304358887647)) (node (node (lf 18143619768329) (lf 126450683002904) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653869361651925158) (lf 122058139484168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 3195173)) (node (node (lf 35736342700049) (lf 8043699249423435006004) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551866551) (lf 8560199054298754662412) (lf 140200551866551) (lf 140200551866551)) (lf 6778806309) (lf 3490135))) (node (node (node (lf 13221666949) (lf 98960878764043) (lf 13221666949) (lf 13221666949)) (node (lf 127555698294950) (lf 136352327729216) (lf 127555698294950) (lf 127555698294950)) (node (lf 120410282221763) (lf 936849888300892192) (lf 120410282221763) (lf 120410282221763)) (lf 1859795)) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 136354475212896) (lf 3691421747) (lf 3691421747)) (lf 14698569923) (lf 3162371)) (node (node (lf 14698373275) (lf 7527091331768779194412) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 6051198665889813790732) (lf 34638576050203) (lf 34638576050203)) (lf 140202833862875) (lf 3375413)) (node (node (lf 2885984291) (lf 8412553067204515938358) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421857) (lf 6494019607249497178132) (lf 106115691421857) (lf 106115691421857)) (lf 61029808365607) (lf 3539303))) (node (node (node (lf 1269899) (lf 954863182198259723) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1144037459110920264) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 828755801064947750) (lf 114912724033677) (lf 114912724033677)) (lf 7986798679)) (node (node (lf 14161207443) (lf 16644137080) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 738667307118723080) (lf 169328347856916) (lf 169328347856916)) (lf 1540295949585891350) (lf 3260681)) (node (node (lf 14832377997) (lf 8043735273822407524396) (lf 14832377997) (lf 14832377997)) (node (lf 12685107381) (lf 6051225687487578062860) (lf 12685107381) (lf 12685107381)) (lf 193520556703776) (lf 3211583)) (node (node (lf 55528894341157) (lf 9150539923744552026166) (lf 55528894341157) (lf 55528894341157)) (node (lf 1614019) (lf 828750302432985110) (lf 1614019) (lf 1614019)) (lf 66527500755017) (lf 3473785)))) (node (node (node (node (lf 155659) (lf 123151744958475) (lf 155659) (lf 155659)) (node (lf 56628540137507) (lf 8412634134196832010298) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377247941) (lf 6493992588950267789338) (lf 125908377247941) (lf 125908377247941)) (lf 1957999)) (node (node (lf 647199) (lf 954868679756480523) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 139651667968076) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 909834889216999492) (lf 16040714443) (lf 16040714443)) (lf 17249018041)) (node (node (lf 30238650343447) (lf 116553870278680) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091735) (lf 855771894291628040) (lf 105015777091735) (lf 105015777091735)) (lf 120410684874907) (lf 3408153)) (node (node (lf 10805829783) (lf 7084387492795500675124) (lf 10805829783) (lf 10805829783)) (node (lf 96114251522628260181950494) (lf 8560054939110678544396) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1876195) (lf 3178833))) (node (node (node (lf 872488965) (lf 981879282806915083) (lf 872488965) (lf 872488965)) (node (lf 12416508069) (lf 918839882871832640) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 7674701303260138422298) (lf 44535120437257) (lf 44535120437257)) (lf 974899)) (node (node (lf 2214731789) (lf 1026937269984591883) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 15435874390) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123159329751184) (lf 8560289157077627813956) (lf 123159329751184) (lf 123159329751184)) (lf 140203773386943)) (node (node (lf 1269787) (lf 1026940568519524376) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 936853181466918920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826911) (lf 3227943)) (node (node (lf 10625756950164884619280) (lf 1035926877187522612) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7084410014100092207262) (lf 7674521155976508391444) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6778560549) (lf 3440987))) (node (node (node (lf 319495) (lf 98961818288139) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 13690830920) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 8560145022098342395936) (lf 14698504387) (lf 14698504387)) (lf 2040053)) (node (node (lf 1204243) (lf 1026943867054456843) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 139653278580836) (lf 12550840499) (lf 12550840499)) (lf 186922681647172) (lf 3285391)) (node (node (lf 10805797013) (lf 9150404810258172526636) (lf 10805797013) (lf 10805797013)) (node (lf 1414162721943142426) (lf 828743704692031500) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 140202699612367) (lf 3506485)) (node (node (lf 11476967587) (lf 8265006136212335362102) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744817) (lf 855785094202769428) (lf 141300197744817) (lf 141300197744817)) (lf 16040927463) (lf 3342703))) (node (node (node (lf 9887652990688889487364) (lf 1026920779927552054) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 15435874376) (lf 97318390292645) (lf 97318390292645)) (node (lf 990906280989769868) (lf 909828290939273254) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712130791)) (node (node (lf 1220629) (lf 1008900880973791256) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 101165002031112) (lf 101716973625493) (lf 101716973625493)) (lf 16644833492) (lf 3195149)) (node (node (lf 990895282853200020) (lf 1026915279752052780) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559213) (lf 7010456379322219577356) (lf 12953559213) (lf 12953559213)) (lf 15101321377) (lf 3350935)) (node (node (lf 12148056227) (lf 119858981978166) (lf 12148056227) (lf 12148056227)) (node (lf 1663171) (lf 6272631657866327261206) (lf 1663171) (lf 1663171)) (lf 15638257893) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 139646432641035) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 9371900854828492554298) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026937276964839618) (lf 6494019610548032061466) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1648386740299874350)) (node (node (lf 1302673) (lf 589831) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1071964475802632260) (lf 1712209) (lf 1712209)) (lf 2105533)) (node (node (lf 84023517546408279781031942) (lf 954875276826345496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 765702099425329160) (lf 135802102669463) (lf 135802102669463)) (lf 990912328639266970) (lf 3244315)) (node (node (lf 12819095707) (lf 9371783757939645825076) (lf 12819095707) (lf 12819095707)) (node (lf 140200686117051) (lf 882806691430170636) (lf 140200686117051) (lf 140200686117051)) (lf 15504007363) (lf 3375445))) (node (node (node (lf 1409392645) (lf 1026915279751708683) (lf 1409392645) (lf 1409392645)) (node (lf 15637880999) (lf 116561118134336) (lf 15637880999) (lf 15637880999)) (node (lf 1477237857281671176) (lf 8191264180520473935898) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1666396739890462770)) (node (node (lf 3288473609) (lf 119852807929867) (lf 3288473609) (lf 3288473609)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (lf 6107603027) (lf 1153061708313116862)) (node (node (lf 10404368998033136959498) (lf 15033171992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 999906875724562440) (lf 12953526455) (lf 12953526455)) (lf 69825498701911) (lf 3162411)) (node (node (lf 123708011454623) (lf 125356405981236) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588483047582) (lf 828750302298767380) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 128108474179749) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 12080021511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234467) (lf 123151745466440) (lf 11611234467) (lf 11611234467)) (node (lf 5436448843) (lf 6494019616045590200356) (lf 5436448843) (lf 5436448843)) (lf 2023543)) (node (node (lf 1812127763) (lf 1144037459110920203) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 134705744510984) (lf 12282388643) (lf 12282388643)) (lf 14295916741) (lf 3350935)) (node (node (lf 10403094669) (lf 7527136367765052981292) (lf 10403094669) (lf 10403094669)) (node (lf 105015911211163) (lf 7674512144379207122956) (lf 105015911211163) (lf 105015911211163)) (lf 1144037465621479582) (lf 3424567)) (node (node (lf 12013854883) (lf 12214403126) (lf 12013854883) (lf 12013854883)) (node (lf 141300197695649) (lf 1044936278552674324) (lf 141300197695649) (lf 141300197695649)) (lf 15504007335) (lf 3424627))) (node (node (node (lf 13758505101) (lf 918836583665713163) (lf 13758505101) (lf 13758505101)) (node (lf 846773498580123812) (lf 9371900864724097204300) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465227) (lf 1071957877524906022) (lf 5436465227) (lf 5436465227)) (lf 16577781943)) (node (node (lf 46732801155093) (lf 12080021528) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 101165136265224) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1794139) (lf 3211535)) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 1548461) (lf 7453205258689818394636) (lf 1548461) (lf 1548461)) (lf 15101304993) (lf 3506497)) (node (node (lf 125906229436579) (lf 125356540198966) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 855785094336987158) (lf 15235375299) (lf 15235375299)) (lf 16040878283) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 819749699509993516) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 1144016568389910586) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839556) (lf 7674611231267590848538) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911055)) (node (node (lf 1433739) (lf 981896874993221643) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 139652204838996) (lf 12819226795) (lf 12819226795)) (node (lf 12396576851988690042896) (lf 7674728344649111994430) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 69826438225983)) (node (node (lf 12215107735) (lf 1026937269984591896) (lf 12215107735) (lf 12215107735)) (node (lf 105015642742935) (lf 104465953177608) (lf 105015642742935) (lf 105015642742935)) (lf 14832853197) (lf 3211553)) (node (node (lf 14966841503) (lf 9371810779537410097204) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117039) (lf 1044936278015803404) (lf 140200686117039) (lf 140200686117039)) (lf 1876069) (lf 3539285))) (node (node (node (lf 10000375941) (lf 819754091852234763) (lf 10000375941) (lf 10000375941)) (node (lf 101166882275492) (lf 123158187999296) (lf 101166882275492) (lf 101166882275492)) (node (lf 12175202411205714526218) (lf 828755800662294560) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007219)) (node (node (lf 5436219409) (lf 139646433148939) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 136354072559706) (lf 106114751766673) (lf 106114751766673)) (lf 6107586627) (lf 17249018081)) (node (node (lf 12550660251) (lf 16643981336) (lf 12550660251) (lf 12550660251)) (node (lf 16711622837) (lf 1044957166320730120) (lf 16711622837) (lf 16711622837)) (lf 69825364451415) (lf 3178801)) (node (node (lf 123708011454609) (lf 139650057355316) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 6493992585651732906004) (lf 175926223028272) (lf 175926223028272)) (lf 1099004218327990436) (lf 3514795))) (node (node (node (lf 221195) (lf 1144013269854748683) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1026940568519524424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388872717) (lf 8781415881189735350308) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447)) (node (node (lf 12013707411) (lf 1144039658134208523) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 1103509463061299236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 9003002017000365523092) (lf 3383707)) (node (node (lf 10805747853) (lf 918828887755554860) (lf 10805747853) (lf 10805747853)) (node (lf 855787295844155546) (lf 6051207673089068548108) (lf 855787295844155546) (lf 855787295844155546)) (lf 1843297) (lf 3391803)) (node (node (lf 8338730055520019054755) (lf 112162400469046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933595480224) (lf 8191291198819703324692) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9076870068535266394278) (lf 3375481))) (node (node (node (lf 112711552835717) (lf 981886979388424203) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433647) (lf 1144026463994560588) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 909828291207708714) (lf 7449731147) (lf 7449731147)) (lf 206716307161192)) (node (node (lf 14295408787) (lf 1144014369366392856) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578662) (lf 1044917583901540360) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1558297154224275482) (lf 3326223)) (node (node (lf 6375612447) (lf 9371972904725949218860) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956091) (lf 8781388846397831544844) (lf 69823350956091) (lf 69823350956091)) (lf 17248821409) (lf 3342661)) (node (node (lf 12148056197) (lf 7527136375461634375738) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 1044936278686892054) (lf 55531042054213) (lf 55531042054213)) (lf 15973761226) (lf 94560952975371))))))
set_option maxRecDepth 524288 in
private def p25449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a41394573819215ca228c06b08a1020e03280828b7719442dd42f58caa0bd212fc06904bd334e0348cd28b8319442e045bd8ca216f22dfc6510b7d137e32984de85e7195417942f78caa0bda178c65505e11a4e327869299f3195467c4cf387de33ca6fec6bb0d3506b60d680529bf7017c06981348dcb166c015416d8dca1f743a182b282d705b434c816a9bf30f5c34d4df7850a02ec1de82ae9b7b060c02782fb1b7937d62db841a8ed714fc29e876b071d1e3606484ae8e671dbc3c647138fda1c4a368c0150da21cca6f9c067033237ba6b2c18f0151024e6b28092842b013c10a46fb8df6024a6f8c0cb090a02a26f7c0cb1bdb121c0544deb857202a23a2c745012535a61448d689bd3032c6f347878fde1e1a6f3c069052a02a237ac04b01261bd43f686e100ae001c3f8478b81261e2c08a4de5863e0ee26f1c29701511276217849c9bc30bec0094073805e01ca6efc78f093d377605280971ba11bfe37f80929bb71a7c1c74dd981261bd43f686e100ad375e26e84f49bab012c09381149ba736543c94db1824e36c26b5c6f5012535966b282b28fe335ac10a476b8ed6024a3eac7f10faa18da6e8c57d095d372e0258dca9b9f36543a14dcd816a016602580589b9700cc0294dc9824e02d414180129b8f012c3954dc5809600d421880549af30ef41594d738ac2128a009c04b0e1a1edc39982130026001c6b9470d80961ba43868d788e8b1d1410c476b8df61f2c3b547178e121c5a39dc7b70e75370e0ce811a9b83073c13c4ce58126128c67286f4835b365c0d64dbf9b2a1bc26dec0d7022536ee25d853109fd36e62988ac49b6f0a641da424d80c209326dac37f077d36ce3fb875f8fe21d7a6d8c04b016a05ec0d681130e121c826d7c7e30ee91b5e36b87948da31edc3684d61896e358236dc6db0f3936b632c867e9b571fdc3d6c7f10f591f8e3f287e28dfb1bf404947a78f4e1efc3fd47998fe21e626d4c12305cd369e16482e69a830efc3aecd410eb9354e6a982e49b4b198c29b86a49b470b241724da1832e0ee26cfc7510ef61fac6604d9d8ea21dec3f586809b370b2c1c3834a8fe71fd43f98d549b3312240544d8d8592363239bc7ed0e6d1cbe3ee872e9b2f1c846cac7dd0dc9364e09381ac9b230134049878b022d363e39f82b29b1b0b94698834a9b171fd43ae4d8985ca1d066a9867e8e731ce43a082b08ddf1fbc3774d679ace0ac26bec061009e07246be824f1b0f1cb46c2c7ef0e711d163a2872e9b0706f41f04d81809e35f26bfc179012601c437a87ed0dd91b5e04986d70dfd1be637c80929afb072410a4d7b819215f40e04d7980a6001408947418fde1d026b7c06b1ac7120c05447098fba1c223c5c7090e8b1f7437c46d38da61d12382c7ed0e091cae02980931ac61b8238cc7cb0e311c566b7872a8def060408946cf8fda1caa364c7ef0e29003609b87150e321b2436786f70f16024c006843c9aef0f341da4d758e3a06ba08cc0db02311c2e38587cb0e6135ce08980531ae31c146b7c7ed0dc11c063f787009adb1b4c3994d6b8e66024c36986fc829b019c0a64d698392084a0a6c0e30299359e0498d658e7e358e3f686f49997331c33e475b80ce05321d9c65919950ec61d980a307611b7636e875a9a6334c43ae41d983ae07643264d1986e214b468c4d6189a2357e3ce86810db71b6c3f44d5d8dbe34e26adc6591aaa1b7e36f87f29ab301dc2394d578f3a0b2436d874f05cd355632c86a49a4b34943ae4d538fc21d263f887489aa31f8434046d98fc61b643ba83be8dbf1b7c3ef86809a9f0aa41df4d4d896a1342333c66709c5352e0cf83b5014e156a6a4c0ef05cd351e31a82e69a8b19643404d4399ea00aa6a0c6df0ee134fe2b284b50f7634f63cd84d09a771ef436d8777078134e633286a49a6f06a41e04d358ee21d4e3fa87528e971d2c1e086d90ee934ce3f98d318fea1d1a697c2c705cd34b608883008faf1f5c31b479b8fca1e6a695c66d0d651c4636d87109a531ec43df87629a4f1e5c3d5c7f50f5534963fa87de9a471b643ab83009a43138c68fc7970f431fd43d04d1d8fca1d2a68dc52d00ee06ec0b84d19837201dc0b84d178cd6345608884e499af18ec66b4d1386e21a6a688c29f04bd343e294840f08d5343628f844b08d5342e33e8d098ac612c63f187e50f7512a6254809b096116e632885b89a0f1ae43494d058cca0e0c17f4d03896a133a680c019004e10620e8c1d1039e0d82139c1cf04e6097a676c49119d915e61f7857899ff0da41b04cfd8d7a33ee1b7869a8ba71f2c38545cd8b9a174c3264cf986ce0b3c1784cf7814200aa67ac1d103a61932679c48b084533c624a80a899df14942374ced83261552675c52508e515ce2b98ce9890e12ba673c0c7058533963f6878e8b030a6c314457980d6122c22845718b0215e434d45698ae215a434d4557890a10961f384248aa7155c052855299c712142574ce1890a108a66fc20903ee00aa66ec52d19b70ddc34d4cd98c7a335e1b88cd58a5a1a6a669c1d504bd1f063f887c099a3192c3218195032e0ca2667c5db1971333607080eb02dd332e33f8cc98d46331e3ef8cc58fea1fca661c65d0d01330632f8680997f130c262802a997b1a0431782e499770b2c1bd83489973075414e822a996f14c465ac4bb09f9) (q (ReplayFast.packedGroup 6 0x1a4711860b11b9228e71188a29e730aec13c4f3783f209ea79ac65f1e69348e69187f89e673ccc1804f3586021a04799c6dd0fd53a8e32a8ea290df01ac034860b10dd3cc6257846e9e5f14d427f486f9c4621ba796c60f0c053cae00f809d02413ca63df87f89d930dbc76446319ae2044a315c62b0c62138a793c1db03ba1932792c7ad0f721592791c06105021bf2790c56f0ab51b1e02781c50d8d3c7e031847d0f093c76147818b0df13c6e061827101053c6633086a29e2f031c78ac19101513c4e063819301513c4624984289e1f12142554f0d852a09bc785c1cf04bd3c260c88299079a0eba783c5e914dd3c162f385e314d51fce3f987de9e073bb4054806706c13c0622c845516a53bfe7408cc09dfb36ac27f4305819203045ab42fd85fa18bc1824efb805e11640384ef989f610f239ec76f0e793bde022810a9deb176c1154ef38d7e1a6a09ac18101ae04d2778cdd3093d3bbe3f886f09b7f36fc0374eed80d20a7c0544eeb81a2035c5a14ee981d21d6a3c5c04d0f153b9e024802a9dcb1aec3584ee38cee1932770c2bf06de01e413c4edf832a038c0904edd892210a275fc48b1d7d3b6e166837505e53b660cb8357053e0eba76bc3571a213b5668e87749da70f740b1869a9abb0e1c6ae4ed18a5a02040ba4ecf83421592766c5371b4a15943de87fa9d971e6c3fc4ec985760f82178c1f905e13b1e291869a9d8b0a7c1db4ec3854209ca760c0c509593afe1f7842a883f020413e4417882e007420f4ebd818a020a75dc04308ca0fa420c4eb98a6a159275bc53f0a093ad625a8eb38f32133a758c4c109bd3abe1bf834c9d5b15fc0b74eab859e0bd2753c51f0cb2163c22585111d4e17fa754c40f09bd3a9e307852f0d413a96163838306013a8e1b6869a9d43103c2df4e9f8ec234746d34e9d84b233fa74dc52f0a253a662c785fe9d2f06f41ee4e9586f20d72749c51f08961442748c521028e144a747c5930055140629a85009a7b017c0318e6b096e34f43d74e8d853e0ed2745c10509bd3a262c9859100553a1e26884cf01de0fe40ba84730342125c2b34e8589821442741c3690d353a066d783c09cff06ec0da80a89cfb041c17a4e7b8ca2336a73cc379078139de12c86009ceb163c2dd4e7384b20d6a738c2c9069d39be15d83da9cdb36ec3d787e38fc61a02735c4b70a05368614f83571b4139a6031847f0f09399e03280c10151399628f85169cc70f9c211438f868e0e3a730c491031a142c0dd85549bdb064c0648dec9cbf00d405b8e5d8862015a72dc5950bfd396629381749caf061c17d81128e73098c0e387389cab058c0b08dc89ca706440e04e5182ca1a6a724c11d1c923382372c59d0dc9393e2e184289c9b14ac34d4e4b85320b0a724c30b062e391e1f983f10c9936f61ba82f08e2b1c5410a470b85f636f4385821287a70f641e9869a9c8b12142154e43821614ac0b84e41896e13f271fc2cd05e138f6248842a9c770f9c6704e39805e10bc22f80551b7e01c271bc29b058538d62c785b89c630ed41db836b1c61381614481c900c2013c37c86fd0e5e1cec7024e33815a00bc0294e3185aa0d821cac395015133c60cf8cf09c5f18a4716c5950c0938ae3b787349c53012420c4e278236387601384228647125470e431b86460c6c3264e258506171430a4cf1854e33c2711c58f0c09365e6cb81ae9c430f9c70fc491084538763578e0e9c370b241a44e1985f20eba70bc2e50e921dcc1df46cd822a174c3664e158ec61ec427e4e1387ce1062708c64f0d3535d63c28d749bbf1e146ef4e0f854e18a2706c0fd03de00aa705c56b095d1aae355869a8e2f045438b81369aff35fc1d74e098336047a703c6050b1e16741054e058426094417c8345075d380e67a820a9c03365402b4dff892610926eac6550c9e0d0a6e4c57f0d3535fe15386b09afb0a9c6b9c49301511ce61408739049d35ae35782a7076d1fd61a283bb075d1fc66ca80528c6f1b7431b4467818a119c04147ef8b6e0f9c20e47ed87da0fac32647e580a635c437b46a9854e1aa41db47dd8ea61d1a196c1270ded0c96192864506590036031800c8fb7013c3f84745809e1d123ecc0af1afd127605c849c8faf11e46b947d1850a35e23e7c17b1ba91f360bd8dc880e7017403947cb851235f202bc04b00ad014e025805280ab012c02a413580be04d2109c04f0425093e030824e826f017c09b413b80be04ea037c05d00dd10fe031843e8273017c09c4217809e085a10dc04f043508660278218822f013408b4115809a0452089c04d022510f6031843c8883018c220407180ba01c2128c06104a11efe3f287d68f4b1f943d247818fca1e023abc7e50ead1b2e3ee86ca8e531f7439447038fba1c0a3c2c7ed1ad51b1e3f686c68ef71fb43c247798ef61de23b2c77b0ec91d463bd87508f7b1efc3de47b18f7e1ec23cec7bf0f391f163e887c48f071f443c146d58fea1b523e1c7f50f851dbe3b787ce8f2b1dbc3ca477f8ede1dfa3dbc7b70f991f263db87c88f6b1f2c3da47238f961c8a3bec7ef0ef91c9e3f787268c6f1f6c31b47d38fb218da36ac7d30c6d005636a80148d9b1b3400a46cb8d960052363c6c7002906b605a804b035935a60278d688def035c02686f69bf705e46fd4d1180d23442683c64f1a0d33b62b78cec84e7) (ReplayFast.packedGroup 6 0x3ef66b880549bef098c6fb4fbb8d761ad27dcc677084d3c165368f0514d136fe0178dbe8a1703ac2854fb7838a0a3c1094fb58982144a7d9c5990055332e32c8ccb0d413ec61f1845508793ebe2e78f2a9b7f02b46df80529f5b03ac287875a9f57123428685589f53166c22485fe9f4f07341154fa584b209da672c285017e33927bbc5e31eed3e8e29681749f4314a426f4f9f8a56137a7cec4b7099d3ace25b8eb28dbf1b7c3504f9b8db21a0a7ccc4f70aa909ce1a882729f2f05ec05d878a9f2b0be476c4f938ca2317a7c8c18902253aae1b58eaa9f1f1ae434d4d9782f6365a2bdc5750af51fc63f887209f1b16e47c5c64709bd15ee2bd869a9b2f02d46cb4f8985f61f326cbc1271b2e014a36bc58d0b71128636b84a09f0f1e7c3a882ea9f0b07243ed4f3b8b8a3cea6c0c2891b011fce3f98dac9f071cbc10a4f818cbe1d046974f7f828e0b541ae4d9d9b3a369a7bec58f0b7d3dee3f087491a5d3de62f7841c9eef19f436a87de9eeb16342dd4f558caa3d523ecc05f0fb137861478de09ee71d241754f71805e1caa621cbf9024e310a7b7ceef00e13db634186db8db6340a754c5291d513dae32c86a09ed3112c2ff4f67810211ca7a5c1c51e953d961bf8d549a0f19b46834f5b86d63d6a7b1c03500aa10143be86e29c2f1b0432783711c9922263388339111131266e586e104221e125dbc2c71c2d2eae1bc832e95ef048c57b4b139626049c0948baa96272edc0928be695f72bec0918af095fb049c6244af395fa2c4c0918af297ab2c9c5fe812517a93d861c18d391ebf0efc7aec7790ff93b461bb8ed09eb714840a3816e9eb31d241734f57824e04a45d74f5586ea33527a9c39706ca0f7a7a8c5210d35345e25a8f4f1a3e345a7a7c0f71a993d2e14187da9e8b34d41e04f3f85aa0da41ae4f3b838a0a4410a4e019c021e4a798ccf708553cae249842a9d87029404d81c09bcb0a8c6f24e6988ca0fa42284e2d8cea1aca285c50b0eb538560418e1186d633526fcc4fb0275376e0c582931bb5045e0c080d7022d367e02681890df90fde1fb864c9b1f14342bc47178302035c09187169a5b3a043414a8b951618344c04c7d837e129c2c14c7b86ee05c472c80dd0eb5195e35d865b0cba195c5578c7b154a151c6964c7b8cb61974557865f13d631ec1bc83a7143a363c29786af0b2a18bc3168c7c9b1f1aec32b8d2d8c3a1ac2644ce7f18ad31f672d86010876092c70a834898f7197432b865b155e1aec30e86b298f30d9434d4c658ce61ac262fc6c319f5316e316862f1e95315e2938582981f19d41ce8f3e981b06447764b9f868222225c9c58f1c463b0c2ff4b91889611c25c5c695088a11ba5c3c2d302020bd25c0c53509f92dae1bb808104f123461c183c0919701ac0348e2c916b19bc444c6c10d251c5638a8056910f32145cf826519110cf644388a3067921ee035806519dd0cf619e884311cd21be3608e1090c701ac03385210a29210e1b886c109da193c726482d8142025403580651e6120a603580691c460194011801710851f4e3e9879d099d208e30588d0903f14b4237481b8c1a222219ecf3b06790f5e03580691c450cf640f833d105a0b2c32f83d69003146c45a43d780d601a434087e1104620a41eb87d50b0a18121ebc06b00ce12cc25b8e6510610cf640f833d00ca019c1b8817301de041c660881b0fc21d246d3433d8a520ba6411882881630d041eb80b105d23cf440f833d10c614ac40d8801059620b407b887a90c70cf440d88010596197c431882d01ee20e2431c33d0ca60dc46fc8e4290871074238482380d601a441148399b3a0b9a411c6091c4620e2174c0b110460d041eb88631e82078443780ef05de210c1638d9f05d121be1b7806500d2019c0b583d504f102c61a083d7016221bc43148a386e2019403388a290df0cf4437487b9b3e0b9a437c843058e2014032806706e233043f0874905ce03bc07b81730a5621ea058cf2b00ca01a4033833d06e2390c1ea83cb119621bc606833d06e2390c1ea83cb1196027c035806500b601a401080b1170e2dac5c5826b16c20bec5c04b8b97ea0bec6324b6b96d608aa5c3c06500d231e41358b8a96d7170c0c18385070e2e4c5c68b61170e2ba402680b70bb62dac5c84b938b8609ac5fa8b1d18f6013405685db18fa2dae23f88758c321edc37e40b1867a0dc472183d50796232c1dd809f00d60194034802116d6316c43a8bef16f2317462b8183070a08ac02680b10bb6317c7348d8e96d70984035801700d200847a248cb84c201ac032801700d200845b5834717263d144654c0d96d22f9460b8c1b05f609ac609822f18192dae130806b002e01a40108b6b1e8a303a630c38707652e4e13382631725314e3f087491b452dae032806704ce098c5b548cb96f6099463048b580d6019c2a385149147149c0de8170911301ac034860b114521d662d8bef05f6314a42ec4b709a120563358d2c87af222443a82cb06e2019400f801700ce0cf440a885d1c860f5c45a81730216194c34d48b58a56148445a88cb1e9b12dc07b8f4b89a23d261738f478ea21e7a721c065003e005c0338e4302d5303e032806900ce2d9c6068265181d3d16711820a9e87130428b4f4186e20194034827a9e7f1af435a4f3786e63cda79ec36f00ca01a479c4f3b80d6))) (q (ReplayFast.packedGroup 6 0xddc67f835b027e0e4c054511b86ee01d415f8278a20f007c88351198cb2197455951178cb2197c4fe5115828e145a889c099012e0eda888c52706d637f2887c3e7084d2b462f28ad0821b198c0864d158a7e3452886c6c31d45442e14c83b6a2130e0c1df4d1589763452883c017021642b255ec5e515791e463c387908f6b12ec3da4fb386d62eae2938ef292cb129c25280a88b2f18244b244e58b2e3eca086c7a1198a12ec29f84e50d4a04345d55105828e0d72881c53f1aa9440633181111fc61e9e3d384e49aab1f843ef87ad198a355427f50ff83de07fc01550fd858e19943df4f2f8a6a3cbc6d58d38a1f71dec3764d518cbe35423dac66b02221ed2842c40107fe293a3dad08509fd1e8e17387a309c9150e37d87b50a853bf633184bb0a7e3bf43524eb78a7e3adc6d58fe294f714fc53d50f9858e03dc1734abd916a2af287bc12f02dd22d61a088b494ef0ffc53b4f258a6a14dc5524dbb9b7614c40d48f24a1eb3f8c6999058924714d429b8922a1e734dc76a82e6a1e3041c0ba5085a10a1392877c48d0aa93d0e29581471e8543b60a390b8a1d714c42b250e99c8e10aa7a4c0f71e91439e0b78171007e042a872c0f71fd5438e07b84d4a1c3026c2ad4cc999921a02736c65d1cd9437e073811ca1bb19cc35944ad814a12b286dd0cb21b3010c0b94ec586c23b141ae506381ee418a86bc2ad05561bea86ac3fb1a05434e07b885ca1a314bc35a50cf858e0c02866c1a90785357e32f8d5f1f3934266848680a19705bc0b980c101053b8e328858d1dc53cbe25b8f2ea1930834863c2c70cbe0bfa862c48d0ab5430e03390b4a18342bc1ad4d178a6e345a85fc11b064942f6246848f20b942ee1ee823907bd42e61b590a506ba42de0c8816ea16b0d741af8069215d42ce033806906bd390e04a809d0382390a858c09b0aa942be16d82dd005542b6033806502e542ae2c981dea153197c32e89cca14f07040b850a582de05cc06081c0a147031425750a18bf2193284fc6bd072e1ad241cc659107142761178692a1371264530509983720f7a6a4c4b30c6a35227afcf5f0d453f2629f8fc8a12f14fc7b550958bbe424e2498422a12319447084d499a92137a847c12f0a05411e25d9046a11b17c434948b58be222d2845c2d5074e0d72844c2d5074e0d6a693c4b71a4d421e13690588f471d243d150858f4a1eba82ec6b920b9410629a9040a1070e0c6d250818a5201f42088472a0ff12642b14aa78a7e2a9a83ec64906b541ee2c981f10b7541e605d8f4aa0ef1474260907580923a5602284de9aab35540978e94a0e7193c16a86710c991b6636c867e86c70b541b14bb787062eda830c2a920c135662968d58a097412c33e507181ee1342837c0490839354616387d51aa13f361138fcc98b703dc62d44d59e921352836c5370d4141ae3388339064d1f0e3e187de9cf3068473c4669858e19a436a4e8f8b8216ec2098e8e9a9f0de46a75069a0b209b41df506785aa419633b832aa02b12d480a8d2e9aa7354c66050639e923d3a830c1a10785417e19d8692a0bb19b4358505b83ce416616382e49fb714841b58fda87ef0fd41fb50578c7a1a6a82ac36505aa0e441ae4fcd8cee3f326a3c2a904ed316e62d8d46a0a7078417250518992052c289504f874e19d435a4d3f8a6e34fa826c4011a053fc61f48ff09aa70b1c6a9504b8fc21eb465b4fff86de3ffa806d00d0d01412607f802aa08f14fc27e50458bd2268a821c0a5076d12c62b284b10cf9410629b8aa29d1714a42088e8aa07f1d8432c87e2a07b0dbc437503b86f63bfa81cc6b91fd140de1c18efea06b09d4138823ea0670a7c818c197076940be0978e70a05b009c00e810aa05700943ad50298c6a140a779c64f1de5409e07b8d60a04b18d417250238cca0e0c3514e878a5a1f843f487990f7a3a1a810c6bb18c9407e35e86b09a6334c470d501d86fe36b46928e1aa03707740e785baa0330b1419350179a661a8a6a3c6810fc21d243cc8d46a02b3d1c268501383c240466a986828daf17b436b500f848e09bc122500d9ee61f82267c4b7099e39aa693cb81099f349c267500b8a6a1fca804ced50785377e05f8ddea00f18e434d5005857e09f2801c0a3038140067388d311b453ffe15d827c9ffb17bc2dd4ffb809211ca7bdcf7b19813fe63cf87511a5d3fde2098ff5840e16fa7f9c18d01513fc60fe85be9fdf1d7c65d4fed83fa16ea7f5cf8709a93fa633686b49fcf0af413e4d479a8e134263dc52718f535763328d5c9beb01246fa4e0d83fe383278ec04f1e390e3e145838e8e170a3c3854df9830a37e25c8c51f17213c1e2f18f069e2f0a6478b4f2183263c8275bc4bb1d6d38e60598e388faf02f43eb47d181761f427eec5211fb93f3e28e8fce9f6311dc7d84fab83323eaa7b3c52d1ecd20a629288289fcb063c08d4de58336379277ac2a51de93f8e1c18d389ad7067c6b54073815a01ca7e2c6bd1f893f0e1678fc28a1706642854273853e09ca695c6b91a55334e14e8cd29fc301041054fdf9fae220a7eec1470a293f6e0a38fd98a26192c1b04fd780be01847384fd5892a3f4e15080a89fa306f462b4fcf828e3ed27e3c5f31f8d3f3616a83269f9717c46834fc98cc61a827e3c3411a0d3f161ce8e2c9f870d9c1ad4fc1824e37827dfc64b0655) (q (ReplayFast.packedGroup 6 0x19a2925c0c704f9492605c91aca48f073c8f44935818605d2491c923126a24e2049c0bf012549162ca86009cdf0d047374d4786f632ec1df824b1a8d393632983771c99490e35e836f073a39ba920c0b71b953c4e24a8f12a0bf19c482f523f88963f7291ec343048145ce0cc91728ce719cc30e85dea47700a4010801b06d643026e7cdcf1b9546d632991b49ed714d47b54d0b8cba14c468547a78cc61e9c3524d219a0612d46904349870e0b2c1a45239866638fa91bc0690542469289ac643226948d60568056a46705f405e86fea46312142144d4199760dec6a0522f8d7a468435a522d8eae1e94180863509cd23467ae88d0a45700bc037522981ae0452913c371175548961b88170a4473c9c12f52219e4e34426e7cdcf055d487e24184aa8fe31fc40d8521d851e1e1290dc097014a12aa907c019241d0d2e165834aa43325146d38954a42f067408f5215809200ac20691f6a427018402f8b68a42316d48fb4093850e024a907c02708354836014802705be1fb20eec1dd0c05482e23084aaa41316342f685baa40f42940c7816ea2cf038c8b35205890211ec2b1461b8902186a181c04d009e0c0a901c7090d9612f48ae52018a36151c28951ff81b604727acc0f71eb147f61528fa6a3f707846a951f988ee127a8fbc049041547d60838eda9e533ca435251f38a821bea8f8c4af088a11c28f7c2bb1f493ff62c78ffca3db113c28851eb997209028f4c04922bd3b062318ec08db71b6c6a247dd8cca1f72691c6651a4634e26b1c18d00ce03246b14e5182ce39428f3c0bf093d35de0c88d769bb3012c6ec51e58baa10920eec25f03ba17fa8f1c3d1078e1a6a8f0c58f0c01477e8e487729f6b14747da51dd8d7a476e1b891d98ca639328dec371237943461bc90d0a3af165473b51d58cc6348c6d251d385aa0caa5fecf5d22a90f0e05f83c295fb2ff457e8b26a1db148487651d186d60d728e7c43b0bfd473633d84f2a3970de46ad51c98ebe46fa8e3c67b09dd47162258e64a387148468944d181b2034426851c18c723d428dfc2c9069546f6290886ea377048c1e04b15824a048c58a51b98c92190419551b785921b528dac51d0d3546ce165837b05fd39ce1b48e729f6f39dc12c907c8da307143688fb6871f060c1c751af824646ba893c081224d445629091149fa31b0c7e84fa586d23e927f4c6b91fd13fc62908ff0a2c70d9c8b151b181b63f92624c04f18913b4e1b88ed2a35f05ec8ae51ad885e00d402a47318e621b9c0298007042940268048da6a3570afc15b80a8a33f1aec28d919e9e933d3c1648f489fd319b435882a71fd146a61bb8baa85e30dcc17851a786e61a6a8d2c0c91b31468e0df91a09d033a0433f4ec78d763b1a789c29b1e2546861d0839f0151467e2a38582a33b14d469c500580ea4012853c06700ca429a8cdc06500d611c2197c329045e0cba8ccc40f0b71430e1b5806700d2027404f8e312185465e2c691958cee089c84a51938b2210342dc51918b2607c410f82d703bd463e1b881bd1cb123e61bf88f8a31b067c1da514da15e45328a0c4152281462e26084c50eb546267468191032e05c28a6c52b229a00aa801c0992005461e0c6875aa30b05d40b880dd1ded460e023810aa16b0b643ad5017832205aa66fc02b028642d2589c06700552c361048cde95ef0dfc80b8da2862f0c5c3264aef96262c3457b8aeea303098c1df517f881a45f626184dea2f7098c70d517980ce01a41b051778d2e05d2815d02b04bd429e04a809d214d457e035915ea2eb15647d59173833e0d728b8c51522df121c2ad498d86f626328b6c64321293fc60a28ff0a2d7156c28a5169852a0a6c30044ad812e12b28b3c1950235459602485b8a2c70b3c1795161832e1d6a8afc3e900551db630b876f0ed94576068811487eb0fd4228515b86560c9c0cd811a931f163c4c7474b8e960b9266fc37519bd45668628516a2af04f40b7818f01d93a963328ea4a2ab0dfc1e05153889e3a623eed0590fba3a928a8c1410a25453607f814321713cce32c8f331a89337e66f82d32299453e33b91430c99453607e82f2a2970cac8a4c0e70c99451e04c80970769451607e802a85a70b44169802aa2830dd42069140a2870b5c8a144678086119a4c7c98f0c01450e16c802a9993196466446df8cb21b7a8a0c107170d36ce1bf86a51b660d325c3cb8705ea0b44015513f820e0bda89ec0f70cb6358289dc4bb0a7e199a89cc52f199544de040881ea26b192c19349c386fe0e0c4e1513386fe0d22482c37b1209248e491892d0a7e249249ac935125714c449551318282145a897ca7309322a3a896c7570ff144ae338912881bf037c070864c9a7f03dc69f512985b20c9a893c52d08e144962908510a247368c1bf8d30a23b0b2416389c4a237314c6d6498f8b1e181424781fd131d31ee73f80a900ea31ea7f8c4c90a25263e1bb85bb04ee17bc2c0498993120e1c4c74fd986ee163c12c860122363fc40a385211fb20d7c15386af033e38c27f8d11d1fe144864d4849913453cbe1c18f2ea23b09641bb808103fa09ea88dc58f04b21804302806b06ee446c88e81470a423f64678835ea23b3fc412c858f0c0a1804247911b223a01ac7fb8449215d3fc612c858f0c0a18042478ff108a10e561c98394a23f149c62f511d80d6) (ReplayFast.packedGroup 6 0x14f45a882851e3e2d5408a8b41031e2d141de8df725524a345a54115969e14f45a8828515ca490437486d30c362d646ca804b0fca08bc5a392b70e261c142ab92bd16ba2d1408a92bf055d14f63f2819b1682155c5ae8381a5623bd208ac177031e06340c8928916822d0c7758b5107020dec08a805f027614f437c52b78dc2490457252a9850e0aca920d2a916b608d41188b4d24822d1a954d2b5014a397c6be47e5a4ee2d1c3f292b4a513063c0c68b410dee2d0a3f2cae500660be405b80530dc21c149388b4f06262d043f292bd25122d0a938c1910336065c5a292c116811cfe23c8dd88c37067c0c992bd1689021e961808716b6012c30d8b45031a064c0c88b4316b22d445a7823d258a1cfa30dc0a52586049c5a080b502ee012c0cd8b51052606545a1805f0dfa1edc0ce8b590d3e393c30d52659cc6108c27984f107e235e629184de8e7f0a4c34f805f02ee029437f876f1c9e1862043c177014a025c0438b490522171439f8b41024e2d140c6819116862d4402f82fb0e8a02e4954473f852205dc0c78b45016a4adc9384087809605dc2ab808724ca2d045a88195031e2d0c5a2805f016a1e145a7873f1af14b0e23f927aa56f10c42198b531c762d5a954cdd116ad155e2ab8191168a4aa40938ae48aaf2b942ab805f168606345a281272579155e5728b51052605dc95b8127169e2d141198237045e064c5a68b5b168e2d6405b803309021a7c6cf8dd90f6e10c4219861916a62d5c2e18556a56f2b945a88293257a2d140c6819316862d6424092c300662d1c11692b7258b02dc5a652c383262d642408293009a05dc39580b7256b4ae45a652a9833e2d642408197168605dc0528ae5016a4ad4143808725514b061968b429b9f2b945a883bd050a02d493b8b471b9e4afe1318ccf16954af657280b516a24ae45a687d10e8649dc6ca92bb9b962d1a95cc233169d35e61198d7916994ade02f8177255f4abc6e3526582ee02940c8819b032e2d145a08b43016a049c95a4087814a025c05185e115ca021c1468293050e2d2c5a88b4d03aa30340cd8197168a2d045a18127045a2d1c01987e505f208ac2eb8e6316a616f4932843112254ad602f8e259b8e00d46bece6316a50a8e47180a91dda09fc151829916962d245a681c91afa085439a876f1c494ace148847509221214245861916b22d5c5aa8433017249e429d84a2a563176c0148f2aa55f00cc94d52ad850a0a4c5a68b5d019612246f152ab88ee0f8c21f52a996b608d45a652a7847a2d3a952c431254710ac1f38b529afb238c2e28d7d16b94a863fa81b0a53f05ec0be831f96820c7c5a8514981ca452294ec1c705120852931c3c91ad51fd60939290849b0a041318dcf0fea093265cc19f0d5e17ec931855c86430d5c285819f053e2b640ea8cd306423bd465c83b9075e396c67e852d1b1d0c862488ad906320c8432685d721d14a6e5a7822f168d4a660be82850f094a5e044808f08ee11e423d8b5516b22d740358ebf1e2637b45a64de985060a245a68de916953b9e3f68ee6a52b2b646e58053168e00b40e6803500561fb45a95293969e0c4c5a0529182422d02758c52b1d614a3e05c8056817f02fc251528d8bf62d72945c26305611cf6146824f0e7a1852944c18d16894a1e1868b4e84df026c14f826f05853e160308f84a50b2d2c941ced916851f2e13187ca9c5717141419281002238aa940c283009e1bf493fc7b70c2949c62e292710e2b000c00887149bdb170c2ed85cf16922d6c14188e30c4237b45ab8ae5086649f693c927b99e62d5293cc06308ee1bd2715c6151c56085293bc22f169d3e9e11b8b4e9b270ddc03a8174987f158461f4bf197e223c430689188b2f182c2cb4bf18c1623ae30488ea948b27e4522837b145128165f889d1070e28125f8c38306fe271a482c8f9120a242a47fcfa7049123e647c88fe96c733044fc4a03939e0e1c5014b5f816a364a51dc3691475099e5af826704c62d8a5afcb5f04ca2fc24b1c60912c545462909150a4eb14b42354c4398862c82700c0b91c0247e2939c0bb0e7147e622a91f8a4e30a4437a516b9ba6015251dccff032e0d6a47cc8f911f5287e0f08fa4938b0dfc1c189c48ab315648b580a893db287c4f6837b14753b2e7658f9ca15b041c856526f844e091a856c3750a5642b2692ccc11a4a32ea79bc06500d23cda936c529081e466a935c5271bf923464688fe2a2d7028404e806b00ce45aa5dfc26704ca2efa8bcc36522f12c66620812717ed2bae0928bce95d301a403382d519fd2b9e5748b1915ce098c5754b1984ca099c58c48e387ae238a934c39705760cf2933c09f013a0cf41d75265968e16b45a952638ab6146c28b52619196027c050862900d601a4301525f80d601a4302525d89ba107279cc06500d22c7419e836f1e712c760348067162d02c60348067066e02c458bc36506bd2ba65748b1704d62c72471c8cb11c5496e2ca864c91c7238c44d85e511b94966014802705bd3e2e294840f1f163a8292bc409088e11c215bc2b7235625942218ceea4ab163c013825905ba39dc7118cff091e052c2284ff5882a3fd2929c59303ea3a82928c2a70c01383e2478e0ea49f193c32984f0839707140e582e4842f071410b47418cbe1d0482c521f88c6031490f4a8395861824541524d8b0e)))) (q (q (ReplayFast.packedGroup 6 0xa640308d8116a21cbc14a81ad1682061c17d92c30e290a56572843116a638849618f1d16b108463b4880516ba238c02c8de308ea0a5c471821900b237c42108b57042200b467b822905290846572829711c601646f88b570866084494786e90dd61f243ca85eb094619ec2af84f28ed333944028b5d00b20e346f38b4b033a360436786e115ca4a94572876900ad0e3614888e315ca0164053819d1be212442458b5716b22d542199279071a06140c581c916862d445a583571e1a07145a3480591c601643edc29b1ae51cd61f383ef16a62d5421691f88e630a1c37c46fd85f21bd617d929086c706240d68b40863f2d34157831f039a07545a3873916950c7e2458b5509222d642498b5d055e0864115831f15ca0c4e2198312863f06240c5831e8627012c031828708ea377c6ec8f01005a0f9c67b40058dea4a7c17c8b4d055e08649438b51077a0d8c5a78313062a0c245a09295000a18c21b1cb511696019c5a18363068e201237ac1272525186e14182af0b8649f21ead2a716b506760ce8ae4835b086402c811a833b02d45a282af169a08445ab8059169e0f546bd40918eb62d0a044c0cb03390086010805901120a6c6f740218432008400b802311c62d6c2e78f3081132d145728b4d057e11d402c80a901122d24048861b035a15ac23a80590ab5186e57281271b9d02462b580590c3502260938089011e024410c80590f9a3e2417c8b511ad60eec30d855f25420c8c39185c30e61186e35784750ab50afe15282a716923e245a8426f9db2368435e8c648433186c5a0804d1b8a2b6437a8219169209bc5a18181057e017c39a86fd0f6e176c5ae85c30c291cd637a82191692089400f80590e6909be07480eb0bad086630d8b41004e08640c48e1f16b10866013801f0c362d0410c82fb16a20afc37a85c31b8a374417c8059169e37745a683c91be22d5c1088f8516963b645a1805f0fb607145a3826f084537766ee84931c39377615f82af1b8a1bd42e18f851696186c5a0821905f62d4417c8b5d2502377402f83bb250537761579281056600447c187429ba30a6414f8b4d16960abc7c24dc588ea38726c8cb511dda2d2a30cc0350422380424f8b5508a6363a10cc027084e38742488b590c362d0423a8189090a2d5c10880cf057e122c5aa80631b22013437f87950dfa1edc6b6849316ba170c572861916b6175410c8b488c3310cc25185370c3136668f28b5a8e2b1c543a24ce5a5722d2265cc0c7168a049c00947e585f6084a3b4c03525451cfe1a28df88e6b02ac10880a9090a2d5a30dc61b0deb009c213461b80b2186c33b811e8c37039c0728ad924b5175e2eb85dd0c990afe15f86f50c362d7237ac0270de9186e30d82be8deb176c795461b850e4ad215fcb4905122d2c1478b51057e0d5c30d829116ba016437a8b590d5e32e4264855c8deb2d241448b4b05222d742fd8b55051e2d4415f835716860d1430d855716ae024406784fb1bf21c6c39984411cc63c0215fcb4905062d3402c801f04fe186c1478b5101520a245a5829116ba009c0128d11057e3a3430e8f2a8c372d24148849316b9155e1488b5d00b212246f4453d8d5a42821c6c5c50522085439a87950ede4aca14ac02500b24a442e1829504422d2214ac38d0422070c0108059052214f4030806316962d5414a81cf09162d1c0548ae5018e2d1410a81270d9e1b846e5453d852211ec10881c30fb50e36010818902f6061c5ac8b4516a2124478b431788f611fc5ab8b5500d637c20d6c69d168a05ec17c80ab012a2d3402c8127019a2d3c1868b51255a0ef41c687691b2a08bc95d4005824e05ec00281ac84c711ec14986f883630b640738316833b0a6c6cc41159696021e03082631acd01665728059010e2d5c052842f1af901660438b5700b211dc93d405995ca155c5a2808716ae084408a8b4900b2017c001800f168606540cb8b4116a2049c7de8e5680b3155c5a2808716ae08440d88115169205dc0ce86f516b20a3c5a8853d00b21bac3ca87d68aaf021c5ab8211036204545a48177031a06445728b4316a2017c14786f4842302e457241b195ca170c0bb80a5036210ac75f83e716aa2d4c0318556836304545a4828f04222d4429e81b124e1155e01a8dd8810f2b940438b5b014a2d3c3489264846f37445a24087810e02d46ee8b44836335c402c4087822a2d2411b817715b233cc5aa80630362021c5ae853d16a2155c5a09093004e39245a74557851e0bec3a285c31e2114f60c8819b168a049c5a041b199e62d540ce8b59046e02940d88dc51af906c603181151692013c0bb80a5012e1b843738d950e0a1c4c78f87231e3a0a241418b510322066c0cb9271168a2d045a184af1dd613ec2af813b1a8206c211bc089033a14f45ac419d822a2d240bb819d033e064c5a0823716a114f623e927a846f3f045a2411582ee045429e8b45031a064c0c88ae516862d645a8808700be2d745a78237046608bc5ad8b4d168e02dc14280330c3610cc39f453d95ca04540bb8127010e2d045ae8b4f033606540ce823704662d445a18b5916b62d3402f853d0aae186e5ab85db2461155e025843308f2339229ec115024e2d040ce8b59014a025c2af8561095e2d5a08ad2b5022a0abe05b8ae4822b4adc0bb8b4f045e2b945a3804b2482186c3748b590da6) (q (ReplayFast.packedGroup 6 0x2d2c1a990ed19d9003e57281ad16822d3c1868091013201640938b4507960ebc0c08b4306aa004a001c1ad1682003c0be800f005a001c5a480030632004e04881ad168206245ac818116862b6476e8e610bad000e048800f033a1b8439b81ad168206045a1802d000e2d240018055169a02ac04c8ae500b2022c5a580132535022e0dc8ed88027071c126400f805a001c5a48003012202ac9578ae4800706b45a0809101560264572821900b22b64030806300be022c001800f16962d545a1805303aa0d5c3708ed70eb61c1428381131b26478c70c4007805a06b45a08ae502aa1b9c3918b4f000e0eec1e58b4502f62d7a003cae500b2001c5a381c5012202ac04c802d02aa1b84367821305f2043c39b8093169a09345a58215035a2d040098ed9189206045a1410f835a2d040038b47038a055437086cf04262d3c016809101562b940258127021e2d143c283cb024105560038b4715ca00cc0d68b41012202ac04d8053024e2d141288304800f06b45a0809115ca08640038127168a0c140aa86e1053a2d4c0b68d6d030e01840318b4b248e2d520c3cae5012206b45a08127168a0c1414e8b530156367c7108b5882db02440d68b4115ca001c0938b45060a0554370829d16a601240b6878f018e2d345a780ab042a084c2e1810f04762d6c71587351e562d720b6cae5053a2d4c04880950432070c1084155805a2b940d68b41000e2d3c0938b4507960244055804b15b21b3c0908785021e06040c48d6916862d645a5827306ae055435591468243018402f801116962d0c7ca8212800f02440558093169a04841dd816d012202ac5728053033a000c0034121805a004c003819d0dc21bac3678795012206b45a0817b168a0c140c48b5903022d0c04d809515ca08640c381210c322d4a090c04907ce00ac0e181210429061e04881ad168205ec5a2830503122d64572842f030d067604881ad168205ec5a2830503122d640558ae5235a061e7108b52800f0244055809b15ca012c37c872b0e5e001c7278214802706b45a0809101562b94030805f01162d2c5a18f950025024e01681ad168202440558ae5018e2d140bd8013169e0be41e4805500c2017c9424055835a2d0404880c7168a05ec055809b1c4a2b92016c09101562b9402581ad16822d440c380930f0a1b8402a809b033a2d4c0168b4905f61d14090c5c3084900b602a81ad16822d440c38ae50096024405580930f0a1b840ce8b53024200b40198b47039a024404a821904230f9c015412180aa06b45a08b51030e2b9402580910156024c3c286e1033a2d4c10c80590e561fd45a28121060906765728035012202ac572821900b20a7402983050421024e031927a80ab2d440498b4900aa2d4c048809b1cc5048657280910156026c0ce8056817f044c6b88dca80ab0484007800305f206b45a08187012202ac57280bf169a032c0638b57168a10bc093863100a902fe090806316aa01845a5800f05f206b45a0809115ca02fc1828b45077a36c205fc0910156026c5728ad9085e2d3c1848315046e1ba437586d30f2a02fc159849f0562157c1dd845304c2334c87685fd07ea193211bc29d15c904860d68b41030e02440558ae500961e14370871d046e048414e8b52846f06b45a0818701222b945ab830501962d145a683bd16bd04860d68b41030e2b9404880ab0136025410c8ad9169e0c2418a8121168e00cc6ec819d88663662090c1cd1dcd024e0d68b4116a2061c04880ab15ca378417c81ad16822d440c380910156026c5728127168a0c146be8035053a10bc6ec86e100221b3c109409181260244248836316b102460ce81211692024c0d68b41030e2d4411b805903022d0c033818916b233c45ae82a316b63bb45a58283055e024437486d325162d3c11d8b46812302445ab8ae504a30a746be409381222d5c11b819d02422d241418ae5055e086402c8093169609445a98035085e0a746ec86e100c600443678b550426122c17c8eed0dea2d42128c3e7084608dc0ce812116920abc249848b16ba2d5403184270b864a02049c09116ae08dc0ce812116920a0c57282af0096016403081c91f0a3c8c37c85c30e761edc6ca829d16a60f9c795842b16ba029c04982510c2e0eec1bf8e0516a10a7601a842f251d024615f809082fb05ec5a2409199e62d542428059053a05f47768b4b02422d240e48237033a0a0c10c8d810e5a36143c38251068a12ac229844109ee04c4048429d99e62d540318485046e06740908b4905060abc02c82bf1f0a0a746c842bf8b8648c214ec237033a04845a48283055e086402c86fd0e8905f65a8818b02fa2d642b98b44846f06b45a08475033a2b9402c92c316ba0a745ac847908fa2d5c5aa8d6f057e08da14ed2c316ba06b45a0808f033a0abc7108b53053a2d5c0108ded1e210a76572808f033a04845a48477085e2d5430d8ebe821f0be410c8059021e4a4214ac48324150486090829d1696067415792770e722d1a090c12116ae016424280a90046238c5ad85d51c8904860ce82a900b23e9c5ad88e301520c7c5728b5b033a0abc10c80590bb612442458b5d16b22d54113822102420c4c0c48b40833b2d340ce83d484231fd45a2419d99ca067447180590b8a1f6c5ae419d900a2d744718ae500b208445a48291071a379c0548b4b033a) (ReplayFast.packedGroup 6 0x1bf637e83c09b433d1c42e4d299a5214026ccc0f7132d1ee61bf8d568acb1ee43b981a91a6e43442b2424fa3be0f020e4c2890392093a38bc37b0596330477f8f350fc21fac091817f01a246bc3af87790e1232ec1a583bf0e420184140871701763e5c29981ae9b23123c2284d89832210f26c2c2a70769355e1e08daf1b59304e5088609144d2fb63108e5a8fdf01243f745d783da07ec01541d983b2175c11382de932f355c42e498787060dfc4c3498d931a265a5f2c37b06952eee82289bc96032eec58a8bec8f9b305c6048c1317ca1f345804d81a07e35da6bfc58f0be63fb2522c5fd0c990a2e147828b18cd28165028a449afb04bc74d4d7786fe46fa271c4bb0a7e138a057c179015d35ce0d48b428fcb0a3c3f24d718cc641b26b7d2691e7135b628e92569a870dc484c4d3586de39ba699c47b23cd34561b8900496b7191c5ad4cf188aa4aaa5a2c63b16891e560658794861314941844ced89223c82672c0cb1c6d337e0c78d7a99730cdc92146738b2a19ca0e9c1d3242131f6017923498a70a646bb4c4989063b025abc02316ad2d562928b5497eb14747424bef80ba484a0a6c19502992d86246917496bf0dac66f4b5d85b2452a5adc4c722d92d663318d1496af005c8614b558d8631f252ec3e722f9295652a8a630a6e29725a9ccf31c7611ba5a8c5ff0c0a124c7e942138a1a084a5a7c0451a8502be05781ae969b06049144b4b84ca48aa5a4c04307d2119420d4b4786ae025c04c9161205603746c943cf832e3bb21e2c3c5079e1a6a43ac6431f7d062e0c5869f10e92d1632086490641139608280ff09c92d0e8aa8daf1a892d062b184fd092e10ec93a4b19896a3a1a572c37b12092b663ab82fe95a30cdc38649cd86e20b040dc83e08e1b1af438642298452077a482c2cb10292406331837f1b6a3d7435248f98a4a37f2444c4b710ba13fc402c0ef21ed1fd6337858d0bda482484e90948fb746ac1ef47d7882e10740218cee8fa32c6458f47c980ba012c0568f708f2b1224257476988961a5430286030c8e1a9c28847458e8a02a42a8922e8e8b153c311901e8e770dac290814721951ce630285ff0e6f0a84314457389ba15ca2abc04724b9099e2ab826716c11cd606381c08e6349647234241841a0aa4120472d84ba077a395c04709ba3404085471d8be6222238dcc3d17e6049c58d4335866a38fa38ac68d0d351c361ed86b48dfb34d417f46f585961f52379c10f0c8e4712374c1e70da7314c6a246ab8122177a318c37f1b49186e8428a5107fa29d230cc2c107c1185e0bd81ae8bc7178c32d8d8887b71af41ee83db1e261aca2f5c375175515ce023902d0839155e036826717de09ac5fa45499c8e108a283c5f120bd11063618c78887b35fc35a43d5890611421e5c47d1df10e360b8803f02dd0d8e022804102e50c867238426863f270c4e64317a1362a0218ac60504f6123c734401380260c542f485e715950c565688acc862715248a843098c72317a182c02904be0a847d442bf86ae142a159c25906d209ea157c4c323290a8e82c8d33204509ce2088fa084a30dcc0fc9238849b2fec5e98125164908de5408609157108662988ab2842f2adc7928ac0842b0d941ee4213833243ba108c1990eb5073616a90b483871b0c1b88e96835b459c279867106510676360888920d608d41ed41878caa469a0bec4bb220505b61ba8e7c82ab113c2ff412186d6048209bc3870596044479941219d2244548b990c4822b096430241138056167412e810f88961812066c4091f3d02fe295807d082211c2049c36b23b102463248641064d023e0fe8ffc81170a9c78a408781761cc202cc8f9120a0e0c1c3890080ab0dc41ef400988f202cc22c84fb026e1c6c38c87330de610f40048070805b1a548bb4021832e405a009cf051e0e29c2007c04322bd001e314848f0c0900162228e5a8007000c5a492b90009000e5a78003051e2d441488b5d0122155c5ab8283169a06b45a08ae5000e2d1409380ab001e2d1c6e586eb0f2a08f45ad84330026498c3eb8b588027000c0d68b4115ca001c5a28127012202ac0078b471b961b84367828f16a2026c56c82f906220c1c10b85c321d1003e001828304722d32003c091018e00165a68003050a2d441408b4b050e2d741418b49250e333a001c0910006001494b8304800b000c0028091019a49ec0d68b4108fe11f40034005800a000c04781ad16820244055809915ca016406580c7062e2d5c5a28b5d08f2003c0938b5916922d3c9318de116a10016001808f035a2d0404880ab15ca0be40028b491972000c17c80051692004c24b8091252e0332009c1ad168202445728b57060a032c5a287cd1699001617c808f035a2d0404880ab15ca49dc5a3800f16ae0c140658b45024e02fc38680051dd61b4c0098b5d0bb63c42009c091001e2d5c0658b4d060a2d1424087d116b20c845a8400f88f211ec5ac8b5d0bb63b72003cb5d00422d62001c007169200b40d68b410122026457280590006049c5a78b45061a08bc1e583af1d56004c01680071692000c0078091035a2d045728127168a031c5a68b4f061a0f2c889822f168e02ac025834320ba333c08a4013805a001c5a48003001e02440d68b4115ca049c5a280c7169a2d3c186809900b20f2c1d7822f168e02ac025856f010e))) (q (q (ReplayFast.packedGroup 6 0x3c7c516508f84b20d7a78fc7df198a051c2908b5706d63f8c2978e910c96441476281911c930e347244e57a0320cc45ab836b059e395c78f508594c236b43ef8cc51fc641f629f8a589e3f4064167900506d629846a2817d14b1395e0a38e571d8a067c78f4a5794aa14d429f8a56950f42b4543506d86ee41ae040852d02e1406680c8a70a03f199429f84bb203d0d2e1c38cc51b160d2c69c503f822247521a5c52f207e0d2a830c1110a7e348a81fc12f1f6940ae2918c5ea03f3ca42d190f4a033275c504833114e6245409b8a58a02f0aec808c6c3037a01520c3c525030d357e2968d5ea00b0cc453949d98cfe36b432f89d89fe7187c31080a89b2f00cc6cb4fef8c3e122c72d4fd599e6396a7e9d20f0ecd3f160d4903a81db03b4139802a9f830ad415e80a89f7f063c08f4319863208fa7dec13f235511667de8fbf08b211545cb4fbf991e117c5cc4fbd9736326422d8c909f4f0e7493391a09f2b45843ad854d1f753bfe77f81729eef1d6c9124f45873e31ea6b1c6b9012534b62258f42866329ac69686b91ac60cc23d1c66b0f4524161bd81a91e8a2412782ced120c2107a759c2a9083d3a1e1bb8eb29c1300b421e80210d6937ae8b392069a5b34b42794d99a4b21522157c647055d358e726836c9a5b29ac696837706d934b635d91d9066132266448e7f0152031472c4a69832e42da526cb1d121b0b046f547e38a8e3c12198c4f10d72193c1988e110de6193c19886b91c2229323edc40112191eee8b383288deb1b9473b45a9a1d616a43dd46f38c12293a2d4c65d0fc516962a38e9286633dfc53483308b430c3c70445518d723d522a7c0a524363222198c33114e112c60408ed11ece449c6b18172866329ac504833114a21bcc35e8d2d0a5e151c2a7855114ca296425a865d0b4a275c33a839d0962004c2d08337044e4062258c89b0962182c0d0895d06de1f6a2d2c65d096a0b2c2d285a18b4216a43e945a58cba12d433e87e10f321bd42d28d029a5b1bcc7bf8a6b0662147c305895d19fa18f474946f394a23dfc5358a0906621bcc2a38a59096a197469689d71b32299433e860b12ba0ddc0408e869b3317847c280128de70cc45048f7f0de613aa696ca2d19820dec3f087eb0ebe182c3bc8cbb1f062572379c6bb145a226c37989d70cea3b947dd8379054e0eb44b2919f034234b463280128de733043f0875f17ca32ec097824b0de5268633a89a0949b3dc45264d5f86ee020489381730876423a568c3710a5a21ba536c24b0c010cc61988f7f14d3275452fc6b90c9e33724eaca6b06db182c4ae433194a2357c7bf8331141229ac7bb8bbb06da29824d0c39d15a10cc65388d5f134228241988a6113460db66cc8914866328241b68a6111360cc44eb865f096e19f43f087990dea16947ce49a19abe3dfc52f8a6d1eee26847ca89d51f8a1874534913d12253e564d0865f204e244a7bbc6bd1ea9357e6af8a509d67020413d4d5f94c229ac5048a71145a3acc2f080130b5219cc1138d5f13ad3ace538860b12ba12dc7bb89d704a2268c164868320221f842d78eb29eef3ddc32f8a6f0cfe187492287e11f1b092c7f74f898bc23e1611386729f070efc12582a916d53dde32d858705963dda198c675066132be311905c9957165430e8606986732bc65584fb18653dfe5278f718c1229aa715c3691c553d76204841102253d4e32482d51ad618027a3c25920fa045279cd16901860b0a191c32306ae4712791c4950ab50c8e225810f0c0616541914f1f8a420d9c0a38f1f1d22040c7244f219c0247b40154f1f9d560b3c1b38147247e0d8c74e90ca8297146c2a386470c8214442fb8ee48227106c8e2814b02253c76372864c9e2b080473a4ee58a8e3b92783c0751bcd3c1684f863906ca49aa632c61d18c934ee69d85669e033f6c74882551c013bfe8c381749df3040c8a24ef581b6046a775d14902353b6e08391629d4714ac7514ed78a4a44326c1c6c306e2360a0b6c10702da192c7cf4ec78ca63b1a3d1c111058e1e8a760c1071f3d3a6e1b58f7e9d2f0b1c8314e8586f6460465d4e7d8d72393220fc377083d39be35d90dc9cc349ac2774e57859e4412727c10706ea3e7c32582f29c93192c7008e4584ba0d8271fc04721b138ae12c8e9d06be18fc32482d5033e1a6c3548e7686b319341ac9222950b25ec3068a848c571e943154e258bfe181415092229c3b485c70490389c33103c2948f8c89b7194c06f84db169d38360138dcf1c1a48e25b8c0671fe50ee61d7901f0771281e02e806316e11d9e65f84de8d930e1c503438f83060e3c1a387670d9204e22aec55d0aa938163268e018992131c01546b393f6291c1bd8a2a8abb157435d86b29bf3163c5f687389bef17cc82f4df1822a123c73b4a1f8552287a6f6cded145937be5138a431eca2b3a6f6ca7114e6268c80e8a089bd3167412b860095d72bac58f4de786d2096413c4de380d23f526f0c097014a12ba553caa71589296e29a853114b5331e6608cc720452efe5df80029bbf0ec48578ec49bbb191c2ff4dd982d605d4290916087b71af47a94331981e0e7419883da9ba309648f04dcf86663b6a543c64b0986131487f816c92fb191432485de92c7258c543860d12f9258e30589629b8b19d42a38fba9b6307f47be4daf825e093a0efc59d03bd) (ReplayFast.packedGroup 6 0x2c942188c90a1b319bc19f908c8f871f0c33f50c59cfe0e32861c6751dc943067c5840f24a6081c3b350b790ba26ca85ac85d1f3a357e0778d5e8cd312dc3344ddf96be377c01550b39c1a3ff2850c24b06913a2608280ff1d11377e0a18a691bbd42767b3915f226d294e1988a529fcf0a5c1154ec1950e3b022a7c0a30a9d05b6100816c9f4f047408f80e522ad164e750926d0b263e2a355c2970d553d1e1cb8fa69e03218c78044e38cc6138a5a5c0ad169505b67f390ad02d936061b48f469a6b1b0469a4a918d7636022c8c5911521281e02f8a06819b130c066433981b2480a18ac3150c01067619c819c8da3013c36850998cd648b284ac0bb253100260c28008a08342cc8604b0d961a33fa702c5ef1c093f9e856914085db0fec86a8f9d154501e603c8fe685a3192c17682d0922f0ffc1fe8916a04f0dd489f42f783fe011c17b42d1819a0b44080827305a536266c48fbaa01b06f4293918f01ba48926afc3f91abd08261b5817483ef1a5c13b416d820e05b47cf820903ed40160b98ec316e13fbe1b885270ca237f27f6c1111d493f0e243848907713ede16389c8826f23dc4d88995026e262a7c4c1970d512a9e8208aa69f0b04fc12d80a8829305247c285150c9645ca7c2c1490a2d1f260c484810f91284e51a837b14253a3e67f81ff03de303267fc3751b7a0bdc08182d2981b0dd477c82d305e5062e240818a87a30ddc0a18b5f02e633fc0b780750afe0f447618c0c897b103c25e43938cf60e4a0fbc1f7197d39e630688f29c0b16348cc4d9d8ca223e220cd20d083127e67ce89b2924f1d1c3a98d048b83048c81b432f9ef627e2043c8e30bc2021c32885c10cea0cbc2c78e35232610548a1864d20f632fa44cc0db1b8516d632885b51b390cbe2e08675010e194447185e10b1e3e1473a8e351fda41ec0f08201040639e416c864d1c0a039c19783a7124e226273cc58f0ca239e244cc8990d021f843a48da31d1d3d9633d84f09e3f026c16149278cba196c4934e3d8a9602a270ccf2b1c7a1ac2569c041008a05d2545c995137e3c7c4ce48999346179c4dd46db8bc238d22e0c0870bc2163c7f68e350db6103c2e085e712ba183452745c1810e17842c78fed11c638d436d919320f622642078a8a897b14ac2f08e190b8203fc25e4aaf8c1a26a236dcf650db62a6c2f38a508db72abc2f38a73010e178471a83f90db62962557cf65010e178471a83f915a61b6c5574f65810e1784781ce351dab3fbc7314d138a4e1b0c6894eb5840248e2747c903142a409c5104e799c1a47a477383eb05aa3892706c20303e200aa2decef7230616f22c9c5910b26040244cc58d082a226225ec5e12326194447185b90c8e190425e4def9df2373a6cec4d70c9936160cb8d849523102c2dc49af8b82102c7474927952226bc62d89269b0319d41d6854d0d691b4e6a287eb0ef21f843af837f0da645ec6da497f92fe18345444d7d81de360474d4ab58032020a553caa7156934261c6808324492eee04b90e09687194c260864c9133194c65f914e912f3ad43fb4743875602a2374c3a3074a02a2084c2cd061e046c06d82f28203042408046cb87ce424a2adc55b0332145a2d1cbfb024e2c922a0c6590a6a342225ecb4f09bd0f860248242856313047db42af8e860ac2043c0871f85078e193832b0336165477540f58a7e3d92043c3e10cf6021c7068bba810f021c8e68f03066e0f842f48d83200a282415d86e912b9021e1f080870bd22962078c6572231021e1f0867b1c1a2eec113867707c217a42f090051132225c51689151a8a1f7c0788a51055e021c50482d5021a33cc88a8a60810f021c5a140f1896a03dc32e8cc30fc21e646be40878346330c3f587790fbe33143f087490cba36746d18f6506fe36d42d180f501e2078c2a086a3010e12f43654d819cf23d6a6becd7d2019168e6d185a3236d35f62d684d28203040401546ab8cee0a6414d86aa9ae7368c76a8db487c319ec0098f8907c12d6e09791c887c32b3c555865d1ae6238c2f082271c1a26dc5ad8371066e3c0c36181bd07ba0f84513837907320e6c16082c90152425455c84bb0a7e3ca42c2842123292d6e70689b7044e2b3c55586771ae6149c2f08cc30fbe33146c08ab916b635f47488e9b0a5e472a6c0ccc5159e14fc08682d51bdd35f65218acf144e37bc6be8d80a12b149c5ad901f8a8a11342884d739ae62b0a80cc3a71d35383633b8375059a238c7068333044e456a7e6c595229d35ce6b98fc38cf6004a6b9c22711c617846b98371066e26845678fc3155535ce2f08a43127635cc7c28ace9ae706a46b98d45144e1fa43f587bd0ef23ae469b8ab906f23a6a7e1c6770a6e1b7c6ad860f06f21aaa7dbc65320ee380a796c0ff0ecd3c7e1bf8cc89e070e4419b8fcc9caf2d748ad49d986d23eda1c9d0191cae0d941c988e300263dfc4ea82bb203d18660df8618872727544eb8331200a27643f087491cae40647bf83931e3e268a1c9c2591dc20d941678fc314760de41c98f0307661114796508581de3e7a80fc2591f4a475c2ca86051dc207ec30f8449072a430278fc2c705ca07848f744b18a5a12c272bc9d7066240648028a6b1cae42145dd8a2d203e3c7c530501f87060b1c80f8a58a10b40144eb8331203242548428a2c9e3f3c7c6a250959b5a)) (q (ReplayFast.packedGroup 6 0x19540808ae70212041c1b38e60821304047558ae722c608bc07e410181fa040419f90d90cde1a5c35c8ae7059a04220c3c0db22b50406279818701fa19dc1668101044e19540f141878bd603f47378ae6820718dc57241018bd60dcc1998e7906e604041008afe82030dcc081833315ce1aec0c381011819040e1b9913f02033ff407ec103067e04041678cf922c607e476d80fd05e50406081833f02020dd40fc8251059a373c19a80fd03de28920fcc10102061544573416d92ca33ba081c10306ce05b475a825103fd05b6081810102da07e404082b285a301dc238416d86e63034573810306ce04041698d9d09e9040e0818ae7066609440b686290201040e080837506e6195447c8103181a040432a837511f2040c51285eb0a5a429c10082d115b10bc62968e01088e3994892913102ae45bc40f41038bd614b41ba90a703f201e4040841f02063a1a0b6c373020205b48568107150e09cc1ba80cd15fe2e1a169c2010b2507fe1b98c0c8203258c08082cf19f2458c76d80fd05e207fc16982f383de13b20ffc96302023b6c1ba865503fd0bc61b9896305e204020ffd26b09d904060ff810109d907fe1ba89631f8a0b4c1288eb5150907be33886bf0d2608c48ad410186ea258c32a9027020e393c543816d0a5607bc0fc81ff05e6040420d910485e30b3c178881b19f12fde10f822317ed106e323859b0836137a57dc6050bfe189478549799eae2bea4b1c96303f225e419f83731cea44fa4b1c33f06e6258c78a8979867e0dd44bc833315ce0cfc6de4e79945624fc52389fb15622414563497982da17d21f6c60d1519040e15a825712f2040c77c8fa908920fb489349798a5a40147d1437392f20944573865506e649ac8e64def9f3a29d26dec6551cc12ef687b891492f325e433d904294cf189435b497f977e2ef248dce791235165e2cb897e860b1b94182802a82ab299c03486e502aa00aa4bccfd512f247d47b243278cee04261139065064e066c0844629859a36f40f78dcf020603f451288290c520c146f75021892a1ce27eacae7239a3f1632a837524d539be30e90211cde15341d78cf3053e32aa512c3750bd614b48538a249eab289c3058954946b18747ea497986662b9c51a89789dab0b2c1bd8f34946b2a1435d8f5492f317ac199867b146a25e453f8a03144e2b0c7e289f692f317ac199867b146a29fc50189790c1606a44aa903b129928d632a8ae706ce13cc47c8a84845f08ec117867294073b544ac49ed8c1228d24e2c9ed138a280a875c6090c16255a821c16d09e13b563058a4286270c4c0544ec18b2a180466985de98070d6c1db835b032e0d8257ac12718052b9e57a910f15cd37fe75f8dff0bfd3a3e2929112968b2d14875422b814e08aa57aced515cf0b4c7608af484cf099c0928ae6960317642ff4aff83f2303257ac33f09e129762e78fd494832c0457f8af4945f173c2bc8e5a921f2fd449147db921e1f6c48949ff958625e6305897893831674314486390c60e1c1c189fe90c727041bf89ca8fdb28bc26f46298c521b92169c37505a51e564318e010a250b4e3ca8bab05a63b6c27842d38f2a2eac16982f3020e0bc452e87950fda3a3c41482e88fdb19e46de820105e219543f683f714822a12169c64924be3a3c00e904303f20b4c89e50438f2a2eac81384f094bb29744658e8e94bb1e54821852722962974278514b8f2a041c27890438d7e436279bc1470a42131c22785169403029c82147958f2a3b6c27647958bd61e54500852d214e3a3c1f38a40940328047478f3705d128061f38a0095b308047be479580d60fbc74743ed8052009c1f6914903f242743ca841e948314b48cd9127144b3a3c4fac59b060b0c148a049ed944a29041bd89f4863f0c7c4f64a019c9e13b24e1c6650d462b643fc431f863e0e1c4e18a008ba317441244fe784923f9c122462980d2027c314481b8402258a174c81b05d1452630290dd0bfd414628d905094ff2ec44794a2f8c8e497c65f49db94fe276c1c18a2e9e57246c304893a9de714947794f1f8c12277a6dcc0a71e3d0b4e16782d3060a36e2215c42b1e563afc05381dca28b028c04b82c29b7319248a082d2957736e455d4cf78916181a314c59b14ce33dc3145141889218125f6d1590a250bde2ca8bed05ed44fe5468609159944f61008a849baf2ca4625812717fd2a165428cff8c12182c4b04c0d9306182c5664bf784be001a5d8c60b1275081667f81f3040a3032575caeb17ed175641686e485eb09242ea823e85a3375c27a82d105e92cee27d8b3a96032c040948127176144662c78b50a2273afc2354ea3804e10726ecc02d1bb20f7a2f5d1130bd6444c3608ea309d9444e32a8d1309e52c5603b84ae95ff2c5457f42f79e161812080c2f700d60fa4080510d9e1a32522e8c5d1047d44163228e24a1ef43dc49b50eb99e643aa881ccf321ff3c4474c410185a6040287bc499123543be2948470a1db33cc8498606a1d73c443034007800e1802874ccf30b9e3a6286ec2a104bd32565338581000e166c67b4a678c02180c03586e494af011c20e4a5594ae295452d8a668c33437430c8433085a2c8230ccb29085e325210cc6c30c31085e10c82168203040417950e19dba3c4482e4f2589322a3210bcaa9159214fc10b42199e4a086410b50dd993a) (ReplayFast.packedGroup 6 0x40f26f7cb5d0055067616a839106ca06725f6c52b020a38fc7cf49cda25642fa4a3d16717d9077e16b821f19ea3c9c0ef42b98d86360c0e189cd05720e6c4a388f89ae319c43278d0d8c8e192c72b43298982393c74991c50c922eec8b38ce9065237bc6a546218ce2193c2f882270b2a177c3108e5705aa192c2498cf31c4a403c7174b538892449a58ace8b2299225e44b8d7094ef0b54739474597221d1458a8d0c88e333cc5a9847087fb0ff453b4e078a3a381a72ccac71e4a29c21d3c2d5074e39ca727ce931ed2043c8e28bbb0332378a703c4c117d9373e32982731b0d365e296817282fb0b540be4cef844e4192022c045041533667f985de830f061c8324a7585aa29d266bc2450492088c49ac2c319ce24d262fc25711110cce548867506652c5e03d896287eb4914302861f07e92b8e01282d7043e456a536c36b210237fc526c409089249d2402c7490ebe20122e8c52d00fa3fea243c08106ee14b4768848702e10bde12b8e8685eb0bd4040837701fa47342cf8f650ca639342bd857f162d0bd64b5867b239a167c1c985e915c6165446580fd068614b4526865305ee0dac0498ec70af615fc8408b171e7229b417a857308122d246ef8adf044208fa17bd1cd12d619ec2cf83930bd22b8c07e83430a5a174417b8b5308e517464fa8ce085ef165479c8b5516920bdc2e88e5a96ab33cc93a42f58b2a03f493a84491f5e180417a825d1fc12b8e2cf80fd068617d45718b5506d615ec8878e8e96ab27d42154b178a5a11cc2b98e5895bf082c0e78e0694db165407e8f3914da092256eccef0bfe181403b8de295b7191c372814523892b5e81085fe949b03f45264a6d8b2a3ce47f08221048d294e4ba82b6949b167c3058b8114fe316c4b442b786d60c2432382b692eb14b41b5897520ae0c224bac14703f125ae07e816c911314847f88ae6879302047ff852d06e20f248c2416d98be05b2414c643203d1d16053844503ba18fe222848924e905b60b691cd0c73194c68945a5884633842488fd08aa332fc78e448781ba460a1e4c1b90366020415d8fff16d6094c0548445224e44dc8d28fa920dd0e565298de686473ea4300825d00550c26225911482db05b48e342b78a5a112c7b4923f02923c8a0b6c4870a5a06f415b839501020c249128323033205b4414870c872b06f4361852d06e21a6c66c86390b4a0c8c2a5854d149a40447a383db00ee1c32191c8a31fa22d54252922e856f121c2968395064505b60de852d010248940cc88a3056e14345b59011053e05b21cac081037a0dc48c28ffe864706f436184870a5a0dc434d8cd90c7e1a0c3f087990f5a182c3a283950a5e15441bc83230fe625ac4448974872b228c7e88b55094a0e540e1901123a204fc1e447458c161b0c66b859f1eaa373c53689848aa31b0c1b8852d0d3606f40e19011047a154485d8ade8aa31b0c1b8852d0d36070c808823d15ae06f456e855f242e365c56d4487962e477458b8cff057610043048f1f0d061f843cc874103c216bc2a88371090e1d12402cda7100a46fa58bccf91b5a1f841b88cff05761d7c2cf8f1f08021d040f08fa5162e09da724c1470a4239247484dff9bfe2d7a4a3c4c1062523e647c89470eb538b61fc85b080ff0acc48f807f215d380e12c8c029bff09748204def89823d746864c5f8bd2167c1c948298a4a20a462f863f0c7637ba5c0c60b12892abe7b58aaf170137e622581151b02191c1914def84b239cc6f88ee10729373e305894c98c313047b48e930c1e44e2536cdad0fc21d7c63083490c1e29b258bc24b162d36f61648fb68e5b0b6c3964d6f85aa247a6a7c6bb0e872a4433a822f0d6238b42a58742923f39cc6a78fa48b571d543a485ab20b1245e20089b69227246448f83fb12251f6e48b87da962f2c5c67c4a4d85820ae46b780a887fb167c1fe472d8b3a1cb23cac5210f2916661eb911889630ddc25842298b3208a20ecc59b2281040608081d887930f2452640ed819a03b26cec0fd24790ce602683389b0f03f4701418b8526062a68ac3531ea52b9e5738f2086470c8c91f4d09814e37e23a2c5211a2a33f479e86390e8933e63048a8e8627228c293901f0625304e08a8df108a12e1e329902a962f3c7c1a48c1294a709646c08b1713b2123c7de4a3b84b239dc51d8ff3000d100630489a887fb10041fe8a5295ff0a9c1ef4ae780ce01ac28a46698b0e19a255acffd15692b661b59088956b3df42c78dfe955f183c8e74a878c1a257253ac21f0e59289625d91b6852f091414b8ce693f3191c7448f9e92c714ac00c81051dfd251e55a870c91f306f429383711a1108a616b8228903744a46e183248e1b06f4293900d1eed195633d84f30c6f19446894629873a19d438643d1a15e14ac01584dd07a1164e0a190da8aa337bc540448784a609da223c9f91355106e5578944875742dc4d5431586d2096418a4373950218344b943678c12182c4a3433f8c1a277219ac5e11ce908061008954866715ac4b283ab1f750c9e04b90b0839335a46c381c885e7122424386b685a708bc301425186c6432a117c6250c4602a2100c60d142107fe4a6860d13bd07e6225851f238a145432386a71ed107be3048a7483c7148c8bf410987da260a07ec0fd02020d9c167810906660c9a084c0fd15ce042419f8fca8213))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac4d182c9122a0e1c52880f71e9a182c26a8a6112ba3bfc30d4215922a12c43d18a730c62282410a8a6514d206745168a3106f229be69b8771198a369452c4a318c6228245348a310ce237dc34b87ba94d3085453287a314e6275c5348a6f0706385c5164a6f858e1e8c539903f14b129a64eb87a314e608545328a511a2e2962387c66505fe44b469c46f3858e0e0c87942158c62282435f84e914a228c452c87a314e608546fb89d6842b03dc16381111eb21c3c3aa812b102a3a940d08379042a28b2318c5e30592193c5328631145a1b041c38a511e9a470c530438785921e8c53986f313ae29641c3903e8c631e8c3188a7294ab06a469f4a31867629643d18a7313ae03f44d18915022217cc1a08a2d0fba258e0f08e74910f0de469a8a2c8f4712c44b18a51110e275c163866d0d72245487c80f70e8e1d4c52c8815096a43443d1496392c6358c50449cd81ee1594421c7490f32210a4b1c5e314ca19b435c83311bee17cc4eb8b9f122a28b44828a588de71bcc539888790360cc2379c6f30bc629943188a2d0e3a2efa379c5e314ca1bcc73e8a731bee1b0444346f38bc629941988a730de6221e5168631835218c452c46f38a5640f2318cbfd0c61178e52c85e309d229422f1c0fd13463d2448a44b181fa268a1d1c33114e629ac32c80870cfe1f842588a6f07461bca258c331010e29cc32c867f0fc229ac4d1860b12ba226c2ca8f71149e020444381e122363dcc50480ef14ee37c46f38f171da10e8e5358587066229cc4d1860b12ba021c3e0888703c2446c2f18f730b62282416280ef07f239cc1d184b0910f0204198867b1d0e0acc1258fff1bd9210e173863520e1206e35c8df68fe30c1c1a14791840e07d4015478d81a23e423a2c53712011cbe3268cf501d247a2272c4e51f3d1c563298e8b1f9918a65918b2709f62c0a11ac235154e2ab2310c1cf01fa082a2b4c9750896449c74843099d3a192408a414986d614842258309247e052431e86470ad22b7230cce231a123c2a235ccf32462443c235459b9b32108a24ec3210f223ec21cdc099012e0eba195c7e10fbe1eb46628aae8653173c78842b788960adc8938744864311dc22a849c863b0d5416f42f186aa3ba2158ca8913ba0e0c5184235954e2aea118c191032640e2111ce471c31085e129827a839b05d47708172835b0064751406f87ee114202bcec30f1901165dc8b11024a2faa016c02d008a13cc35c8506808b00b487084f2805b13cc3108289005a13cc3388ae309da015c022810501fe456c32482d51c9a1a341238e6f0489015e295867115c635c43278f9f00ae0ddc6f5832523720cac534907316ba42946a58db7039a2fd48f4823e80af14ac4b1823f228a273439a8e4b1b6e030c10440458ce22b8c022823f228a273477a91d31b6d00b611384f30562438411384f3042e13b433886930d2a00b425482610c9e0a240d6857309b2041407f86191db612a42a9859b14aa3c745938c9319360c7401a80b900ae2bf4371815f0dde01bc5ce41ad844e13cc33886930d2e1a546f58edb0359085e27984ed06ee193c2958714835b154c2cd821717a900b627986710446087c14482310d2613b434a84f30ce2193c016810501fe15cc015909d1bc235ec178402d810213b434b8695005a05cc25880cd046a06340e68411229a06b211ac4f30ce20ca2118c2350462107a158c32105622a12190c4f30642341a158c32109e613b4111821f05120ac4022857304920b0c0658d58856319c434986970d2a089c1118cd70562373c16a90b90f76191c1ab800686430c84276439189124172190c391044e17d432986710c960c821c8c39107362a122cdc55309522ef44918c9a8737089c2fa9073043e0a242cd8b148723089c10f822304be2d120d6d03103590ae633a839d1036303a144c0130e3a13c4009871d0ca20cdc27986c30a463e4c755837119aa0ae2116c6431a19004e19b8629066e004c74a86c31e423b24783839b073219dc57183911a2208b41608cf6845b0cdc6c140139e0e3a544218f21045a0e441cd833705f21fc448685f5002611d463a82451652312c0278f0d016a32140308d6905121cbc37c817b02f22ffc8b38c2a8fe317d4123422d87220cdc3618ec919a6379410f855f110e0eec11a822d0026312c5948bff1bae318c05a803302f61fc2443c5f5002609246eb8fe1110e23ca790cf07078e3a5436185771e2b493c34d4f079d2a0cdc0e14e95908613ca72bc0870765210e33d833710863a543608e5685e30ddc040912705e205c40e683f69dff147c81e4ee1831a1cd203ccf6700f22f1a76dcedd1d7e109c1f885109d8f3afc918910f24e93ad6199919e9d5719442204e95977e3032748c58f1efa112c57d4e8f87f238d268fcd1f10b93a262f791968c530dc43144e798bde16342c891949cef27d40158e0d08263df24cdc58f1ed123d64cd81a911e917b633885ed0dae3dd42c6864f044e2d741f38e0c8f770b543dd835c92c719c45718d71041647dc74a42b18ce20ac4571820b1fc2258a737d169221932568b48c949ccb055c13c41878cee061a668ccd123152f1e8f884a8977f2b44542426b80062efc1358bc699ef16547f98cf7015128ee16a8e73074e3a741d18e6114760af47834e618b36050c37285d700f60aca72bcec90aee) (q (ReplayFast.packedGroup 6 0x38e0518c3d16362f0c0928bf3001231c400680c915c2337c1b8857d09e604e425480e31b2d04e62be805719d212bc6f084a906e21b04241852d02e638443ad8bf509d9003658d800918e2061c2318c6f08a604e40518c3d02a230540af8bc301a6059c570812517e6337c0c1818523c60f4c6398c6b18d211f427d8285016e00320c3c139001212a46384185831e370c90b80e70572061a0c1c0a3187a03240c781c1030a060c6398c6b1b86485c1ce80e7030f251c2a94139814630f40b28167030d002600480a3187a04e40af8bc282732c6c09c8c6d014630f40928bf3031e22647f2802722ce3054570811f045a10bc6798e27084e296463784911dc631cc28c833109f6298c29b849c827300240518c3d15c2057c5e1812517e6063c44c811f045a443c2e68c7500e710cc10a400980e631b400480a51cc5002609c800917e6028c61e8ae1163604945e182651caa1cd2132c139014630f41ec800917e62b840398c6d04ca2c6c0928bc31da60a641e68f09076e444439a426597e62b848dc80fd04ca19d45ae821d14d22c6a132c325014630f41e68c5306d61cd4293818795c23722004c0a3187a2e0c8b38c15031e046c067807318da38846798c73001231ba09cc07318da028c61e8ae1048e2c6c11f83e70fde135c26e8bc3024a2fcc44c828a80e7116c5c1845f00720fe424b80730272061c0358c6f08da0f8c20180fd099a007c00b884b021603dc5e141879636117c05980a3187a061c778829c82732c6c5c1877f027101ce58d8c69170611fc22f86f10f121e4c0398d3304ca31dc63385fb255631ba145c5cd084d066e7f28bf2830f11ec23c8c771e2631ca051cb1b034204a438d8bc301b6028c08e811b030e02942144195879631ba051c1a1064e31cc0948bc30e36036c05a80a3170600bc0ca82cd043a066c636425f99e631ba0cdccf322ce31bc1e58c14832b06840948bc323fe1c6a09cc6eb18f9028e0d0832702522f0c38d80b500961f648ff8195182a066c63580a3007e0194639817f05f20b5416b91430f2a097c633828b068e04e450c84fb07de31ba09cc34700be1dac1a3805f02720e3c38c91f284bf40d412f4a69824a2f0a44cc0e51fc91f6638d80e502350c9e61e832716350326064821488ff365463e40c9813603247318c6c81930324638845b885e2c6a064c0c918ee032c1948246864f1c6c0948899178503265358c731c7631b40658c69050e2c6c02580c5170600bc0648c3d14d233cc637847f08b61f6460a83271c6529ae0658c69050e2c6c0628b83005e01740648c3d015612040bf8dc714d3032404d80971c4e1c6a193c6e30dde1b8471d8c6d019631a41438b1b009603145c1802f00ba032461e80ab064e42543c28c6b02f62fcc038845b18de14340a68b4b06ae319a193c0970132025423f8c6f1b1e14344b283268f23193c35c8e108c83112c30c463b8ca23352129c081172228c42258f691bd2180c32386490c76190412991c50f223b9c13e4a6582e6092c81749d5828e09644ea4a619b4e1d1c6c582c906ee3a1c20f824b05520d3c804812f034241aa1bdc37b12fd29460fe8ab4949f021c3f94a31828a13248e241ed83da2222516c37704fa09dc03d8c5e9413078475949af8b2238344d749d78cde13c22aeceed1bc615723c8c52d226e37cc28842f786ee1e448358ed101ba0bda3c8c9d7145a0bdc07f8a0885ef28c42c78ff707ae1e4417b802a9463102c5a94a2d8a5a0f5c86089d7141335fc27749d787ae14b432883770d3602049358571131e2e2c1298e7e93ab38ac7ed49a38d2a0ddc03a924b1b2525fe4bf80ef1b4e1d1c3a48d8b0ee63e0c70d497f8a5a02041bb8ed102e606846d7495da142478248acecb2339232e7ff902d0bad226e4658ff2910f12dc66187e10f321eb46a68d5f1a050f2e1f1845b079643ec038421d89ba460a0ebc21d03ae300a135c4d70839099e133826b12fd1e8e4fd816d13ed1db627b85528d8703f41eb82888d3303f44518288878f1b0c34c83c70b0518c616a917901fa0a2230dc2930902376c34f876c837306e405444b195ae14421d1c105197d0e4e1b886510d7a3352120c1e104810e1e0cf8eec842b0e1c10a80fd134617845388087072639d40f08d5313ad0e1e10a8a7101fa268c1d18a090592404c1c38a73156a0cc21d1c38714e60cc455a836b070e29cc198865124d60e1c539821501fa268c53881e10e82275c80c8a6106d6422c0978a651cda29621c3c21514e20e1c51685eb09620e8c1c944b18962293c1c38a2d0bd6268c10a8a711b5a1f843a48ab503c2368c5048fd9150d12c61c38a2d0bd6268c10a8a711b5a1f843a48ab503c2368c50486510a5a110453287e10e92368c504821514e2163c5298a61204a0caa1c3c21514e236b43ef8cc50fc21eb41c384b106f20dfc504838313ae0b548e8812f1d36298410a8a7114b212ec84b85e38c1e1a7c74c843b0a0912c61c383bb042a29c434e889b07661fcc6ab860f0a5e06848f080fd049637b41b58e4920fa29821c3c21514e20e4c07e83a286db34c46d34215842a299448a8387145a0db43d18a6f14e50e1e5688386842b08548d489d4870f08547bf436d842a27543d18a7306da275c1c1888686db0de41c38a09042a29ac53b836c870f085453587a314e6178c1bf8a65145a) (ReplayFast.packedGroup 6 0x26720c2c13702c226fc6a287e10ebe05b44d9817d156a41dc42d8e57149e183c2978bf51f6a04bc22791e10496073c0159051069a265209bc16d136604dc4df8547030733cc5fa413782da26cc0be8ab520ee148c3298183088204da0c1c98b10b6267466383830b1e183c6ad860122a614bc12581cf00563494828899482fb03c448b416d81e2245c0b089bf1a8a18dc4ce88f702fa26c20b4cb870835058629186bb01e203d44db8e7b083503d620080f181ea033c72680f102bd03d607889b710b626fc07a89b502d20dc40b680871b5a05843ef87e9136633143de85411ed63ae430584970c1e06844a28a4d210241ac6f48ed101ba2c4a0b4c9bf01ea03c44db867b0d8a39345c040f590b619ec3298d1302d205844d98dad0fbe1e8466280f1136e03d417a4161898228c46308e8b0dc903d64d8899d0cb203d489d899513760b5411386771362021c51a867d137e04343ef40f181e226d420786db10b61a0c3ef8cc502c226fc0c189b309823a9a0c1c40f0db61a0c3ef8cc50fc21eb44fc8ea105ee2abc2a085351ed612cc24b87f30c1e3e841bc860101fe29b40e78e7682c3103c07889b50ad226cc0b089b081e3060c4df840f0db603c433e87df198a1f843d6885b13f23a8417b89b10a5218dc4ce818506d634b44d984bb0a7e425c3f9860f06f2178c7d48dff025e0d8a0c2c9bf132a190407a89b28307103c0c086db01e219f43ef875311ee216c4d880cf0726024c4ce899515ca1d0c4c54181894e35620bec7df0f42331407a8b59132a262c1b5817c82c3197420786db1a16412c24b843b1a1d033e0b080cf0fc205e63418cc1010e262a067c9ab02f226cc25b86bb136a1e643d68447019e0fe44a2860b136e38d42f086830fd21ef45a08531136105e635e899d02f2262c66089750ed21f847c6899482f31aec4d589b50d2e216c0438683089607e44d88141163201dc03e822f15b617fa0b0c6bb136a05844d84169937a411425e89b682c31af44ce8161035223da0b0c85b0b5226cc2608e8b1d261a9c56d8f6882bf2e044db41358b1a398c2dc410b9a9e0ccc6ac40cf896e42d2064c52d06ee02045328e86817b196c3e185c8803b00a400e820a814701ec13c406d8dae48240248e1280732ccc57a8c4e806f14844ea402f9cfe151c77282a71f7500361b8810b1bb10026004813518e100266798c6f006e31b41f1800d17862c6c0188009017210bc924802f08aa3d8c37086e30abe167c3bd80a306623ec452d8c72806f0f9c211849118e638ec6389093221e2c6c01b8c3d19e631bc0048ae1019e00e444c91671f7e08b460a85cd0a3213ec63a8433122100e62488c73163638ec63880b918ee11d42e1800d178600c46798c6f00c600245f9818900da00e463482871b8d01b658d80b918ee33cc637806318ce0a3493f8d9e807312446398bf303122c6c05c8c77014a029c0258037187a33cc6378063001a2f0c00480390dc23654382871304c61e3463582f9079a09bc1d7873f182900e658d80b9001a2f0c018800900a500de01b804b163500de036813518e2158405e8cf318de11f40bf8063001235d401c8c6d0d9631dc1438c6904fe04d401b8b83007231b402180c915c20a4c1468c6b18ce3c6c1388469078a0b0a01cc13500da31c42b08038826b2c6c71d8c6d19e608542188c75090a10a42e78e5a80db01b463940a38efa1e1c22a8fb1080a13dc2cf83310aa501b6064800d026a3884248842307e2028c6bc806c8147124421183f11dba33cc27980a31f9604e62ad855281471a5405141358922382a067c00d1786033c068819a816702b47b7403798e202cc0068bc3006e002458d8cf318de3bbc77d40af89320852036c06d07ce157c638800d1786002458d80310172108c23a80af18ea10cc8b584a2815f01b41f38cf3221e108c05280c9015e04d42cc8416826b149423840af87ce010c7bc40a38cde4232036cc6d0abe31c401cc0091636097c017d2491ba60c82006c00d0abe00240178b8302be055c61e8c1502f200e4636806d18e202f40d787211b2a492458d406d805e2e0c0b480ae807300bc5c18169001a01b458d802f1706057c61e8157182a05e4006855f001231c405e81af0e4236546e6802f1706057c61e8157182a05e4006855f001231c405e81af0e4610cc63a84dd0fde028a017c03918da00bc60a806701ba0f9c2ab8b0d043902be006806d95c215ea017c135187a2c6c01780ad007231b4036800d0a4e157c004812f015e05c438f83750dde01c4229872a826b00340a781b5037a305409a91b117e504d62be8b1b015a012c02e8c71027204d423b825e827331c458d80ad0dda3bec12f41358302002438287130f0a1bdc09a827f070a0be41a283af18d500e601c80ad163500e6006816117e600e42af800901922c6c71c8c710afa30f409c861682c300e4006855f0012032406d8dc318e62c6c71c8c710afa30f40bf81af02731c7c377807108a63c3a071c2c7124e34ba006c00d09d9028e37380b50012372c62a400d801a31c4051800d18e21374636845b099a002458d803524921b8c3be840307c6097a051c4dd08ba31b2006c0c919c500260518c3d001231c42be80e3029e05840b18c15027231b40068b83163600bc056800918e2032467484af18e6120c0ca41398afa137427a886f00ad))) (q (q (ReplayFast.packedGroup 6 0x44476a43439bd20cc61bb8521145a2b4c444432b8b3e0bd4542412186d6130479b814702422fb4857432791ee369c48142b7856e26d2190c081178e3d9a022c97900890c2e08280ff02ae0c2c13ecdc104f90c7601483198b3a0c62034c06906250c6612b83138c023644302430b9c8600aa160c6bd0582350a072d0df01ca1932111c64f0cda088a179c41d008609f2178c8f706da240a16bc04f24390b3630489f68457109c214802904550b0e2f28214857303f413142b79b4e288a155c0fd13690a964a5896b129d0a760a181d91c221b948208f890c010a6607e8342852b18bc149c0870cfd0a3619d80fd00590a2e2938e7a8513125409c42859b4234ba13fc65f219d028e1bb80a284d70fac135426f86ee2c5a132c59d14e907e605281f882c300347ca40e581ca05820a4c14914a5098e01e89bc84bf065c17840058c3e0012080c5dd020108fe04e854e83f3029c7e141e38b2a27020dfd03f0c6a4402099c5f320f60cec33886510b1e0f5c6bf8e751c6a04cc2f68bf70c320fa46f741b7810e1a0a0d7c1e11569066e0438dac832b0dfc4bf419186d2380a0c3c2c50c9905663488f0282a70cec2f6414b814e114207ac6970d2a24d202bc57d00ad033e0928b2880372b541bf8a46801b1aec2a38c6521c203f407a801b233e033c00688010a8e054c54886751b8a02240a584f10ca613047da8bf51d622d0c39787f10631054e00680fd01ea033c00d919f1002151c1a18153030e0a940ac808911fd061e0a980f523fa2ad42fa415381fa00341a180f5019e006c8cf88010a8e054c2fa84f102b2078c5fa8eb1011211846fa823e82a7006c8cf80cf0a8e054c0acc09709e22fd414a8eb082a703f4006834301ea006c8cf88010112091a07ac547001a052c35d90c31dca1adc32192011db21802067c6bb0a36033c321920102b2401a067c51b0a8e033c32586bb0c7a088a017cf8709a5006e00d867521862004311802e8037006c2a38fbb0c86146c067cebf0a21006e0dd8191001a20042a3801b01160a9c2478fdd075d006e77286432402054c35d91c11dc9003640085470d7603d400681b7234606fc53380a8801b467c2a386bb001a40447dd86b70536032c067400d86e21aec28d800d200e3b92006c6ad001a4774278400d8a360dc48cf818701ea3d1c0628171032a143c2f585470296032c7f88c0f0fc6193c274800d0c9a006c18e4195a33e061c07a8f470a8e032c6c18bf5068213c207ac1870a8e303c3f186bb014e026c05281bd233e1294179848901e9061e2a388011fa206540a08187073e0dbc35d87e3181e066c64481570bd63fc488f86531195066e28d88291f85065635d851b240218f467d41878d76404417991aa830b08bc37a4179972213047588157238905b6318896a82d319b4278416186160472099d1650b7504c63308f5e825b47fc86f8fa6822f03f44c540f99fe6475a07ac3b911f2033e3218312807b215c42c80f1135603d44d984b7019e26540b6899d02c226d40bc87e10fd21fac3cc87ad0e221ef43bc8447075606140b48195007a14cc27e84770ac500f60998131007a1be43c286ff0e061c243c7873301f2061c0d48cb70ace40ec08b845d093e10bc096419583560f0c2b3416982d203d4078816d02f21f843cc844707f23df436d80cf133a26541be8f9b055607f44a2418789f633c42b1418581ea05844da89b31cda26c20b0c8f702c2195c067816d133a05a42c7899501e226ac07a89b3096e194442d8d610d021f843ef926b0f321eb43a98377088e106c1fc8f7d03022bec6a7843b131613f4572871682db05a40b681610726106a0b0c0cf137e26540b48161030a0dfc31b899c830b26fc07a89b3030a262c527853f136106164df8169019e26546a28cc90fc2183c3af895c819f033c7ec8168819f05a41b58185019e18ec20d40cf819e106a0c2c36b02d219444df81610a4e1a6c2c780f1135603d44d9885b1a8a1f8420d87990f5a111c1d583f901de3df40c0857f06d62b4c0b7812f028604fc7358323113610ec31f873882c305a42c780f5136603c44d589b502c235120bec58f022a07d41039255089e00aa07ac169021e03d455a416d94a205a2087c1690ca203c44d5851f0b1e112c0b6810f019e33f42b48c7913622bec0be410f81e2043c4da81691336183c4d589bf056e0fe444b89b082db043c0b4899b0c1e05b45298a8a82db03c40b489ab1362330c3f087991a060fe42b4410f82d2266c2c7810f0542216c0c2899d02da262c0c38eb50c4639fa0c3c18502d2266c30781491515061631b816882fb0fe419a8f6c82db05a42c7810f0496266c3078cc71a4a26fc4ba899482d305a44db89b101e226ac66187e10f3241344d48d0308960fe48938b8082d326dc4d880f11356330c3f08799209a26a44d9860b110e25120b0c4b7065503d60fe841a81e303c420d80f514a226da09bc0f110b605b44d9817d026e021c0b089bf030a061c0b48fb50a5e332c3078289133a0dfc4ca8dd10835061e260885b1dc60b544ca837f051226720b4c18502c226fc078817d156a05b44d989a9030e183c0b481f5083505a60b689b302c205f429184c10b1e12c422789bf0dbe14bc0788ab520ee216c015905102d22a2a0c3ce9920ee216c286844f23c2073c0159051132a18341bf8945170e) (ReplayFast.packedGroup 6 0x236003800f008f1ae4327801182b6057434d400f8cda193c031805d00c22e34503800f207234ac28585f91c49003e02e806300c22e3450381551db1001e327806300ba0184007800701f207cc0238b8d140e004481c905d22c2097c075853c8023029c0078047140e01740318061171a03e40088ba1228e0f3a008c063008e017400780111752001c07c81f303822e92008c00f00ba018c02380f9140e36145d080a7000e05345b281f3174a398c5d1808d00221b5c11a408d80ba018c03087371719004602e806300c22e34008808d0b86176c2e78b85174e0bec2d6821b16fa1b3c78686e1172a397c57640a781f2003c02381f3195e029c296848508dd029e02e8063014e281c8188ba10926018c02e8ba517523a6434f88df0c1222a2023c48b000e003c0238bef00b615e47438b6b1f8204f422485d6808f011c3378ebe808f07cc07c80070bf6417432780471d1a05047748fad148905060f9905d01f2001c007805f00ba2dcc5ba81c116dd011e0f980f90bf64174007837700b6017c02e8de903ee14b47d49189008e2dcc5ba817316de1a7c0778ef90281011e29683771f5237a404b800f00b6063409e8fa30056011c19041f7800e15e20e0c69f0382235c29888cc83e7001c007805f00ba01840f98199033e281c5b485fb1a56154a0f9c007092215520b8c1cd083d055619d8b9881f3003c07c805b04b237c47308bee81f3016c6f3825917de04fc7e04007806e1484007837700b6001c52f80f91ada13040b88e8b028a00ac13e82a9039a03bc0838141110a0e144da88450e8a213a0a0c88b070a217a07cc0fd000e003c07c814106ee016c031805d00c2112c5c88253103e2e3491b848681f3112c503400786ee193c00386b91ea1001e290800f06ee017c02e8061112a001c5b4918916de23a41bf8884800f05545dd809b0a420514003800f00b607cc892844f01f2095c0fb814f057a0cc20fbc44f00b614843278cdb0bae268a07cc37704f609e407c81cc83e7190c325864f0a91070644888bf06fe21f20aac14100b60554323850f16a105560a28141000e1484007837700b6251c0e0817503ee3bdc56980f903e62b9c0aa844f051107de02d806300ba085c0548d7f089a2d945bb8aed024e3caa07ccef705de0812003c521001e0ddc02d84c101f205c40a0814503ee4494227844d000e07048788270800f13040fb91250c9e148466d837702e2051404c80071f3e07344d1827d23d1001e2609125089e14841bb864f020a2b9c0f1825704f6001c3378b4e84e30ddc0e080a902ea041418581e322d107de1bb8171028a050426085211776084c09c8495038237a40ba810502a905c629081711f6a064c70340f98c9e3e3a007c3770c9e03e435c8f51001e03e435c80fd010207dc726827504e2182444f427180be018c1388e6a84eb182444e427184e2182442442718f661d947eb860910ed07de00780f90d7203f402f80631afe220c46288551fae1d8c72687b11cd622ba007c0f9001e01d403d837700b607b674e825905ba0d7c1d4818481f3003c07c805f00c6234c44a88e9118e07b428085350f621fec7f1887105aa3a7207cc00f0102234c44a88a511d2085424c80f906f20e0c1bf88711e7e221207cc0810a4203e403a807b00be018c0308c35183e30bc13a8271053e07dc780848d033e15620fbd18d145903e662484ad22e1003e1c986b9001e03e40a0814500ea01ec0f185ff0c0a095c6f1888881f30e4c35c80f911a607b602f806300c222544748885118e34a475740f9801e0e4c35c807b0286078c08a400f83ee0e4c35c8fab00f607b41d583930d7207dc13a898f02ae057403d8081001e23a402f80f91126220c46288bb06fe3bf207cc31d04ea193c02d80f911c219bc2ca83f50e5e1d9c27640f98cc2017c03088bd0c1214dc4468db310ed003e040831d02ae057403a807b00b604fc0a180f90dea003c707876714ee0edc449860911190ede47483b70773182445243b780be21b44578f2f11890eae1c986b903ee09d44c7808115050c6603a807b010200dc09f814304b23e9407c831d03c632520fbc3ef00b60e4c1d58b490d72055c0ae807b076e07dc18c87ed09d90c6603a8081063237a40a0844d113616021dbc15102ba01ec1bb864f04ae09c42fe802b199a03a432686850ce219bc34391ea87571a3473a439382ba193c66d4375a352067407e837486fb2f9441f43758d7e13a45d5836b06fa0dd4426437d90b2204407b838511090dd602f8061111e2024455882b10f23f5c800876103ce1d5c4578ae51bee219a0cec19d244e23920cec37d06ea239407e819d07262164031805f075632dc28084ed23ba22fa1d5c6c10f5e1ecc3d287651fae22d447083ab097614c433343ab9156024c43e439387260eac56888488757018c02f84cf07f6211a1c9c06300be39ac3d7879b21a620420cec19d116d0e1674f8fd6833b2144406819d1c2e22b20cecf4f1e921e7c43f8751033a43e4434437d86ea235446188b90976017c03180fd0a0626d43d987651fae288c0ce838510d619b484f852f06f90e1646b819d10d60e1445c438f81ee34f21c2c05f0a7e0df63da880e86eb46f4472436f86da2d248f482b286db09646c083091f12180a137c647098a1304261831d182609bc01543639322250c01b89a6868f)) (q (ReplayFast.packedGroup 6 0x43e02f80630286309a076c05b04ba00ac02f805d01da050c5b640ed80b6097401587490186001c17380ef00fa194c1dd867b011a03b450385fd03620a62046c05b04ba050c015407f801e14a43a480c305ce03bc26f805b00fa194c1dd805d00c201fc5c48bef06d6050c14e8dff06223c7203fc05b00be018c0308465183a18140a186e480fb192c16282e701de033413990ae808f030c3f587790e92016c12c804703b201fc06181e105d60b9407782c51ce60de41e081a11da1011e06183bb006e030c00787eb0ef21d2402381e1123e192c162864905ce0c5484240478e923f643d682e50c6a0ee4008c05f00c6140c462400f8ebe0554023800f113a004443c8df900fa3f6445740119fae004203ec00f02aa227402387eb0ef222b400887ad0e92017c031814903c240a4172400f82aa011c3f587790f5a001c02f806300ba0184735800f00fa050408788c501fa023412c82f5010e02045b58b8f047a2e22087c1e1027a03f4087413d9bf2112c3af87490f82001c17082e5027a0bd43199127010e38b20a0c06300be1eb4735875f01860eec0a0407d80c6017c3d68e6b0ebe030c1dd807d0283227c01b88771fae03f4424407d80c6017c3d68e6b028223140a480fd00f9052600380c305c202346b782f482831d7c003806300ba112c6fc80fd027a0bd4040841f010e2e9c11e8b98821f043c003400f808e1d7c17b80fd0b3e21247eb800e808f011c0ad88b3114a07c4101806300be1eb4735858f00b6231c2258e01222a4522023c8db0282236c3058827008e018c02f87ad1cd620bc3af8fd7029220820adc8b31efa0fe43cc8d03117905563f587790c1205540ad815d156a183441b415d80c6017c3d68e6b0ebe1d2406181e10c1a20bc07e881920b23f5c175881d1afa20820adc06300be1eb40aa8e6b0ebe05740f0815a82bb030c1dd8ab5118a00dc07e813c82b7114c3af874902b603f40ae90591fae21b47ec886082bb1eb43af80c300b6018442a883f00fa32ec0be884082b7056c07e87ad0ebe030c02d805f00c2215403e86510b1e081c0fa8fd91c022104757885f069e19d40c3415b82aa018c02f87ad1cd61d7c06183bb05c23f5c0ad88c5006e04f20adcfd9110905563af88af0c1a20ac07e884d1fae3f6443c41418c1620aa07cc05f00c6140c43440c3800e03e4438865f01861a0207cc007036e030e44a87e10ebe030c07c413d9fbe2152046c7ad0ebe017c031807d027a3f5c046413d8f5a1d7c43c8fd700f903e6003867b11b605b44428fd70571030e07e87e10e921b0c42c8871035e4162046ce6b10fd01f602f8063109a39ac428404781fa2062020c75d1b69004607e884c801f21dc7ec88a0800f23940ce8375001e225404680fd018619b435c80071186214404988ad139a2032003c00f01861e4407e8007008e003c06186b9000e225400887910126023403e86b901260e3c02040c3802203f40468895018604f444a808d01fa004407c80c3918621a442888cd01860b1c406903f116d03e643888e9070603e209ec05f00c6235c4358eb7117103e602f80630a0236ac8ce40f5903a183443240c390d20e0c466408b81ee1bca03ec82b0c1a2272023c8190c1a2122020c7ff00821e4430688068083017c401880d101e20247978816802301f4327800f05aa19c4020806300ba0554008800f01160d5c023825b112a001c1b5864f00c605740a8869b01ea0cec6468c45077a321a045c05f00c6022c03e864f001e0b54338804187ee010404680110bfa132c839407d808e003c008825b05aa19c4046800706d6193c02d8019004e050c6ff908b074a154c0a1805b00be018c85c86950a5a01f403780a91766281c61b80c112462c1c0948c0a80fb050c00c809b1d8638540b54041801e004412e82d50ce2193c02d8041229a009c2a8404180fa016c02180411efa0a3203ec00f0a56011c008867106d605cc1ab833b0f75011e023833b00be018c02e8c2702ae2e62023c00f0022097416a8671011a193c02d83f70bfa41cc06f83a3099500460078007011a03f419d82d506d60d840a18ad90ce2193c031805d00c231fc5c483f716c20544641801118b2030c03e804307aa3df402388cf1066079c4da40c380c2193c16a867100c631fc1fb805b04ca00aa008c06100c631fc02e8b890082004402388d7118614fc45c408d801e001c0a4883d0c1a2292045c33b184d003e44a88d3001e22141bf805f00c20d343af877322aa06a44084047987e3202007c00f11d100462318ebc801f016c02f8061001e42f40088047207241747f485fb184202341cd808b18122fbc02f80611892307c2b088d2811b0eb402d80a905f2017c0308bef1832399c061830f061a1f32023c011001e001c35c864f008e0234695806100be306c5f785f71ca23ce46048c17077a2252046c00f000e011c35786010b2a3afa023d0bd0cda193c2fd8d2b033e488428485548023003c33680070c9e00442fd905d1a560afc9104011801e011c109805d00c240e47f48197075e0cec5c4400f8d72001c327800f00220234003805f00c6018460e829f03ba018c02f8061183a001c0468d1103b61874053c6b904450236003800f0d7203f4327805f00c60184695808d183a30b486e85f9039e394479c8c111816308c1de8825108a079c44985f32035) (ReplayFast.packedGroup 6 0x1d2401e8da31ea9073e1018ab4830b14b411785fb05a101ee16d8e4480eb09641b5807504f6379c15e81fb00f60c2403581ec80f709641b5807504f607ec6f382bd00ce061203ac36b00ca01d403d81ed030b050c09f81848387174410541c192d2182c54c4171810205c20cecc5b1e55061e7208cb5152502c63d0811109cd025e2938cda80bb03f401e405581fa1062007c00f1fde4732007c00f0cf61af48ed84ee801f0dc405886bd114606f402a8097001e3f442a591ab07b63d141ef400f830e015404b81bd114602c435e856b001e01740ce86b503f248ba0cec6bd0a4e0dc480340978742405a02ac52711460dc435e8055012e02942a69007245d015654281bd01621af40ce81c10d6e152c02a41c191460e7c1cb89650e1a3f4403b8e3c833b1af40de8371033a228c4b28fd10a961abc16080a8830f06dc3f487bd181e14bc1ce83710d7a32e419b89a107ba070c7678186836341bc179419d85362bfa058c00d239901561b8805507ba02c4486419b859a27720cccec31ac903d68118fe309020e0c16387790ea21b741df83c120b2341405d817f01e9063674290588317062c16a86510cee391c744418b9cf206340c581b70fc21e643a48ab503c2368c0cc8a0b141a340c1fc8ab503c2368c6d882008333062c0db87e10e922ad40f08da3031a1e6450a8a1d21aa08520c6c18b156a023c0cc8529031906660db87e10e9207846d18200831b062c0db87e10e922ad40f082eb01de16348bf85ef2329062e07e8e79011e106a0c3c8231069000e00182d682fb000c366415d800635d20adc00320f10556001818a8293000c6e341418006150a09ec0032465044e0018338821f000c36840f98006435a07ac0031e9503b60018f9681cb000c25040cd8006367a064c0030d8d030e001878a802b000c00a40c180061bfa05fc0030df502f600187848137000c37c408d8006359a044c54b0ab9020e3648a4880ff065c0cc903880fb22d4870406380fa018c4f7893301fa26cc2748aa51d2e2a52031c07d13de2b0407e89331366018c55c86b90cda2adc03f8a3d139a159454a87491a5e416407781e11c9a3e2c1b9407f80c62ae47e38ac080fb2b04031881b1571018e56080fd136608540318a9507fe01f449990e521c6079c1648973074e288203ec0fd136627bc163821500c62a541ff90e31265018e2cf88c909d20a345608933154a13a455b821513de3874088807f147a2af4031807d09520c5c3488bfa80ff2b0455b859f120a28843c8823680fb2a9449989ef02222b0470e84e9156e018c2548317180d018e55b8791144224145688a3c80c3354c4d9405f92e6182c55c405d8132026c63d405b81921d7478240499d1e258c7f5404781ee210a01ac0351cb900a66ea80e4802703f400940118c6a1e9a007c3970d6e02241ed40078a5a112c51884c1017e17547274003800e000c3f081b710e2000c3f08cc1000d000e07e800f0006001c0148011074e066c149865d117d004600780290006001c06183bb006e004434040298ebe030c02f8029008e0df442040478052000c3af80071fae3304430402980061d7c00382930cba213c7eb887c80231eb4003862d0cbe03e2007c0fd0022003c41e885903ce236a007c011001e182c46d401180061d240038ab503c203f465e8858801f000c3a480071032416417282951039000e00180fd10b1000e001875f1fae2212001c00f0f5a1d2402f8063008e000c024801103c20bac17280ef0c6a3ac4014860d0a06227a014c05f00c600a2008c0490006011c00787ad0e922ad42958d4900b60174008405b86d6016c75881471e6e041407f90af1c8a00aa024c003008e003c0248ab500c201763058609104d01261fc82e10e92016c0f081d300920bac82c80ef00fa018420680f500ba020c060852b06d61cec86d8dff168e0c4a02ec007010e16dc031805d19e62e9a03ec0070e920b9431990590f82182c2d880871039018641b860d1141000e023800705c2003c3a4805d00c2000c0f0905900fa10442078adf0c42043c5a48087171e08ec5c4407d801e1d2400181e105d603bc06682e50c6a016c294804709be3ac42628e0d00f900fe222863f0bfd000e0078529008e1d2400184111efa352401f844b00fb1eb402f806300f900fe2948749082235243d6805f00c643bc01f8eb100fb004430580298a0620ba001c05b0e92003c03e8653000600a40138fa90aa21764763400380b6003c00385290ebe3f5c3d687c100be018c02e807f0c6618d416380bd04ba32fc0768f8b0ece043c1fc80870226023400182e30b622df45b388c50bf60d5c2828b7f0c362dea046c52900b602f412e876700be018c046846517660b8c60840ed80b602f412e9048817b0b1c319805b01da050409e8bef01ba00ac55a80bd021d050602d805f00c6018460e860501ba1b9209ec05b08ca3df408780bd2091043e09e800681db0b1c3198529000e016c7c580ed021e11943b380bd027b0bd4436410f80c6018462e82e3179103b602e806116f20b8c00140bd800e021c02d80250e5a16741148323041a238430780bc80ff003c3a4805b05ce03bc7c5807f197e099400382f511b501fe00787490186001c17380ef1f16016c2948653077619ec02f806309be01fc12e802b01da1194087808d0532021c7e685f51871)))) (q (q (ReplayFast.packedGroup 6 0xdc35d80970d021f7c006805b013623c4058896e813700dc6a9865f0d021fac3bc87e10ebe1f7c006805b1d0a026c05f8a1b016312ec05840bfa49e444401b409ba49e44444814037959e27dc00380fd070600dc04d82c701c240dc7bd8f350fbe1fac0918cc50ea6018204dc9b511ea40da01bc9f701fa00dc7b2897b0abe04dc46c8cc1058e0e0c3f087df0fd61d2466287530ef203d48118fe304fe44241e086110c2636a40c482ad02b900de4fb8f65000e03f410a809b0bce02fc01b8acf070603846ad87df0fd608d466280f5026d02fe04d800701fa04c4567409b9eca445c1bb852b000e03f433f87e10fbe1fac6628779017e3a040d0809b077e0aa406880e31372201451440e39a720ecc297853f0c1e0d0c02d40d1935a201450d409b8cfe1f7c662803700b603444dc809b135903463a08a1f0db102fe7b280071c9a03f41bc8a05070639cc4dc864b05b60b747c0836f2109026e29f8d3880c33dec6a9803b058e197c1818779206e331c1c18d5b1e6603d48848d0509020a1c0bf85c7041e02ec04d81131aa1011e240815c800f018403e800714fe003c4b580e10fc2011c0e040078c7217ac33d87a3042a25ac030807d000e016c068800f01c21fa43de87df0ea633143f087ad0cbe0b1c18180e301da2b3c29a8d5d017d03b63a490590ebe2b144bb81af1445038e10a896b00c2001c02d80d115860d14163865f001e25ac07087df0ea60c0c3f487bd198a1f843d68acf017f14d48ce8f6b0a823ae483f838b0712481424d813d017e1ccc38c8dfb0a0213fc25f843e81a3003c4b580e10fc21d241978da71ef6016c4b589f1138e20e429a83650c6a0b146aa400792d601f4030800f019a03843f08749000e369c7bd89c714a62a12003c00f12d603843f0875f0fbe147403e80ef1d62001c1b890db025e051c2cb896b0cf60344071834b067d038e3068a0e81c335145b14007819a003c00340d1854a366c4a940cda49e344a03ed1cd00c7493c88f40618bd625ac4db404981ee012202dc06100b601f40318ab71582018c2a980cd08a6085402d8499154a14dc1a084a91935018e499805b06820dc40de80630a4e04b427485eb15de40b42d240cd95022b4402d4063a49e016c030871d0d822ae40318cdd042d018651e80610401018e305897280c30334305893300c2018c06882c7070640fc552406180c2038c55b4061952a038403089ef126603dc80a8aa481c3182c066c2e1019a03b41dd897306ee390c070828d00b5033649981710352018c06681e113de03ce16383830e9503360768171019a14ac4b9837701c2018c49983bb034a27a455186f301de03ca0d2c171126606a4031853711a227ba0b8c0ed156d03ce304817114f103360318933019a278c52a89e881db25cc927805b0d7e025a070c05b01c21afc14580e11266167c030894901c6259c07b901512d9038e274805a81c324cc2cf806100c603844a48971058e0e0c81f896c81c324cc2cf806305ee03441638383156e06a481f8a79213634ea068c06113dd03361638383019a038448e80e30eaa1dcc3fb8ea51a0a0efc1e08fe321060a0c29c80ed09a203447fc40e387061d243af90591a5e038c0f080f3034a0efc154826d11da0ddc13b8d4704b2240a0d2c1ab034a0b1c3ba87710eee1d5c66287bd1d4a34148119083240a0a4406140e39a5e03cc82c803b03c2202c1c18665058e016c46886fd1d9a0f0429d81cb0eea1d5c752817d097243f42d3858b03e5038637980f7152903361c188c1152e24b474b90f901ee1d1c3a480e3198a1dcc8118fe3077e0f04148817f090202ec0a0406380c6016a030c05b157217cc55c80cd00c20eec02d8df70d2a41ec099924f1572232402d867105aa163c71a8e7520e63b9c07580e12171033602d86bf1bee2ae2030c05b0d3a018a02fc2c903ed016e030805f01fa26cc0668a3d157e23240308ab9042606dc51d87e114421d2416482e503c2016c10bc6091501084e55f806115720bd411b4061956a2afc03089ef036e1f843a48a5101fa26cc0e783d703c2368c1758a2101de081c54a80f71265081e1b581f10a5632fc8bf87671d52164c706406181fa2afc55a81e100c1052e2c783131e16052c30c40cd819a081c55c420b800a14b41b882270e2a334443a91351a3205bc1cc8d64840f081c55f896b019a004a103cabf12d6021c10380fd001e2b0442988810c16446c41881e11e81081e10382bb019a09645b58236840f017c066c0cd040106be1348348819b2afc36189ef019a2afc36181af13dd08161b582d50dd20d6c7c291d080b7016c530420387fe0852100c0fd136507de3f587790fc21d7c8aa8db524e644ca0fac0bb011907ce4979209126103368fd8334818302ec30a876f0f6e0304066804f05f904c634e8a050cf6098c5138dbd026219ec5218263038f1b4c513413193ee236452181c703ea04c41df85c503e507d632c85e10cf60aa40fa828103ee270c37e870f090207e605d817f011907de2f0820d0b8a36740f08af683eb19ec70d91230ec207843ab90c91b39071e32c8acb0b2a071c692824b0c02183c57b87cb1385071e32c8f5f1ae635047b08481038e1cf20f9c7750eae431a0f6c4310429016e077805a83bb138407641af835e1d020edc52d1d42103c10181f11e5a38320e9c1b70fc2) (q (ReplayFast.packedGroup 6 0x167c4538a33002625aa003c007021e2a3c007837703b64732003c161000e01746d682c903ee446a003c007021e2842003c161021e032c007800714ee0de452780770242016c8058a7a82432ba409040778a5e0da42918f1514fa15fc29f80fd00ee016a003c59f000d05862cf8087000d032e065810f01fa167c0ce84008197043c0f740218a52107c09e83691d0e09540108f670262032c190402188120082087cf650a52003c069c08108e1017e5748a3a801f182c02f800f130a196433d80fd04c625ac19b81b70fce1f143f0875f0e921f7c043816d12aa48646d1860912c2034c106822717ee26042c285ca81a700ec17c8009039239c470d812f01a60de408791350b1247148db84bf00b50536288805a81133ed402d405f8c16167c501808900be0caa08ac65d144902268e68a35011233fa02fc1b70b3e03f408a81d31eaa2e0402f8984824340640904115a39a3d9410d8b5706d6149c67f8145026215fc5368a4d2102045403d904902dd04560a1835703c643b2062c2f910c6284a054c3fb042902668578e9c8113149c235407786d6051c2908ff11f9e439a032c0251fa501567ad805a8087398408a4041808235da010c41107a100766498c8f09f63092006c00d00ca387c1f982350b7246a403280211dba152c70f80fd0d7e33cc00e8183195500860328edd046a341c1198672801b00342748417004219b402186bf1bee3ecc02a4021801a03f439584e91a0201942b7820902d50036006802116a90036336806500ee0264044802110f6152c2a6800d015239a416940a980ca15bc07e8fb3019a01dc04c84e9004221ec006866d103e0fa43128d4f018a067c0d6407789d2008443d80650ade152c2a6800d0cda03f405480771ab23ecc40f83e9018a05ac0d68ee90a16163c08940c594ae08742c780de80cb031482e866d1f760e84032909f23520cf401083c706820864117412d87c2090c13581ca818b019482e866d004213a407e86bf0a4e315c0dd8d8906d6441c118822e80df124c10340658cda3eec82e866d0652424c68383070259008627480fd004240b467040218ad641742448fe90cda3eec2be80fd00de008403283331f66081a037c1e70cda15ac82e8489235215d42be84e9001a1afc06281fb2436413c0ba816b029a05847748d0100de08ec19d8aef03b1079e2b5905d091219b47dd83790aea15f410a84e9001a03f435f823711ee095c0628a91209e240c0fd817502d604bc0b08ee9237e3634037876103ce1e6c1298d010475094e54c82ed12310316336856b20ba122406285750afa07ec129817484af08dc336856b1f763fa42be91a90042119c90f81311f662ec411dcb931ef908de336856b20ba12247f48fbb0afa1afc11b802100ca25941d48210804305ac010806712c908de336856b20ba122406291a91f7608dc2ba857d001a1afc0fd84ab02ea05ac5a3836b029a099c7048aef0476417a129c36b1c110316451922f018a463a11bc48901963d1c67242358be24382104c66d0a4e08240b0422d960a13ec59a422986ee4612044c00d0a9a02220c1c66d21c208440c185f10a0e0d4c1218ccf1a55084633680fd21c2141c10341fb8ad603141c884aa83b323ac47841ad82d6084427481ac833f41742a58d2b033e00343368e9923c23bb41cd83511a2a3bcc0374191810209641598de7147607640fd82b5215e0642111c00d00b501569278054812f493c04b421ba49e4442037d24f00dd085e92787308427493c66d4207a49e166a100d24f0459077e92781de83e7493c78e41dba49e49aa0e5d24f1b0d07069278eea837b493c71241aba49e0d620d2d24f063504069278100830b493c1e24183a49e15220b8d24f1bf905769278cdc8297493c72840dfa49e037a0a2d24f1c2104f69278e828263493c2bd412da49e391a093d24f0ae1044e927864c820f3004626812716610416517857921fd03b604d8f6481c711c424290a281c3105420683d70a56485407f820704a205140a5409b800e195433d829901c2001c1eb809b01fa038c20684150b6e03b490a80ff040e424c8f08f0d19a6091a076c007013616dc83d40e3800e02c471a40e194a2001a068c40f24da27e401f81db149a11247d481d91bc2061439c40bf93ea076a058d0e92205026e55a800680c3147c02d400781fa001a01bc3fd0429001e7b2809b006e08542f4800705ea02fc0588dad0fc21f7c3f58749198a1d4c3d0860b0c123c7c0688ea51a5e170403040d191ee26941a38b5906c502fe92780370136473435d809705ea182c304836717e2024c4a8834712bd02c601b82f519f1026e01b91cd000e026c00682f513da026c8e68f6501620dac7e7856d236902c601b809b1eca0bd400380b11ab614bc0c140b18c12218a04dcf65006e08542f480070162041c17a80bf215219f43f087490c12026a05fd24f006e02c417a867b000e473404b80bf19e60db205fd24f012e1aec930826f020a03fc0f1831d020e0b7c326867919e62c02058d24f042a001c01b80bf239a42a429385e90cf60a6417a867d0fc21d7c058809706ee0c74930812d04de137c2bf920f02de0dbc577812f11f6240c6cd890a817f493c8e686bb012e02c617a90ea8137272c4cc905b12ad00de0038a4313ee19ec27980fd006e26b447b8347017e264a01bd24f0cbe) (ReplayFast.packedGroup 6 0x43c0b5858f021203f41318ff5013e04bc7ec809b05920ddc29591dd00ba076c07880a305ca0b9c0f080ef1efa05bc0d0803e8147048429887470e9e1eac3de821b08ae158a04fc121021214ac1bb91dd02e204540788dbb030500fe08a80f102d6163c0bc840d02da00fc09b8d3a812b13640a7821f0431007600e81f70c51021e07184a880f7192432284930bbd01d60a3805a80cb2c7c03281f7014a1094645406598822c7c3e8812902322f3a031cc3b196613ec6584043967213ec59e403f8cea450c089401980d20ae4021805f00ea05d401f80870a5a027c03e926100c601940128019004e06b4077828480cb163c1b589af012a17bc224840b00f500fe1b5806520aa018c04f807d0086498402f8075019605d42c7863b0d8a346c09082050a7e198c01f83f91a41019603280a30086498402f840b09e606045aa84a50409028e02f804300ca4984318836b0286025204fc07502ea01a4049805f00861b142078b5506d604c204cc06b03c502562c78e0d0b7e104c01590af033e0974855407b807e1ce203ac021021501a606684f280cb00840844063828e010c0e4806300d6025404e809f01422d5c11d80cd0ab1018e1b581c91e2a0194034807b00c601d432581cb06ba0d84015829f218901d60e4856d00b501a60e981d7047501961b581c91e2a010c034806503ae08ec0f184951bb901a61b5825b06c20d7c324925080cb0724031836b00f601941c68b5f215e00ac1b0803d17760e1a032c6c5036606e2021c36b03b6010c2774063839e07540f14043946a010a02fc02102c1010e010810b06d6076c010860b000e0344084402180ea06140318021027e050c0218069012e017c5ab910b0d52028a021c18500c6010c0108143027e2d5c2938fd906d609641ad923b0c96192416a80971be201941b790750ece3f0473240439ce6061401082d5028e04bc0318b5701321ebc3fc804313b210ec3078e6b017628dc811810c813334740c282cf04c60b14010806320a601965ab8319056500861b5908f030a018c5ab8fd906d60674121809917da00840328b5704b21bd41538e3080cb149c07f80648043149c1b5808120da0084093817303a203fc84e4099830a018c5ab852706d60944040906d01fa049c0b9902d19d638fc04c42519fb205aa121c1851fb206d4836816a833b192c74e41859fb206140b540a381461bd20c2c259010214b40a28b6b0d8a06140ce421f843e326211dc1470392079a11bc69d0136006c07e811512fe098a11ad0df00b5062e0c5891280230044691422f967e2cec585421f993613ec61440e9811e135c2c6866f022614ac2c6866f081e103447185e1043e1a5c7ba90b309b603a4128421f881a1fd210dc0f1196e048210cc1c7029906fe29b8383037d085684c87f883373c7c0cd421389e21afc27889d70d25064e0c98f98841b01840ec81e6841710dc10a4209886a08520fdc439042907de217821480a3014410a41f3885a08520f8c4f7099507be27b875a80b7144c02d41e78a2a016a0f1c51700b5077e221805a83b3112c02d41d7889a016a0eac44f00b5074e2a2805a828f051c02d41cf898e016a0e5c4c900b50726290805a838f147402d41b78a36016a0ccd0030331067e0ea819e835b0dac6ef41358d2204d20bec04d02f9067e10f81d6833b2c741ca418b8b3e1f6a081c66b0205001e0038acc8307001c49f401b800e006a0bcc00711cd05d600383ec82db001c72c4109800e04220b5c007227d05860038c0c826f001c3594121800e2ac208ac007148d043e0038a8c821b001c4f3410b800e260a082c00712b503c60038ac681c3001c52540cb800e2b5205dc0071541026e0038a2a810f001c4fd407d800e2a72034c357206500f67f8805a800f3d9404d806900fa10247dc8f6500fa135c0348f6500fa19ec00384f31c9a13742bf8ed0800f3d9404d81df00d201f420484110a56032c043914301fe28c4089805b0b0a00f4003836b028a050c756400781c23d9404d81b70fbe03f400380f1144e0454555403d80d23d9403e84090822038401e914d017627fc070803d1eca026c0db87eb0ef203f40e98a0304da433453f40bb81c2001c4bd408783be07cc16a830480fb01f48e6407986ee020403c407d80d2021c06580e1000e3d94034809b12f62aac08580e1000e3d94034809b036e1f7c3d0807d159e0b5408280bb159504167b2809b036e1f7c33b8227001e0434076c4c100b5032e070800711b902ee89d817900b5021e1bb81311ecd01a67b2809b036e1f843a480fd00d219d40438ab507ae163c0e781e103e232fc08982c505ca03c2043cf6500d214ac8e686bb00ef084c54240699eca026c06580bb00ee001c01e80fd1eca026c0348917010e290a070cf650136032e0c5910280ef00f45ab80cb1eca026c51d836b01fa2a1455a807701c2041471a40cb9eca33cc7a1407d807a3d9407e8007026e290c0e38ace807b00f47b28631013500f67b280ed0caa01f407e80cb036e1f843a48337150a00f47aa89f51b4e03bc105842a8197032c03e8f6505d214a441640cb8d3203b205dc007159d011e05d8287008d021e0db87e10e92368c3f58779010e36d480e92730f7101de12e919080d3001c513405d8982130c323806904dd001e304800680273ac402d400f89ca044a003c007021e))) (q (q (ReplayFast.packedGroup 6 0x18c4ed413982a6001a09bc063140104c603189c4824f018c18f412180c6218a08dc06319cd04666fb8006822b141c003405980c60162089d1a9000d043e0319146821b2eac003410b80c63b12084d05d000d041668380068203018c76140ff80c638da078c6b9000d03ae35f800681d31a2c00340e78ce2001a071c66f000d03860318a3881bf018c51b40db80c628ca06bc0630769031e03183b0816f018c52140b580c62422059c063120d02ae031899c814f018c4cf40a380c6274204ac06313a501fe348800680a71a4c003404b80c6256201fc063139d00d60318a3e8067018c52440318d1a001a014c68f000d000e003801300061a445f04003800e018c001801306762bc40f684ed17b600fc1f38e211cc6424c5ef905d014a3b0c05580688007001c031800d00062f34009833b15e2012c05b869117c207b45ed910f07ce388473185c321262f7c5008be302aa2f62001c007002608f400184e915e22f8405981ed19e62f6c1f387d68007001c031801304662f1411c8bc1047a2f8401a86e10d9e3cec5f180a3067600c408f92170b4205dc5ef8bd9000611f434580290bee2f72018c00700c6004c1198bc504722f0411e8be1006a1b843678f3b17c6071419d8baf0fca2f646b58031008a031c04a403180c6001c009833b006a1b845d78233178a08e45e081c50d9e1f945ec868f0d162f7c0188033087a0d140298bb51db20d545e5929d0b86029a029cbaf17be0624389870501ae2d3409d8531126d00ce003806301fa004c47b8233178a08e45e081c50dc21b3c3f28bd90dc61c9c3828af1006608c403f83a9228a2ee45da82f1064e09841968b4d253a1d1c0f584e1249900c600380630312004c1198bc504722f040e280350dc21b3c3f28bd90e260cec1d8910b00d20d140cb8031176900d600380630146004c5788239178200cc11e8be1067600d40298bdb1cc6029476180ab823e0112051c063002608f45f088e304662f1411c8bc1038a2bc405580b51772028c7619003012a2dc45d78bd9176a014438540b3800e2bc4009869117c207b45ed8159221d02b60318db88147018c0638198812b018c729407180c6261c4c4405b800e0cec76f9217046900c606b813a8027001c01880710be600c402d80131922062c7b38a7e80e3324406f8c9c8063028c009809517a62c940188007164a016c038868d0be6105c229814b01662e6a038c007164a016c6838ced07ce01c45cd8ebb02ce054406d407180c602b47198dbf0dc60984377807108a638a414b82488147001c00980a30d7e034406ecedd18ad034600385f10425028e276801381a2001c274801314ba341c051803e8027001c274809500263f2c051c05b00d2028a04ac095193a037426e8c9101bf07b459240dd800e025407e902d084e19bc34986bf09d903460038cf309d2016c76e90e1121e326a04ac00701fa025464886890d1a016c2f985f11dba3afc64d842909261ac406884e9121d034693a818a812b087404a857280b733cc02d4095800e1a242d980de80b70344623805b049a058c04a856f029e036e10f81e6812b018c0688c4700b609340b184ed1d86136404a814f0326078a02dc063000e0344623818f22ce046c01380e700b613a4761842280b7034462384ed0ade15dc02d8cf3043d034607e8b250252168c5e980db1b8633cc8b38ef5043e0294044902d084500fe710803e819b13a400340cba1c2001a05fc33b000d02ee887923117a207dc5e94075839201d204cc0dd02ae07bc0ef846c80c7026406684ec8087018c04d80bb017e07b40218b08817f32a427d8c30817701cc0f9822c8137026c03981f3166d026e59e81ed1959018e1178c3303ee018a04cce17000d023e4d8899d137e06fc4c5407d800e03a436b4069803224ac49c40198a7e006202fcb2119262fe45cb87c9192d006629a8924800f017c8878007011e006202fc0071b62006200dc06701310066003801b021249b42c78019017d00fe679805c800f05ac15c81610136001c0ca807c800f017c01f806901c208dc03480070c16041204dc05f0135010648080410a5e14fc097808880fb032c01fc03f02c2057435d84f2800b001403e40a38eda326a03ec52901da076409c81d900bb03b410c402b9a3e2d62010c52f0079006e00d8109024203f4010809b00fa098c7a48182804b10ec69381d88037006c2f580248037006c0b0805d0196008411b4025803605840bc83c88037163c17b807d024212d4275802b004a16fc02e80cb0a7e006c3078fc90fee1eb427e843b0032186200dc2f700fa0484275802b00ba032c29f858f0bfe10ec00d8186813f03ac0f8401b85ee01f409084eb00560174065853f0cc61ec43fd86a5019a006c00c809a804b0bdc03e812109d600ac1fc8d030f2e1eac012843b208e032c02ec0fd00ba098a012c0190b1e04841fc807d1a061e5c3d0840b05ee13ac0159149004a07c40de816909c6032a015c5250b1e0f5c11181d9013e032c74c860507f2102c20986630c1e092c6818797198a362c35086a30a5e08340a6812f039600ac12e809b003639c476b8262813f076474c858f0c0a0a842df80191e15017627a818300fa00fc35d8145013603dc4cb8222801f3e7c00780ff020225f201fc03f044613ca01fc0fd04c6006404d82c9007e01f47a68182807f) (ReplayFast.packedGroup 6 0x1b7417f801586f2012c4ec80828017182c000c001016e183c74c85c31d7d000600080b100160b1c3a38d1d0ea60144682400b92c64162000c001058e1984005804d009e171c10785c500763a940288d1d0f021efc82c8d2f03ca01947b0801509c2062406c915d02fa1c1c25c8078802b3d84297905903ca03642598d2f21f2049403a84bf002a18343bf840704150196000804d00a2347484340518cc2184c3088001009e171c01d8ea50b8a0e0c16387750ff20f041df8fe302fe0ab407c85d30c1a09b4172874d0e8e1e0c36a84e101b2030c3e78d3701ca07ea01dc383007501361c182c71a0a00ee3aa87570e921dd4834400b80020b1c01d8d050016289a01dc383058e184430986610b8e01343b0875f1a3a1d5c3b98ea5078236a401d404d8cc2184c3088001009e171c02681af144d013616382e501e61f7487a8bb70e8e05fc1568d8b0daa036427080c30352050427c8d9b143500ee1c182c70ec21d943af8d1d0f7e1ff43b98d2f01aa3f8c1e081dd077d002e3aa87570e921d7c3ba818c8003000405b8a510095000616386130cc20e0c01d804d0002002c04283030fba1d5c0f587750e520abc1df403b80ca0e0c16386110c26198402f8d051d4a171c10785c500ce062403087730eea1d243ea878105ce416406a803b03d61c9438280bd0192457402883e5041501861e08061077d019616386110c261984032406791a201847b040658706019c52888f310760192033c38311b224ec032c05f102901860bd81f480bf1b743ab87fd0eea1a941e081f9077d016e2c382c70706198417f87590f8a172a02bc2c70fee1fe43fe87490eae1de417391bb1d49001602d8004808f03a4002403180fe0012014c0290009002652e80050012011c0148096804f009c01881f303ee2cca018cb2f03da3292013cc9f165a01cc650400981c6011c2b7857d0aee00c400481bb036a03342ca8ff3004e015c1128cf31cfe181c11d84210086027c0d5400980ce01ac0044057800a165405f80fd01c6009c669821721d900c60028047037606d42be80e3019a00c4014841710f6015c7f981451d81015e0ae8416808f00140a980bf006200a40718057008e05740a2852d1e2a3b0408d816508e60e040964047800a00a401884ed0a5601da01bce97155100ce002802902b900c60028029006203340368591028500c60028101026900b64da81311b1a288a013c0e30b2a3362011c6270922042200bc0bf00090036002860b0b3e1a7407e80bf03362534439898b012a065400689c8800f03cc87a87dd05462edc0bf804d008d001600280230142108a002c017000e03c400280fd023200b200fc00709d9005e00f8005002e03ac08c8a85002e001407581151d8d007e0898017802e00141138a5d24de0914355801f064a33bc83382d912fa01ec08780d71e1a03fc717809d07de175a00fc005002e089c013801f006216540d2401f800a03f404e801e80630014073832501220702013c2010009007e09c802c802f005c27680050162039c0998e751c6a0b542da401d9e9e058200bc00501ce03f4571802d002e007c0118f308013010c0f34005800a047408f80270011004e6538073166100260528422800b001405880090025006603081cb0299004e002801303fa02c41158429015a091a009c00501623ff483d8fe6801316342dc800900be381403e84dd003a2ffc0678bd6800b00242768033001203f400988f7003a14a4002803111fa24ec05a860b003223bc09e81951205006630589290a6e3d8487a8a0911e5001600980b511fa0024009801d0a52001401980fd11ee00dc00c80ed014d004e002800900a603f4019869d000a2bbc2b98c43010e004c0fb8edd08523c445938b2b026e1a7c0324087800a48c203cc70101f500ce0198005019500ce019800500122b244a081a9156627f40888be700a704042144033806602dc078860b0c12012c0ae80da806f0b1c1c190f51ec209043874005800a2974004810500a612a401b8013015e05644ef82c701b60e0c00e903f14f9014e0718a5d00a61a5400480d301c629740298695010e01e45aa80ad1cc501e652e80fd048e092411081c280bf0024276403781fa12a48908012800b002452e8105159200dc07e89b5150627cc49b8aa902420b1c8308004806f002452e80fd01c6014c34b8695150627fc040803700ae11cc89b857307d2053c0d840378102121c1148078803b12a45de80128013034488780d1001203ac91880dc8013034406680fd006e00248168426801300242be80d1019a001c058801d19e610a4236813715d6062c645401d81d6052a004c57d002615bc293803700120544679801d03cd00de2be81b50ade034429380eb00a6190c6798427014e009c021815503dd00262be80130ade03442938007016233cc1948427045611b422c83f1001204ec09f80a7051e00dc0fb80bb17f2049402f40d1819a034201bc0cd000e2c84593853f006d05860d480de824300d41c189f2814f33cc76e814c80e301c44c680a6818b031409089e082b344bc564408f8a6214fc564406380c6023a006c0630321001e006800682af084400340c580c603120aacfb3000d020e031808282a7018c801414f80c607320a1c7f5000d015e0318056826704cc0034135826a001a036c06d000d04fe03182b08277)) (q (ReplayFast.packedGroup 5 0x14bc1b59091028e01d411f864b0215005607e80aa8027000c006800f01fa26fc4d589b10156265425a837f002e262c0638111005644041658103036e00142978585175a00f42de400d8006006c06f80150026005c00680490145006e009801d0036005c4f9401b8036004c00b89eb02aa3d244e4401b8026006a00ec013003600540098a55002e27aa00dc003002e279200ac013001e005c4fe40138006004c06f82c720c60382009c003001e004c54980031a5e1d3c3ce87110e8e1d4c0888ae51d4a04ac50b801d06d6043454b40139a5e1d3c3ce885d0e8e33141638f4f20e2135425982c7001e004c0db801b006a080c5598a7d15563f8c01089ae802700dc0458ab2801f007c001c0030052024a001c00f000600a40118156801f032c001c017002a157c001800900a5000e0168047000603f410b8e1e800700c400a80c70006135c26c90df01da009c09380590a62026c52040038a56011c01880fd002a157c0638cf300ba081c052811f0006003c26e8013008a01a465140138abe00bc0348012805f00e408380730ac22c3a007c031004d000e02380fd19e6081c052811f014201bc02e802f0062005409380590a62000c05780c5001e137c04c8042801f00c426e8a4100e62bca001c04700623144602812300061374007402f808e03f410b8426802b00540668130802b033400a8aa8805b03f40238485040d005606682ab019a005488e8a231592198c01d8041005a198c25d808f1e521a9431587f8805b2b24170803114460224097802d049e46fc3b087650eae1ff435186a5090200bc0bf815b236627ca01dc03f0166418440a808916b61d5200ac76d01da071c29782e11592198c35287f70e920adc0778e2109bd000600b802f000202c400a40358152438a017c0350002005c08b88fd0c1e294474c8e751c6a07841fc81ff081e07644f284b701ee00ba01ac001002e005600689f6800303f400a80010155005600080fd0d3a23dc1c182f90b86018c4d889b5022203ac00890990a5e14fc3ba81b707820684918858280171a7403140018076002c34e860f002a00ec1638661006a1d543fb830101c2000427086a4800300ec00080350fee1984163875501c2161c926874705ca16bc6d288150fa6037c06680b2806b00ec000804d0dba1ff402580df019a03846d2803480970b1c330858700961f52026c03b058e038440a80b4809712d4070403b80761714027800b0002184430986610706017c752806700c206243b987750e921e0482c8d2f03d216bc104820b017204940a4403b80020b1c01d8d050b56016a01dc0010586002c2c382c70cc21a7430785cb0f8e) (ReplayFast.packedGroup 4 0x31000a000c00789410abe03f447b80090002005c47e8963000d000e00b80030016001449b88131242003c4a08009000203f447b88fd070639d40f090f50a5e246c71a83f9135e24540128018801729440004009800a02d2000c00f000a03f447b89410002005c47e4001800624ec05a8921070600040778f2b0a5a29fc1bb8ed101020dec0d0800902e6240c1e0893d028e19a43b84001870634bc3a38749198a1d4c3b990231fc63a941df83c10002120414381890181001607e80170006001400680f7001e2a7c0018005001a03dc06f800b13ca00447f68a928023000c006800501ee037c02b902300022a6c00480f50f5234e424082c7116203bc3aa87570e921d7c3ba82e507820efc0d181a7050e02345498e8516b2015450a400b8006001400680f701be0e0c4f24005801e002c002800f002e0554038400580260be4007800d01de005400d89b1022226fc008853f036e001402a80c717d204a457c401b8026002400789bf137626c40008111042a3c6200ac9b50026003c17c80628027005c4c5400d801a03f40098a51122e00cc009c00d01fa057c07e8013001e0034005c9b5137e005c0054013802e003408b8003001a004c00a80eb001e03f44df89ab13620e0c01581110022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25449 : (runProg 6 (evenMask 217) (s25449,get4 s25449 0) p25449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h99 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3984 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R Z5512 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z7262,Z1729,Z1729⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u78 Z293 78),Z4392,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1132 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),(R Z7647 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z476,(R Z4813 u76 76),Z476,Z476⟩,⟨(R Z1364 u28 28),(R Z6767 u68 68),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2319 u46 46) u61 61),Z3413⟩,⟨⟨(R u7 Z716 7),(R (R Z5304 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1558,Z6959,Z1558,Z1558⟩,Z2500,Z3654⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4199,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z947 84),(R (R Z5563 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1803 99),Z7340,(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z326 71),Z4531,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5788,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2054 u56 56),Z7774,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1385,(R (R Z6840 u28 28) u68 68),Z1385,Z1385⟩,(R u126 (R u78 Z2384 78) 126),Z3471⟩,⟨⟨Z758,(R Z5357 u100 100),Z758,Z758⟩,⟨Z1589,Z7003,Z1589,Z1589⟩,(R u54 Z2561 54),Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4259,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1018 84),Z5637,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1895 u53 53),(R Z7444 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z362 71),Z4621,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1225 84),(R (R Z5836 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2115 121),(R u126 Z3303 126)⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1438 84),Z6884,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2418,Z3546⟩,⟨⟨(R Z809 u76 76),Z5420,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7090,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2612 u118 118),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4315,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1076,Z1076⟩,⟨Z1951,Z7513,Z1951,Z1951⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4699 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z6410 u28 28),Z1288,Z1288⟩,Z2202,Z3351⟩,⟨⟨(R u78 Z690 78),(R (R Z5265 u56 56) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1498 u125 125),Z6905,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2463,Z3593⟩,⟨⟨Z864,Z5463,Z864,Z864⟩,⟨Z1658,Z7165,Z1658,Z1658⟩,Z2666,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4011 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,(R (R (R Z5529 u56 56) u100 100) u120 120),Z910,Z910⟩,⟨Z1743,Z7295,Z1743,Z1743⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u7 Z306 7),Z4416,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5742,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),(R Z7695 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u108 Z3105 108)⟩,⟨⟨Z486,(R (R (R Z4835 u56 56) u76 76) u120 120),Z486,Z486⟩,⟨Z1369,(R Z6774 u68 68),Z1369,Z1369⟩,Z2332,Z3425⟩,⟨⟨(R u7 Z723 7),Z5314,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1571,(R Z6972 u28 28),Z1571,Z1571⟩,(R u57 Z2515 57),Z3665⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4212,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z958,Z5576,Z958,Z958⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R Z7357 u28 28),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u100 100) u107 107)⟩,(R Z2876 u120 120)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4551,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1182,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1182,Z1182⟩,⟨(R (R Z2077 u100 100) u120 120),Z7803,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3246⟩,⟨⟨Z557,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z557,Z557⟩,⟨Z1390,(R (R Z6846 u28 28) u68 68),Z1390,Z1390⟩,(R u126 Z2391 126),Z3491⟩,⟨⟨Z777,(R (R Z5370 u56 56) u120 120),Z777,Z777⟩,⟨Z1595,Z7026,Z1595,Z1595⟩,(R u54 Z2572 54),Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4271,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R (R Z5651 u56 56) u120 120),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u117 Z1903 117),(R Z7450 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4640 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z5851 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2128 121),Z3320⟩,⟨⟨Z641,Z5214,Z641,Z641⟩,⟨(R (R Z1469 u30 30) u61 61),Z6888,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2431,Z3564⟩,⟨⟨(R u1 Z823 1),(R (R Z5428 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z7112,Z1637,Z1637⟩,Z2635,Z3799⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4339,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5693 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1968,(R Z7578 u28 28),Z1968,Z1968⟩,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4727 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6719 u68 68),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u108 Z2280 108),Z3357⟩,⟨⟨(R u78 Z695 78),(R (R Z5274 u56 56) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1535 126),Z6920,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2482,Z3609⟩,⟨⟨Z884,(R Z5473 u107 107),Z884,Z884⟩,⟨(R u65 Z1692 65),Z7193,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2680,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4039 u56 56) u76 76) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z935,(R (R Z5539 u56 56) u120 120),Z935,Z935⟩,⟨Z1756,Z7314,Z1756,Z1756⟩,Z2842⟩,⟨⟨(R u7 Z316 7),(R Z4435 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5756 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z7743 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u108 Z3117 108)⟩,⟨⟨Z503,(R (R Z4841 u76 76) u100 100),Z503,Z503⟩,⟨Z1374,(R Z6788 u68 68),Z1374,Z1374⟩,(R Z2342 u125 125),Z3437⟩,⟨⟨(R u71 Z739 71),Z5329,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1580,Z6981,Z1580,Z1580⟩,(R u121 Z2541 121),Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1000 84),Z5602,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1834,Z7372,Z1834,Z1834⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4577 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7835,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,(R Z3258 u125 125)⟩,⟨⟨Z615,(R Z4878 u76 76),Z615,Z615⟩,⟨Z1421,(R Z6853 u68 68),Z1421,Z1421⟩,Z2402,Z3503⟩,⟨⟨Z783,(R (R (R Z5387 u56 56) u107 107) u120 120),Z783,Z783⟩,⟨Z1601,Z7051,Z1601,Z1601⟩,(R Z2584 u58 58),Z3739⟩⟩,⟨⟨⟨Z159,Z4283,Z159,Z159⟩,⟨(R Z1049 u53 53),(R (R (R Z5669 u56 56) u100 100) u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,Z7480,Z1919,Z1919⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z389 1),Z4652,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5866 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3325⟩,⟨⟨(R u78 Z680 78),Z5224,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1475,Z6892,Z1475,Z1475⟩,Z2443,Z3570⟩,⟨⟨(R u65 Z845 65),Z5437,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1642,(R Z7129 u28 28),Z1642,Z1642⟩,Z2646,Z3830⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4359 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1105,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1105,Z1105⟩,⟨(R Z1975 u118 118),(R Z7592 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3048 121)⟩,⟨⟨Z443,(R Z4778 u76 76),Z443,Z443⟩,⟨Z1336,(R Z6743 u68 68),Z1336,Z1336⟩,(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),Z3375⟩,⟨⟨(R u78 Z702 78),Z5285,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6926,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2488,Z3614⟩,⟨⟨(R u84 Z894 84),Z5488,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z7204,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u84 Z2701 84),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5551 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1760 u100 100),(R Z7333 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2850 u56 56)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R (R Z5776 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z7754 u28 28),Z2041,Z2041⟩,(R u126 Z3209 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4853 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1378,(R Z6795 u68 68),Z1378,Z1378⟩,(R Z2347 u125 125),Z3446⟩,⟨⟨(R u71 Z746 71),Z5341,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,(R Z6995 u28 28),Z1584,Z1584⟩,(R u121 Z2548 121),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4232,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1843 u35 35) u44 44),Z7386,(R (R Z1843 u35 35) u44 44),(R (R Z1843 u35 35) u44 44)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z341 7),(R Z4595 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R (R Z5825 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u57 Z2091 57),(R u126 Z3291 126)⟩,⟨⟨(R Z623 u14 14),(R Z4888 u76 76),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1427,(R Z6869 u68 68),Z1427,Z1427⟩,Z2409,Z3519⟩,⟨⟨(R u78 Z798 78),Z5407,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1605,Z7077,Z1605,Z1605⟩,(R Z2607 u118 118),Z3759⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4303 u56 56) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,(R Z7502 u28 28),Z1928,Z1928⟩,(R u57 Z3019 57)⟩,⟨⟨(R u1 Z402 1),(R (R Z4681 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z6030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u108 Z2166 108),Z3333⟩,⟨⟨(R u78 Z684 78),(R (R Z5244 u56 56) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,Z2451,Z3577⟩,⟨⟨(R u65 Z853 65),(R Z5453 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1652,Z7140,Z1652,Z1652⟩,(R u99 Z2656 99),Z3840⟩⟩,⟨⟨⟨Z289,Z4383,Z289,Z289⟩,⟨(R Z1126 u118 118),(R Z5717 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1986 7),Z7634,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3069 u107 107)⟩,⟨⟨(R Z461 u14 14),(R Z4799 u76 76),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,(R Z6755 u68 68),Z1341,Z1341⟩,Z2308,Z3385⟩,⟨⟨(R u7 Z707 7),(R (R Z5295 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,Z6947,Z1553,Z1553⟩,Z2495,Z3619⟩,⟨⟨(R u84 Z901 84),Z5498,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R Z7249 u28 28),Z1712,Z1712⟩,(R u117 Z2758 117),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3991 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),Z5514,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z7263,Z1734,Z1734⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨Z296,Z4399,Z296,Z296⟩,⟨(R u7 Z1135 7),(R (R Z5735 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z7649 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z483 78),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1365 u28 28),(R (R Z6769 u28 28) u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2320 u46 46) u61 61),Z3415⟩,⟨⟨(R u7 Z719 7),(R (R Z5310 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1560,(R Z6961 u28 28),Z1560,Z1560⟩,Z2504,Z3656⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4200,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R (R Z5569 u56 56) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),Z7347,(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u100 100) u107 107)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u71 Z330 71),Z4532,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R Z5790 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2055 u56 56),Z7788,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z547,(R (R Z4868 u76 76) u107 107),Z547,Z547⟩,⟨Z1386,(R (R Z6842 u28 28) u68 68),Z1386,Z1386⟩,(R u126 Z2386 126),Z3472⟩,⟨⟨Z764,(R (R (R Z5360 u56 56) u100 100) u120 120),Z764,Z764⟩,⟨Z1590,Z7010,Z1590,Z1590⟩,Z2564,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4260,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R (R Z5640 u56 56) u120 120),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1899,(R Z7445 u28 28),Z1899,Z1899⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),(R (R Z5840 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u121 Z2117 121),(R u126 Z3306 126)⟩,⟨⟨(R u78 Z631 78),Z5197,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1443 u76 76),Z6885,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2423,Z3547⟩,⟨⟨Z811,(R Z5422 u107 107),Z811,Z811⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7097 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2613,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4316,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,(R Z5686 u100 100),Z1077,Z1077⟩,⟨Z1954,(R Z7529 u28 28),Z1954,Z1954⟩,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4700 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R Z6562 u28 28),Z1296,Z1296⟩,(R (R Z2210 u35 35) u44 44),Z3352⟩,⟨⟨(R u78 Z691 78),Z5266,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1499 u125 125),Z6906,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3595⟩,⟨⟨Z873,Z5465,Z873,Z873⟩,⟨(R u1 Z1666 1),Z7166,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2668,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4017 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,Z5532,Z915,Z915⟩,⟨Z1744,Z7301,Z1744,Z1744⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u7 Z308 7),Z4419,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R (R Z5744 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7733 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u108 Z3107 108)⟩,⟨⟨(R Z490 u76 76),(R Z4837 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1370,(R Z6777 u68 68),Z1370,Z1370⟩,Z2334,Z3427⟩,⟨⟨(R u7 Z725 7),(R (R Z5324 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1572,Z6973,Z1572,Z1572⟩,(R u57 Z2521 57),Z3666⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4215,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z969 u67 67),(R (R Z5584 u56 56) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z7360 u28 28),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u57 Z2939 57)⟩,⟨⟨Z334,(R Z4555 u107 107),Z334,Z334⟩,⟨Z1184,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1184,Z1184⟩,⟨(R (R Z2079 u100 100) u120 120),Z7806,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3247⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4875 u76 76) u107 107),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1391,(R (R Z6847 u28 28) u68 68),Z1391,Z1391⟩,(R u126 (R u78 Z2393 78) 126),Z3498⟩,⟨⟨Z778,(R (R Z5379 u56 56) u120 120),Z778,Z778⟩,⟨Z1597,(R Z7043 u28 28),Z1597,Z1597⟩,(R u54 Z2573 54),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4272,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5652,Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z7451 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z370 71),Z4644,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5854 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2131 u107 107),Z3321⟩,⟨⟨Z644,Z5216,Z644,Z644⟩,⟨(R (R Z1470 u30 30) u61 61),Z6889,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2435,Z3566⟩,⟨⟨(R u1 Z825 1),Z5432,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1638,Z7113,Z1638,Z1638⟩,(R Z2637 u35 35),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4343,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1088,Z1088⟩,⟨(R Z1971 u118 118),(R Z7588 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u65 Z431 65),(R Z4773 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6720 u68 68),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u108 (R (R Z2289 u100 100) u107 107) 108),Z3359⟩,⟨⟨(R u78 Z699 78),Z5276,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6921,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,(R u108 Z2485 108),Z3610⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5478 u56 56) u107 107) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),Z7197,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2691 u20 20) u56 56),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4040 u56 56) u76 76) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),Z5541,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1757,Z7320,Z1757,Z1757⟩,Z2843⟩,⟨⟨(R u7 Z317 7),Z4447,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7745 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3119⟩,⟨⟨Z514,(R (R Z4843 u76 76) u100 100),Z514,Z514⟩,⟨Z1375,(R Z6790 u68 68),Z1375,Z1375⟩,(R Z2344 u125 125),Z3441⟩,⟨⟨(R u71 Z740 71),Z5334,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1581,Z6983,Z1581,Z1581⟩,(R u121 Z2542 121),Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4227,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1001 84),(R (R Z5605 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,Z7375,Z1837,Z1837⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4579 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5815 u56 56) u107 107) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2083,Z7846,Z2083,Z2083⟩,(R Z3259 u125 125)⟩,⟨⟨Z618,(R (R (R Z4880 u56 56) u76 76) u120 120),Z618,Z618⟩,⟨(R u84 Z1422 84),(R Z6854 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2403,Z3505⟩,⟨⟨(R u78 Z787 78),(R (R Z5394 u56 56) u120 120),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1602,Z7062,Z1602,Z1602⟩,Z2589,Z3741⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4284,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1053 117),(R Z5671 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z7489,Z1924,Z1924⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z4663 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5867 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2160 u44 44) u58 58),Z3326⟩,⟨⟨(R u78 Z681 78),Z5229,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1484,Z6893,Z1484,Z1484⟩,(R Z2448 u107 107),Z3572⟩,⟨⟨(R u65 Z847 65),(R (R Z5440 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1646,(R Z7132 u28 28),Z1646,Z1646⟩,(R u99 Z2647 99),Z3833⟩⟩,⟨⟨⟨Z270,(R (R Z4360 u56 56) u120 120),Z270,Z270⟩,⟨Z1107,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1107,Z1107⟩,⟨(R Z1976 u118 118),(R Z7594 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨Z450,(R (R (R Z4781 u56 56) u76 76) u120 120),Z450,Z450⟩,⟨Z1337,(R Z6745 u68 68),Z1337,Z1337⟩,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z3376⟩,⟨⟨(R u78 Z703 78),(R (R Z5289 u56 56) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1544 126),Z6929,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2489,Z3615⟩,⟨⟨Z895,(R (R Z5491 u56 56) u120 120),Z895,Z895⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z7217 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u84 Z2707 84),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4192,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5553 u107 107),Z943,Z943⟩,⟨(R Z1761 u100 100),Z7334,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R (R Z5780 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2048,(R Z7760 u28 28),Z2048,Z2048⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1379,(R (R Z6808 u28 28) u68 68),Z1379,Z1379⟩,(R u126 Z2377 126),Z3449⟩,⟨⟨(R u71 Z748 71),Z5346,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R Z6996 u28 28),Z1585,Z1585⟩,(R u121 (R u117 Z2550 117) 121),Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4241 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1011 84),(R Z5624 u107 107),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1871,Z7390,Z1871,Z1871⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z342 7),(R Z4599 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5827,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2095 57),(R u126 Z3293 126)⟩,⟨⟨Z625,(R (R (R Z4891 u56 56) u76 76) u120 120),Z625,Z625⟩,⟨(R u84 Z1429 84),(R Z6872 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2411,Z3524⟩,⟨⟨(R u78 Z799 78),(R (R Z5409 u56 56) u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1606,Z7080,Z1606,Z1606⟩,(R Z2608 u118 118),Z3760⟩⟩,⟨⟨⟨Z194,(R (R Z4304 u56 56) u120 120),Z194,Z194⟩,⟨(R u117 Z1064 117),(R (R Z5679 u100 100) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,Z7503,Z1931,Z1931⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4683 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z6226,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2171,Z3337⟩,⟨⟨(R u78 Z686 78),Z5245,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1495 u125 125),Z6899,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2452 u107 107),Z3579⟩,⟨⟨(R u65 Z854 65),(R Z5455 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1654,Z7147,Z1654,Z1654⟩,(R u99 Z2658 99),Z3841⟩⟩,⟨⟨⟨(R u78 Z290 78),Z4384,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1127 u118 118),(R Z5718 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1987 7),Z7637,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3071⟩,⟨⟨(R Z462 u14 14),(R Z4800 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1358,(R Z6759 u68 68),Z1358,Z1358⟩,Z2310,Z3386⟩,⟨⟨(R u7 Z710 7),(R (R Z5300 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1554,Z6950,Z1554,Z1554⟩,(R u108 Z2497 108),Z3620⟩,⟨⟨(R u84 Z902 84),(R (R Z5506 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,(R Z7252 u28 28),Z1723,Z1723⟩,(R u117 Z2761 117),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3996 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5515,Z907,Z907⟩,⟨Z1735,Z7284,Z1735,Z1735⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z303 7),(R (R Z4411 u56 56) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1137 7),(R (R Z5740 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7650 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,Z3102⟩,⟨⟨(R u78 Z484 78),(R Z4825 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1366 u28 28),(R Z6771 u68 68),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2321 u61 61),Z3422⟩,⟨⟨(R u7 Z720 7),(R (R Z5311 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z6965,Z1564,Z1564⟩,Z2507,Z3661⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4203,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z950 84),Z5571,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R Z7354 u28 28),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u71 Z331 71),(R (R Z4543 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2058,Z7789,Z2058,Z2058⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z548,(R (R Z4869 u76 76) u107 107),Z548,Z548⟩,⟨Z1388,(R (R Z6843 u28 28) u68 68),Z1388,Z1388⟩,(R u126 Z2388 126),Z3488⟩,⟨⟨Z768,(R Z5364 u107 107),Z768,Z768⟩,⟨Z1591,Z7024,Z1591,Z1591⟩,(R u54 Z2566 54),Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4263,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),Z5642,(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨(R u117 Z1900 117),(R Z7447 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z364 71),Z4627,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z5842,Z1235,Z1235⟩,(R u121 Z2119 121),(R Z3315 u120 120)⟩,⟨⟨(R u78 Z632 78),(R (R Z5205 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,Z6886,Z1447,Z1447⟩,Z2429,Z3550⟩,⟨⟨(R u1 Z814 1),Z5424,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1634,Z7102,Z1634,Z1634⟩,Z2620,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4327,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1079,Z1079⟩,⟨Z1957,Z7567,Z1957,Z1957⟩,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4723 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6713 u68 68),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R Z2212 u44 44),Z3353⟩,⟨⟨(R u78 Z692 78),Z5267,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u126 Z1530 126),Z6911,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3596⟩,⟨⟨Z881,(R (R Z5470 u56 56) u120 120),Z881,Z881⟩,⟨(R u1 Z1668 1),Z7176,(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2669,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4019 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5533 u107 107),Z917,Z917⟩,⟨Z1746,Z7308,Z1746,Z1746⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u7 Z309 7),Z4427,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R (R Z5750 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),(R Z7735 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u108 Z3114 108)⟩,⟨⟨Z493,(R (R Z4838 u76 76) u100 100),Z493,Z493⟩,⟨Z1372,(R (R Z6783 u28 28) u68 68),Z1372,Z1372⟩,Z2336,Z3428⟩,⟨⟨(R u71 Z733 71),Z5326,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1578,Z6976,Z1578,Z1578⟩,(R u121 Z2535 121),Z3670⟩⟩,⟨⟨⟨Z35,Z4216,Z35,Z35⟩,⟨(R u84 Z997 84),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1830,Z7364,Z1830,Z1830⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z335 7),Z4559,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R Z5806 u107 107),Z1196,Z1196⟩,⟨(R Z2080 u120 120),Z7809,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3255⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4876 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,(R Z6848 u68 68),Z1392,Z1392⟩,(R u126 (R u78 Z2394 78) 126),Z3500⟩,⟨⟨(R Z779 u14 14),(R Z5384 u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1598,Z7044,Z1598,Z1598⟩,Z2576,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4275,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5657 u100 100),Z1044,Z1044⟩,⟨(R u117 Z1911 117),Z7458,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z386 u68 68),Z4647,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1265 121),(R (R Z5860 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2136,Z3323⟩,⟨⟨Z651,(R (R Z5219 u56 56) u120 120),Z651,Z651⟩,⟨(R (R Z1471 u30 30) u61 61),Z6890,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2437,Z3568⟩,⟨⟨(R u65 Z840 65),(R Z5434 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1640,Z7123,Z1640,Z1640⟩,(R u99 Z2642 99),Z3824⟩⟩,⟨⟨⟨Z247,Z4347,Z247,Z247⟩,⟨(R u54 Z1089 54),(R Z5696 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1973 u118 118),(R Z7589 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z3045 121)⟩,⟨⟨Z436,(R Z4776 u76 76),Z436,Z436⟩,⟨Z1317,(R Z6725 u68 68),Z1317,Z1317⟩,(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),Z3372⟩,⟨⟨(R u78 Z700 78),(R Z5277 u107 107),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u126 Z1539 126),(R Z6922 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u108 Z2486 108),Z3612⟩,⟨⟨(R u84 Z891 84),(R Z5480 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1695 65),Z7200,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2694,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5548 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1758,(R Z7322 u28 28),Z1758,Z1758⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u71 Z318 71),(R (R Z4459 u56 56) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5765 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),(R Z7746 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3202 126)⟩,⟨⟨Z515,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z515,Z515⟩,⟨Z1376,(R Z6791 u68 68),Z1376,Z1376⟩,(R Z2345 u125 125),Z3443⟩,⟨⟨(R u71 Z742 71),(R (R Z5337 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1582,Z6986,Z1582,Z1582⟩,(R u121 (R u117 Z2544 117) 121),Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4228,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1003 84),Z5607,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z7383,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z339 7),Z4584,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z5817,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u57 Z2086 57),(R Z3260 u125 125)⟩,⟨⟨(R Z620 u14 14),(R Z4882 u76 76),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1424,(R Z6857 u68 68),Z1424,Z1424⟩,Z2404,Z3506⟩,⟨⟨(R u78 Z788 78),(R (R Z5400 u56 56) u120 120),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1603,Z7063,Z1603,Z1603⟩,Z2596,Z3754⟩⟩,⟨⟨⟨Z163,Z4291,Z163,Z163⟩,⟨Z1054,(R (R Z5672 u100 100) u107 107),Z1054,Z1054⟩,⟨Z1925,(R Z7491 u28 28),Z1925,Z1925⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z396 1),Z4667,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R (R Z5872 u56 56) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3327⟩,⟨⟨(R u78 Z682 78),(R (R Z5232 u56 56) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1485,Z6895,Z1485,Z1485⟩,(R Z2449 u107 107),Z3574⟩,⟨⟨(R u65 Z849 65),(R Z5448 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R Z7134 u28 28),Z1649,Z1649⟩,(R u99 Z2649 99),Z3835⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4364,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1108,(R (R Z5714 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1977,(R Z7595 u28 28),Z1977,Z1977⟩,(R u121 Z3057 121)⟩,⟨⟨Z454,(R Z4793 u76 76),Z454,Z454⟩,⟨Z1339,(R Z6746 u68 68),Z1339,Z1339⟩,(R u108 (R (R Z2294 u76 76) u100 100) 108),Z3382⟩,⟨⟨(R u78 Z704 78),Z5291,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6931,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,(R u108 Z2491 108),Z3616⟩,⟨⟨Z897,Z5493,Z897,Z897⟩,⟨(R u65 Z1703 65),Z7227,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2713 u100 100) u120 120),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4195,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z944 84),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1762 u100 100),Z7337,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z324 71),Z4515,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),(R (R Z5786 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2052,(R Z7761 u28 28),Z2052,Z2052⟩,Z3211⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4860 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1381,(R Z6818 u68 68),Z1381,Z1381⟩,(R u126 Z2380 126),Z3469⟩,⟨⟨(R u71 Z749 71),(R (R Z5349 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1586,(R Z6998 u28 28),Z1586,Z1586⟩,(R u121 (R u117 Z2551 117) 121),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4243 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1014 84),(R (R Z5629 u56 56) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1893,(R Z7413 u28 28),Z1893,Z1893⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R (R Z5829 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2097 57),(R u126 Z3294 126)⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1431 84),(R Z6875 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2412,Z3525⟩,⟨⟨(R u78 Z800 78),(R (R Z5415 u56 56) u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1614,Z7083,Z1614,Z1614⟩,Z2610,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4308,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5680 u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u54 Z1936 54),Z7506,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4684 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),Z6342,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2177 108),Z3339⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1496 u125 125),Z6900,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2453 u107 107),Z3589⟩,⟨⟨(R u65 Z856 65),Z5458,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1655,Z7158,Z1655,Z1655⟩,(R u99 Z2659 99),Z3854⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4387 u107 107),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1128 u118 118),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1992 7),Z7642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1362 u28 28),(R Z6761 u68 68),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2316 u46 46) u61 61),Z3388⟩,⟨⟨(R u7 Z713 7),Z5301,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1555,Z6953,Z1555,Z1555⟩,(R u108 Z2498 108),Z3633⟩,⟨⟨(R u84 Z903 84),(R (R Z5507 u56 56) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,(R Z7254 u28 28),Z1724,Z1724⟩,(R u117 Z2764 117),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4007 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R (R Z5518 u56 56) u120 120),Z909,Z909⟩,⟨Z1737,Z7285,Z1737,Z1737⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z305 7),(R (R Z4412 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1139 7),Z5741,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),(R Z7691 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3104⟩,⟨⟨(R u78 Z485 78),(R Z4831 u76 76),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1368,(R Z6773 u68 68),Z1368,Z1368⟩,Z2330,Z3424⟩,⟨⟨(R u7 Z722 7),Z5313,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1566,Z6971,Z1566,Z1566⟩,(R u57 Z2509 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4211,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R (R Z5574 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R Z7356 u28 28),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107),(R (R (R u99 (R Z1815 u67 67) 99) u100 100) u107 107)⟩,Z2868⟩,⟨⟨(R u71 Z332 71),(R (R Z4544 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),(R Z5796 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z7794,Z2071,Z2071⟩,Z3245⟩,⟨⟨Z551,(R (R Z4871 u76 76) u107 107),Z551,Z551⟩,⟨Z1389,(R (R Z6845 u28 28) u68 68),Z1389,Z1389⟩,(R u126 (R u78 Z2390 78) 126),Z3489⟩,⟨⟨Z775,Z5365,Z775,Z775⟩,⟨Z1592,Z7025,Z1592,Z1592⟩,(R u54 Z2567 54),Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4267 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R (R Z5650 u56 56) u120 120),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1902,(R Z7448 u28 28),Z1902,Z1902⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4639 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5850 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2126 121),Z3317⟩,⟨⟨(R u78 Z635 78),Z5211,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,Z6887,Z1461,Z1461⟩,Z2430,Z3563⟩,⟨⟨(R u1 Z817 1),Z5425,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1635,Z7107,Z1635,Z1635⟩,Z2626,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4331,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5692 u100 100),Z1082,Z1082⟩,⟨Z1963,(R Z7568 u28 28),Z1963,Z1963⟩,(R u57 Z3032 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4724 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6717 u68 68),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R (R Z2213 u35 35) u44 44),Z3355⟩,⟨⟨(R u78 Z693 78),Z5269,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u126 Z1533 126),Z6918,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3608⟩,⟨⟨Z882,Z5471,Z882,Z882⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z7192 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2674,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4023 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z5536,Z932,Z932⟩,⟨Z1755,Z7309,Z1755,Z1755⟩,Z2825⟩,⟨⟨(R u7 Z315 7),Z4431,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R Z5751 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),(R Z7742 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u108 Z3116 108)⟩,⟨⟨Z499,(R (R Z4839 u76 76) u100 100),Z499,Z499⟩,⟨Z1373,(R Z6784 u68 68),Z1373,Z1373⟩,Z2339,Z3433⟩,⟨⟨(R u71 Z736 71),Z5327,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1579,Z6980,Z1579,Z1579⟩,(R u121 (R u117 Z2538 117) 121),Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4223,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z998 84),(R Z5599 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z7365,Z1831,Z1831⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z336 7),Z4567,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5808 u56 56) u107 107) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7815,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3257⟩,⟨⟨Z599,(R Z4877 u76 76),Z599,Z599⟩,⟨Z1393,(R Z6851 u68 68),Z1393,Z1393⟩,Z2401,Z3501⟩,⟨⟨(R Z780 u14 14),(R Z5385 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1600,Z7048,Z1600,Z1600⟩,(R u54 Z2579 54),Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4279 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R (R (R Z5660 u56 56) u100 100) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),Z7459,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z387,Z4651,Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z5861 u56 56) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3324⟩,⟨⟨(R u78 Z679 78),Z5220,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6891 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2441,Z3569⟩,⟨⟨(R u65 Z843 65),Z5436,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1641,(R Z7128 u28 28),Z1641,Z1641⟩,(R u99 Z2645 99),Z3825⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4348,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1103,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1103,Z1103⟩,⟨(R Z1974 u118 118),(R Z7591 u28 28),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u121 Z3046 121)⟩,⟨⟨Z440,(R Z4777 u76 76),Z440,Z440⟩,⟨Z1328,(R (R Z6738 u28 28) u68 68),Z1328,Z1328⟩,(R u108 (R (R Z2291 u76 76) u107 107) 108),Z3373⟩,⟨⟨(R u78 Z701 78),(R Z5279 u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 Z1541 126),Z6923,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u108 Z2487 108),Z3613⟩,⟨⟨(R u84 Z892 84),(R (R Z5485 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7203,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u84 Z2696 84),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5550,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1759 u100 100),Z7332,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),(R (R Z5771 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,(R Z7747 u28 28),Z2030,Z2030⟩,(R u126 Z3203 126)⟩,⟨⟨Z519,(R Z4849 u76 76),Z519,Z519⟩,⟨Z1377,(R Z6794 u68 68),Z1377,Z1377⟩,(R Z2346 u125 125),Z3445⟩,⟨⟨(R u71 Z745 71),Z5339,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1583,(R Z6993 u28 28),Z1583,Z1583⟩,(R u121 Z2547 121),Z3707⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),(R (R Z5614 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1842 u35 35) u44 44),Z7385,(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z340 7),(R Z4591 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1210,(R (R Z5820 u56 56) u120 120),Z1210,Z1210⟩,(R u57 Z2089 57),(R Z3261 u125 125)⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1425 84),(R Z6860 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2407,Z3517⟩,⟨⟨Z794,(R (R Z5405 u56 56) u120 120),Z794,Z794⟩,⟨Z1604,(R Z7072 u28 28),Z1604,Z1604⟩,Z2602,Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4301 u56 56) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1056 117),(R (R Z5673 u100 100) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u54 Z1927 54),Z7501,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z3018⟩,⟨⟨(R u1 Z398 1),Z4671,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z6022 u68 68),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u108 Z2164 108),Z3328⟩,⟨⟨(R u78 Z683 78),Z5236,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1487,Z6896,Z1487,Z1487⟩,(R Z2450 u107 107),Z3575⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1651,(R Z7135 u28 28),Z1651,Z1651⟩,(R u99 Z2655 99),Z3837⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4379,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1124 u118 118),Z5716,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1981 7),(R Z7596 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z456,(R (R (R Z4796 u56 56) u76 76) u120 120),Z456,Z456⟩,⟨Z1340,(R (R Z6754 u28 28) u68 68),Z1340,Z1340⟩,Z2295,Z3384⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6940,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,(R u108 Z2493 108),Z3618⟩,⟨⟨Z899,(R (R Z5496 u56 56) u120 120),Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z7248 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u117 Z2757 117),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4196,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),(R Z5558 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1764 u100 100),Z7338,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z325 71),Z4523,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),(R (R Z5787 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2053 u56 56),Z7771,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3231⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4862 u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1384,(R (R Z6839 u28 28) u68 68),Z1384,Z1384⟩,(R u126 Z2382 126),Z3470⟩,⟨⟨(R u71 Z751 71),Z5351,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1588,(R Z6999 u28 28),Z1588,Z1588⟩,Z2560,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4255,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R (R Z5635 u56 56) u120 120),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R Z1894 u53 53),(R Z7424 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z344 7),(R Z4619 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R (R Z5835 u56 56) u120 120),Z1222,Z1222⟩,(R u57 Z2100 57),(R u126 Z3302 126)⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u84 Z1435 84),(R Z6881 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2413,Z3545⟩,⟨⟨Z804,(R (R Z5416 u56 56) u120 120),Z804,Z804⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7084,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2611 u118 118),Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4311,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5681 u100 100),Z1070,Z1070⟩,⟨Z1937,Z7511,Z1937,Z1937⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z421 65),Z4691,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z6394,Z1282,Z1282⟩,Z2187,Z3341⟩,⟨⟨(R u78 Z689 78),(R Z5259 u107 107),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1497 u125 125),Z6903,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2454,Z3591⟩,⟨⟨Z859,(R (R Z5461 u56 56) u120 120),Z859,Z859⟩,⟨Z1656,Z7164,Z1656,Z1656⟩,Z2661,Z3858⟩⟩,⟨⟨⟨Z292,Z4391,Z292,Z292⟩,⟨Z1129,(R Z5724 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R Z7646 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z473 78),(R Z4812 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1363 u28 28),(R Z6762 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2318 u46 46) u61 61),Z3390⟩,⟨⟨(R u7 Z714 7),Z5302,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1557,Z6958,Z1557,Z1557⟩,(R u108 Z2499 108),Z3641⟩,⟨⟨(R u84 Z904 84),Z5510,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,(R Z7255 u28 28),Z1726,Z1726⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z3983 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25449 ok25449)
