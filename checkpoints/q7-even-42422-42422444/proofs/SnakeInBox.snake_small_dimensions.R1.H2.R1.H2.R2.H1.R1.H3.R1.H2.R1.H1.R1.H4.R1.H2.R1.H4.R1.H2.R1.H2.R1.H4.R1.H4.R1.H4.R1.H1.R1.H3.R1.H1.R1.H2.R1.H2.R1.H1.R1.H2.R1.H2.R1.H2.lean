import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s22221 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035913683048071196) (lf 155653) (lf 155653)) (node (lf 1417261) (lf 1026938371241181270) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 7969786161343779700768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8523735135)) (node (node (lf 112710479126669) (lf 98964502659124) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387139475112869924) (lf 6493974564656153624584) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 5973385289) (lf 8781478932684030279718) (lf 5973385289) (lf 5973385289)) (lf 3162443)) (node (node (lf 2214780937) (lf 125351037239350) (lf 2214780937) (lf 2214780937)) (node (lf 13624729795) (lf 882780300735184904) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 999906875724660804) (lf 61029942616135) (lf 61029942616135)) (lf 810742500255236140)) (node (node (lf 11476967587) (lf 1117002666804510792) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 6125039690877872898070) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 116557293027412))) (node (node (node (lf 1597579) (lf 810742499382820908) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 126452293746784) (lf 130304007577741) (lf 130304007577741)) (node (lf 186922681647172) (lf 7305658340891777351716) (lf 186922681647172) (lf 186922681647172)) (lf 3162383)) (node (node (lf 1695883) (lf 8412679166894570913844) (lf 1695883) (lf 1695883)) (node (lf 1515577) (lf 8191093033839028895752) (lf 1515577) (lf 1515577)) (node (lf 14966939803) (lf 972868785957175334) (lf 14966939803) (lf 14966939803)) (lf 3162463)) (node (node (lf 102815008792731) (lf 7527172404258653405242) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747322053) (lf 1071931485487693832) (lf 117111747322053) (lf 117111747322053)) (lf 66527500755045) (lf 963869282075574283)) (node (node (lf 99517413499013) (lf 954875277631717452) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175202411205714526218) (lf 8191102048734865047574) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 811091) (lf 136348502524000))) (node (node (node (lf 1613957) (lf 8412634126500250615852) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 9150666050922397696102) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 7969786163542802956324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473693)) (node (node (lf 11879456909) (lf 9150666023434607001652) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 7010528434717234380808) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424395685918) (lf 1071953475720249392) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359083)) (node (node (lf 10537361549) (lf 1035930175722487866) (lf 10537361549) (lf 10537361549)) (node (lf 98530627489893313900199942) (lf 8781343810401557757964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121098345) (lf 117653515976715)) (node (node (lf 3288653861) (lf 1026932873683042380) (lf 3288653861) (lf 3288653861)) (node (lf 121509793849485) (lf 855766399552307222) (lf 121509793849485) (lf 121509793849485)) (lf 2007269) (lf 126453166358630))) (node (node (node (lf 109960827576454) (lf 94565114314796) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879686289) (lf 5903633718300100444168) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061472918) (lf 6789167522324991524902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522869)) (node (node (lf 12147990661) (lf 112156629106742) (lf 12147990661) (lf 12147990661)) (node (lf 12819308705) (lf 7231952413996934955016) (lf 12819308705) (lf 12819308705)) (node (lf 15504007331) (lf 972878680488017976) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 10805829787) (lf 7896161336625625464904) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 765688909446594572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129856929895) (lf 963880280480464968)) (node (node (lf 7046897713) (lf 1117009263874277460) (lf 7046897713) (lf 7046897713)) (node (lf 7449731143) (lf 7969732114849716273178) (lf 7449731143) (lf 7449731143)) (lf 16577781975) (lf 810733701276532764)))) (node (node (node (node (lf 286739) (lf 1026906485403975708) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1080981565830152278) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 8781478929385495396384) (lf 5839167571) (lf 5839167571)) (lf 1040505)) (node (node (lf 7527046280383705464964) (lf 837768495193604148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328549208100) (lf 7969714090555602108424) (lf 169328549208100) (lf 169328549208100)) (node (lf 8120967257) (lf 7305793449980110340134) (lf 8120967257) (lf 8120967257)) (lf 3178833)) (node (node (lf 5972877321) (lf 136347495694390) (lf 5972877321) (lf 5972877321)) (node (lf 15235375299) (lf 7969885227341442498568) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 972886377069412422) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 1026915279751708683)) (node (node (lf 12013854883) (lf 9150611991234194735176) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 720658410730946582) (lf 57729796874249) (lf 57729796874249)) (lf 62129856716849) (lf 1117009265149542484))) (node (node (node (lf 7158066364012550996100) (lf 1026915279751790636) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 1117024657037197408) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510599237829) (lf 747687705076613156) (lf 121510599237829) (lf 121510599237829)) (lf 3293455)) (node (node (lf 1433759) (lf 1026919677798645812) (lf 1433759) (lf 1433759)) (node (lf 466999) (lf 6494001586253917896712) (lf 466999) (lf 466999)) (node (lf 120960373571738) (lf 792726998274670634) (lf 120960373571738) (lf 120960373571738)) (lf 3318163)) (node (node (lf 12550643867) (lf 9150485882748046737466) (lf 12550643867) (lf 12550643867)) (node (lf 125907571875973) (lf 6493929530858903093260) (lf 125907571875973) (lf 125907571875973)) (lf 62129454243913) (lf 1026919677798285323)) (node (node (lf 1026919682631049378) (lf 8486466156383682871372) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1679437) (lf 765694407004733462) (lf 1679437) (lf 1679437)) (lf 2023669) (lf 8456503307))) (node (node (node (lf 319495) (lf 8412670155297269645356) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 136347898544234) (lf 11745452199) (lf 11745452199)) (node (lf 135804653084887) (lf 7453313358275015016484) (lf 135804653084887) (lf 135804653084887)) (lf 3457321)) (node (node (lf 1812127763) (lf 102261024309302) (lf 1812127763) (lf 1812127763)) (node (lf 102816351084699) (lf 765686708812726280) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 8781505964177399201848) (lf 53332690018385) (lf 53332690018385)) (lf 3539307)) (node (node (lf 14832345229) (lf 102263037886522) (lf 14832345229) (lf 14832345229)) (node (lf 113812943986883) (lf 6272631652368769122316) (lf 113812943986883) (lf 113812943986883)) (lf 1630363545429098570) (lf 126452897726518)) (node (node (lf 3825606695) (lf 1080976069211586636) (lf 3825606695) (lf 3825606695)) (node (lf 990904631520952460) (lf 882787997316579350) (lf 990904631520952460) (lf 990904631520952460)) (lf 8523817079) (lf 9329164394))) (node (node (node (lf 614411) (lf 9150611975841031946284) (lf 614411) (lf 614411)) (node (lf 1080961229026328720) (lf 6789077433839769534472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106603593) (lf 7305703377987562766374) (lf 48934106603593) (lf 48934106603593)) (lf 3359035)) (node (node (lf 98966516678788) (lf 116554675683382) (lf 98966516678788) (lf 98966516678788)) (node (lf 12752191648) (lf 8191183105831576469512) (lf 12752191648) (lf 12752191648)) (node (lf 1603338648727339076) (lf 972878681561825336) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3416479)) (node (node (lf 10671579287) (lf 9150539933640156676168) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 7010591487311040937996) (lf 57729259987013) (lf 57729259987013)) (lf 69826572574767) (lf 1035937874786959432)) (node (node (lf 10920940896786177097736) (lf 1080980466318524500) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 16040714443) (lf 7453250302382673575962) (lf 16040714443) (lf 16040714443)) (lf 8121032793) (lf 85770363125788)))) (node (node (node (node (lf 1335429) (lf 9150666010240467468316) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 1080981566769725526) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 882793494874718240) (lf 14295916691) (lf 14295916691)) (lf 991329)) (node (node (lf 81605370723245044590002182) (lf 7896125296833490157620) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098979476296319140) (lf 6272631650169745866760) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762043081) (lf 891803992664358950) (lf 136903762043081) (lf 136903762043081)) (lf 3342673)) (node (node (lf 5973155873) (lf 125352782102582) (lf 5973155873) (lf 5973155873)) (node (lf 55531042054213) (lf 909801896888844296) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 972886378143219782) (lf 131407143297191) (lf 131407143297191)) (lf 94567329153068)) (node (node (lf 8338730055520019054755) (lf 9150620998433449492552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 7969732112650693017622) (lf 119310502109321) (lf 119310502109321)) (lf 16175186156) (lf 1117010364392734806))) (node (node (node (lf 9463472261) (lf 8412553061706957799468) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 9150621013826612281444) (lf 3288719403) (lf 3288719403)) (node (lf 9003002018649834406084) (lf 7453250307880231714852) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3424537)) (node (node (lf 1187857) (lf 1116991671688233012) (lf 1187857) (lf 1187857)) (node (lf 8120639541) (lf 7305658325498614562824) (lf 8120639541) (lf 8120639541)) (node (lf 1810589) (lf 828755795293700138) (lf 1810589) (lf 1810589)) (lf 3391845)) (node (node (lf 1286173) (lf 954865382027067450) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 675616915288408076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274569) (lf 1080962874132037643)) (node (node (lf 1026919682631049348) (lf 1026932871938179148) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388872717) (lf 7231952421693516349462) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 1080989262411497483))) (node (node (node (lf 1368199) (lf 8412679162496524402732) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 1103483074916057126) (lf 16040452263) (lf 16040452263)) (node (lf 122609976631495) (lf 855774096133701668) (lf 122609976631495) (lf 122609976631495)) (lf 3457325)) (node (node (lf 1728659) (lf 1116994970222805046) (lf 1728659) (lf 1728659)) (node (lf 102816283967642) (lf 6789194527430081380360) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510223393) (lf 882806689014251576) (lf 6510223393) (lf 6510223393)) (lf 3359091)) (node (node (lf 4228128799) (lf 9150620990736868098106) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 7969732107153134878732) (lf 127007486189767) (lf 127007486189767)) (lf 16175177957) (lf 8456159243)) (node (node (lf 7046897703) (lf 963886875604074580) (lf 7046897703) (lf 7046897703)) (node (lf 1062970472097415308) (lf 909809593470238742) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8523800679) (lf 131949851967499))) (node (node (node (lf 1663115) (lf 94566456573996) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 7969669054559328321544) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 7010591501604692099110) (lf 6510288983) (lf 6510288983)) (lf 3350935)) (node (node (lf 954862087519223940) (lf 1117009263874179126) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1597507) (lf 7453340364479616499720) (lf 1597507) (lf 1597507)) (node (lf 130307497681093) (lf 1071957873766760504) (lf 130307497681093) (lf 130307497681093)) (lf 918820090991050763)) (node (node (lf 14966579351) (lf 963880278534307912) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 828739304229896204) (lf 44535120453641) (lf 44535120453641)) (lf 110621361578709332299202606) (lf 109960223506504)) (node (node (lf 102816082665643) (lf 1117009264277127252) (lf 102816082665643) (lf 102816082665643)) (node (lf 1071978770998051014) (lf 6125057710773940551712) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136905708437720) (lf 900805695837372444)))) (node (node (node (node (lf 1335431) (lf 7379508371979579588652) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1117018059967332448) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 6272640672762163413028) (lf 1728659) (lf 1728659)) (lf 3195149)) (node (node (lf 1433745) (lf 954862083492184116) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 7305649318299359805448) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962530504) (lf 999890383050244134) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3473749)) (node (node (lf 1261056277933719560) (lf 131948912394294) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 125907571876035) (lf 74773770665992) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 130849266532432) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 918833285130780683)) (node (node (lf 6778429477) (lf 109959619362888) (lf 6778429477) (lf 6778429477)) (node (lf 972888033719779464) (lf 6789149499130388987926) (lf 972888033719779464) (lf 972888033719779464)) (lf 16175169712) (lf 126452897726560))) (node (node (node (lf 1155205) (lf 8486403088396713525292) (lf 1155205) (lf 1155205)) (node (lf 4228243499) (lf 9150666049822886068324) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 6789194542823244169252) (lf 48934106488855) (lf 48934106488855)) (lf 3195163)) (node (node (lf 5436088337) (lf 1026919679543509044) (lf 5436088337) (lf 5436088337)) (node (lf 16644513972) (lf 8191102041038283653128) (lf 16644513972) (lf 16644513972)) (node (lf 1826911) (lf 909820590197129258) (lf 1826911) (lf 1826911)) (lf 3539301)) (node (node (lf 1279039888305635340) (lf 963872581281824826) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 6125012663782550487052) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66527500738633) (lf 98965107228724)) (node (node (lf 1035923583015338118) (lf 1117004865827766348) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495237412451287052) (lf 828744801788035094) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 1080990363466727526))) (node (node (node (lf 79174032212100) (lf 9150548925446248644652) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703085) (lf 6493884492663606050824) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 90166933454884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3391797)) (node (node (lf 12013756563) (lf 1035937872303685686) (lf 12013756563) (lf 12013756563)) (node (lf 12819325103) (lf 7969786148149640167432) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 8191246182614638837816) (lf 15504023779) (lf 15504023779)) (lf 3375481)) (node (node (lf 6375596059) (lf 8486421118188385828936) (lf 6375596059) (lf 6375596059)) (node (lf 7896134315035445444742) (lf 6789149493632830849036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676909) (lf 1035930178205564986)) (node (node (lf 3825508361) (lf 1026937269984690260) (lf 3825508361) (lf 3825508361)) (node (lf 6376005711) (lf 999881587628425238) (lf 6376005711) (lf 6376005711)) (lf 7986798647) (lf 6641602571436743295004))) (node (node (node (lf 81000833945388945089052676) (lf 900818886352879668) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824099) (lf 6493947543058389352456) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 828753596270444582) (lf 53332287332425) (lf 53332287332425)) (lf 3162439)) (node (node (lf 86871553228934) (lf 1035945568885194806) (lf 86871553228934) (lf 86871553228934)) (node (lf 13356277955) (lf 7453367386077380771848) (lf 13356277955) (lf 13356277955)) (node (lf 1099004218327990436) (lf 7969885260326791331908) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1035913685531148316)) (node (node (lf 10805829789) (lf 1026930672914923592) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 8781559983183671934988) (lf 48933703852101) (lf 48933703852101)) (lf 131957436235950) (lf 1080976069815566412)) (node (node (lf 783720904639398026) (lf 1117010363385905238) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 62128917192781) (lf 747685504442744864) (lf 62128917192781) (lf 62128917192781)) (lf 136905573990584) (lf 954848891365916700))))) (node (node (node (node (node (lf 286725) (lf 85769021292572) (lf 286725) (lf 286725)) (node (lf 26941055131685) (lf 1035945569153761366) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 7305739403486046912544) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8523735103)) (node (node (lf 112711552868493) (lf 7379535397975390371892) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328549208114) (lf 6789122469836043321352) (lf 169328549208114) (lf 169328549208114)) (node (lf 8120901717) (lf 7969849215037097885734) (lf 8120901717) (lf 8120901717)) (lf 3195211)) (node (node (lf 3825475607) (lf 126450683084854) (lf 3825475607) (lf 3825475607)) (node (lf 14161600707) (lf 8781532959386884407304) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 107759119499332) (lf 61029942616103) (lf 61029942616103)) (lf 918828887084204043)) (node (node (lf 12013838499) (lf 109959619280968) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 6789122477532624715798) (lf 57729259970569) (lf 57729259970569)) (lf 62129856913489) (lf 1035944471588290644))) (node (node (node (lf 1335443) (lf 900814488306368556) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 131948912394336) (lf 130303739076749) (lf 130303739076749)) (node (lf 186922882998340) (lf 747687703466000420) (lf 186922882998340) (lf 186922882998340)) (lf 3211535)) (node (node (lf 1302663) (lf 8486466143189543338036) (lf 1302663) (lf 1302663)) (node (lf 3825655861) (lf 738665112659066888) (lf 3825655861) (lf 3825655861)) (node (lf 122060556353738) (lf 999890383721447462) (lf 122060556353738) (lf 122060556353738)) (lf 3211615)) (node (node (lf 10671595675) (lf 7822320309438543102010) (lf 10671595675) (lf 10671595675)) (node (lf 125907840344261) (lf 6051207673089068548108) (lf 125907840344261) (lf 125907840344261)) (lf 57731273498697) (lf 963869285632622644)) (node (node (lf 125906229502117) (lf 8855392030659290234956) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893214411) (lf 747680008495218710) (lf 13893214411) (lf 13893214411)) (lf 811059) (lf 136347495694347))) (node (node (node (lf 13221798021) (lf 8855355984270085161004) (lf 13221798021) (lf 13221798021)) (node (lf 11879702695) (lf 1117019159881777254) (lf 11879702695) (lf 11879702695)) (node (lf 119311441748167) (lf 792723701350400036) (lf 119311441748167) (lf 119311441748167)) (lf 3490077)) (node (node (lf 10805715081) (lf 1080962875072053300) (lf 10805715081) (lf 10805715081)) (node (lf 105015911276715) (lf 7231889363602151653384) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967038159) (lf 7969849224932702535736) (lf 14967038159) (lf 14967038159)) (lf 3441003)) (node (node (lf 10805813389) (lf 102261695709242) (lf 10805813389) (lf 10805813389)) (node (lf 98531217785703672605851654) (lf 6051252709085342334988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584161865) (lf 9060483126)) (node (node (lf 3825524773) (lf 1035940072937799756) (lf 3825524773) (lf 3825524773)) (node (lf 121509793800333) (lf 7305793441184017317910) (lf 121509793800333) (lf 121509793800333)) (lf 2007253) (lf 131948912394251))) (node (node (node (lf 106507) (lf 1080958476085887020) (lf 106507) (lf 106507)) (node (lf 16174686381) (lf 6051207670890045292552) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 765703203097755686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359031)) (node (node (lf 14295474309) (lf 112157300195382) (lf 14295474309) (lf 14295474309)) (node (lf 12819243169) (lf 7305739390291907379208) (lf 12819243169) (lf 12819243169)) (node (lf 1876069) (lf 999900278654894136) (lf 1876069) (lf 1876069)) (lf 3539321)) (node (node (lf 10805829783) (lf 954873078608461896) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 7453277316283856453644) (lf 1646665) (lf 1646665)) (lf 69826572574827) (lf 109960223260744)) (node (node (lf 7046832137) (lf 116556689047636) (lf 7046832137) (lf 7046832137)) (node (lf 7449862223) (lf 6789149501329412243482) (lf 7449862223) (lf 7449862223)) (lf 136356019618006) (lf 8412526031313100505116)))) (node (node (node (node (lf 1106053) (lf 1035913684658733084) (lf 1106053) (lf 1106053)) (node (lf 1351106279510458404) (lf 1117010363385987158) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430150867) (lf 855771897110446112) (lf 14430150867) (lf 14430150867)) (lf 1040497)) (node (node (lf 7527046286980976582794) (lf 900818887963639860) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12416622771) (lf 8191075019440519381000) (lf 12416622771) (lf 12416622771)) (node (lf 8120901705) (lf 7969876236634862157862) (lf 8120901705) (lf 8120901705)) (lf 3211601)) (node (node (lf 5973155863) (lf 8456503350) (lf 5973155863) (lf 5973155863)) (node (lf 1613893) (lf 8191246156226359771144) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 999907975236288582) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 94565113888779)) (node (node (lf 15235080355) (lf 1026930674659786824) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 6125057705276382412822) (lf 57730333745161) (lf 57730333745161)) (lf 62129454063665) (lf 117656804655190))) (node (node (node (lf 872488965) (lf 1080958476085542956) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 131949851967584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832836821) (lf 8781397866791225835556) (lf 14832836821) (lf 14832836821)) (lf 3326223)) (node (node (lf 1695903) (lf 1035926877187604532) (lf 1695903) (lf 1695903)) (node (lf 8120639543) (lf 6789149491433807593480) (lf 8120639543) (lf 8120639543)) (node (lf 122059885199514) (lf 7969786166841337839658) (lf 122059885199514) (lf 122059885199514)) (lf 3342687)) (node (node (lf 12550660251) (lf 900822188511789114) (lf 12550660251) (lf 12550660251)) (node (lf 125908377247941) (lf 6789077436038792790028) (lf 125908377247941) (lf 125908377247941)) (lf 7584161895) (lf 1026919680415924276)) (node (node (lf 1026915284114751620) (lf 8855401037858544992332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 792716003158392854) (lf 44535388921925) (lf 44535388921925)) (lf 2007267) (lf 9329164384))) (node (node (node (lf 581639) (lf 8855392013067104190508) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1117024657439916144) (lf 12819226795) (lf 12819226795)) (node (lf 122610110881943) (lf 828752498369429540) (lf 122610110881943) (lf 122610110881943)) (lf 3309867)) (node (node (lf 1237139) (lf 1026922976333217846) (lf 1237139) (lf 1237139)) (node (lf 104466155454634) (lf 7969759126551875895304) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332689952801) (lf 7305793459875714990136) (lf 53332689952801) (lf 53332689952801)) (lf 3285391)) (node (node (lf 990879889489084556) (lf 9150611983537613340730) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118210990497987) (lf 7231862344203410636812) (lf 118210990497987) (lf 118210990497987)) (lf 1630363545429098538) (lf 126453166161974)) (node (node (lf 3288653833) (lf 1117004866230616140) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 7969885235038023893014) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8121147495) (lf 1117024658043895920))) (node (node (node (lf 1155211) (lf 1026915281496997932) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 7231799291609604079624) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 792724799251415078) (lf 66526426882133) (lf 66526426882133)) (lf 3391803)) (node (node (lf 116558702723204) (lf 1026937269984591926) (lf 116558702723204) (lf 116558702723204)) (node (lf 12752126112) (lf 828737105206640648) (lf 12752126112) (lf 12752126112)) (node (lf 1603338648727339044) (lf 8781623057767711047736) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3383707)) (node (node (lf 12819095707) (lf 954873080621727816) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 7231952416195958210572) (lf 40136939708425) (lf 40136939708425)) (lf 69826438324327) (lf 109958276907019)) (node (node (lf 1400875) (lf 116556689129556) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 7010591495007622332442) (lf 14966972615) (lf 14966972615)) (lf 8121032761) (lf 900805693824106524)))) (node (node (node (node (lf 1597573) (lf 1116978477951549468) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1117010363788755030) (lf 97318390292645) (lf 97318390292645)) (node (lf 1761491) (lf 7969885240535582031904) (lf 1761491) (lf 1761491)) (lf 925793)) (node (node (lf 1187979) (lf 918833286473154612) (lf 1187979) (lf 1187979)) (node (lf 34638441930791) (lf 6493992579054663139336) (lf 34638441930791) (lf 34638441930791)) (node (lf 136903762026697) (lf 909818391173873702) (lf 136903762026697) (lf 136903762026697)) (lf 3375445)) (node (node (lf 5973155849) (lf 126450951569462) (lf 5973155849) (lf 5973155849)) (node (lf 55531042086981) (lf 909801898499457032) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846534) (lf 972888577166475338) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 837768496066019380)) (node (node (lf 1351717) (lf 1035937873914544200) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 738672809240461334) (lf 118760746303684) (lf 118760746303684)) (lf 132507124990128) (lf 1117010364661170262))) (node (node (node (lf 1122437) (lf 7527172396562072010796) (lf 1122437) (lf 1122437)) (node (lf 4228259887) (lf 1035953267077333092) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 7969759141945038684196) (lf 1761367) (lf 1761367)) (lf 3490073)) (node (node (lf 1140957193) (lf 98964503003188) (lf 1140957193) (lf 1140957193)) (node (lf 8120639541) (lf 7453232278088559411208) (lf 8120639541) (lf 8120639541)) (node (lf 14832804045) (lf 828755796904312874) (lf 14832804045) (lf 14832804045)) (lf 3424613)) (node (node (lf 18143888236557) (lf 8855392020763685584954) (lf 18143888236557) (lf 18143888236557)) (node (lf 7822338331541218279556) (lf 7969669056758351577100) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 66528037642341) (lf 1080962875944468532)) (node (node (lf 1368103) (lf 1035940071327137868) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 7305739397988488773654) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023635) (lf 1117018061242564708))) (node (node (node (lf 1630343) (lf 8486466138791496826924) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 6051162634893771505672) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 882795692287361060) (lf 122609976631447) (lf 122609976631447)) (lf 3506477)) (node (node (lf 10403111059) (lf 102263037575222) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 7305703361494888349704) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913040483) (lf 8781532985775163473976) (lf 6913040483) (lf 6913040483)) (lf 3424627)) (node (node (lf 6375612447) (lf 9150666026733141884986) (lf 6375612447) (lf 6375612447)) (node (lf 127008023060679) (lf 8191093036038052151308) (lf 127008023060679) (lf 127008023060679)) (lf 16175177933) (lf 9329164342)) (node (node (lf 7046750217) (lf 8855401042256591503444) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 999881586957221910) (lf 1695823) (lf 1695823)) (lf 8523800663) (lf 136348502573176))) (node (node (node (lf 1155085) (lf 9150666019036560490540) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 8191029983444245594120) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 7231952430489609371686) (lf 66526426882121) (lf 66526426882121)) (lf 3547567)) (node (node (lf 116560313417860) (lf 116556688949302) (lf 116560313417860) (lf 116560313417860)) (node (lf 4765294659) (lf 855758702970912776) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 7305793463174249873470) (lf 130307497435301) (lf 130307497435301)) (lf 954848888546885643)) (node (node (lf 14966841503) (lf 8855401035659521736776) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 7453340366678639755276) (lf 57730333745223) (lf 57730333745223)) (lf 132507192058063) (lf 1026932871938015243)) (node (node (lf 102815948431523) (lf 1026938369496318038) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 7969732118148251156512) (lf 53331750412361) (lf 53331750412361)) (lf 136905708437688) (lf 918820092333621276)))) (node (node (node (node (lf 1597575) (lf 7896017206044386557996) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 125352782102624) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 6494001601647080685604) (lf 1744981) (lf 1744981)) (lf 3260685)) (node (node (lf 1695889) (lf 8412670159695316156468) (lf 1695889) (lf 1695889)) (node (lf 93696104730989123407855654) (lf 7453223270889304653832) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354006221000) (lf 91266445082662) (lf 136354006221000) (lf 136354006221000)) (lf 3490133)) (node (node (lf 1269787) (lf 8456585270) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 8191327221019652587528) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 999917871512141912) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918833289358835764)) (node (node (lf 55528894341157) (lf 9150666034429723279432) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746303624) (lf 7305658333195195957270) (lf 118760746303624) (lf 118760746303624)) (lf 974947) (lf 126450683084811))) (node (node (node (lf 11074117765) (lf 9150485875051465343020) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1080989263351119972) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 7010555471708161441828) (lf 52232641372183) (lf 52232641372183)) (lf 3277083)) (node (node (lf 5436219409) (lf 8855473082258443518004) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 747672311913824264) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 7010591507102250238000) (lf 69825498701911) (lf 69825498701911)) (lf 3359079)) (node (node (lf 156132597514252) (lf 8855401027962940342330) (lf 156132597514252) (lf 156132597514252)) (node (lf 8412670172896167501956) (lf 6272586616372495335436) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 8121032805) (lf 109960223064118)) (node (node (lf 126455045701766) (lf 112158642536524) (lf 126455045701766) (lf 126455045701766)) (node (lf 1495239061920055308) (lf 8781478923887937257494) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 1117019160754192486))) (node (node (node (lf 900799099506311300) (lf 963864886713696300) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702701) (lf 7231754255613330292744) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 972867686445547556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424565)) (node (node (lf 12147990675) (lf 1080973869248479286) (lf 12147990675) (lf 12147990675)) (node (lf 12819325087) (lf 792708308187611144) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 891813888269008952) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 4228112407) (lf 918844282260521032) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 7453232280287582666764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906480301) (lf 102263910383674)) (node (node (lf 7046897701) (lf 1035944469373648980) (lf 7046897701) (lf 7046897701)) (node (lf 7449747535) (lf 1071939182069088278) (lf 7449747535) (lf 7449747535)) (lf 7986667575) (lf 7379472334386467536924))) (node (node (node (lf 81000834017446539126980612) (lf 963869282075590708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824083) (lf 7305604282303086018568) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 7969822193439333613606) (lf 66526963769429) (lf 66526963769429)) (lf 3211591)) (node (node (lf 963857191810515078) (lf 1080981565829988406) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13624713411) (lf 882780299124572168) (lf 13624713411) (lf 13624713411)) (node (lf 9003074083391570215076) (lf 8191246189211708604484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080949679992307723)) (node (node (lf 10805813393) (lf 1035937872303882312) (lf 10805813393) (lf 10805813393)) (node (lf 57729796874309) (lf 999876089399083020) (lf 57729796874309) (lf 57729796874309)) (lf 131957436039342) (lf 1080976068271767563)) (node (node (lf 837765199746654346) (lf 117656200675414) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 62128917192777) (lf 7969741125347505913888) (lf 62128917192777) (lf 62128917192777)) (lf 2007277) (lf 963856088607408156))))) (node (node (node (node (node (lf 548869) (lf 1116978477548699676) (lf 548869) (lf 548869)) (node (lf 26941055131661) (lf 8855473100950141190230) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 7969822190140798730272) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8523604031)) (node (node (lf 6346382602072256233604) (lf 7896044232040197341236) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1387139475112869924) (lf 7305631303900850290696) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769417) (lf 8191210143922015158310) (lf 66526963769417) (lf 66526963769417)) (lf 3457357)) (node (node (lf 5972959255) (lf 7114326070) (lf 5972959255) (lf 5972959255)) (node (lf 15235342531) (lf 7453376393276635529224) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 972885278631592004) (lf 57731273252903) (lf 57731273252903)) (lf 94564442800139)) (node (node (lf 15235063971) (lf 8486529204579442917448) (lf 15235063971) (lf 15235063971)) (node (lf 57730333810761) (lf 7969714098252183502870) (lf 57730333810761) (lf 57730333810761)) (lf 7584211025) (lf 116555346771979))) (node (node (node (lf 1597587) (lf 963864884029079596) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 136347495776352) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 7969741127546529169444) (lf 119311307530437) (lf 119311307530437)) (lf 3244303)) (node (node (lf 1433735) (lf 8855401024664405458996) (lf 1433735) (lf 1433735)) (node (lf 3825655861) (lf 8781388844198808289288) (lf 3825655861) (lf 3825655861)) (node (lf 122060556353690) (lf 1071947978162110502) (lf 122060556353690) (lf 122060556353690)) (lf 3244383)) (node (node (lf 102814874558611) (lf 900822186498523194) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377215173) (lf 6124994649384040972300) (lf 125908377215173) (lf 125908377215173)) (lf 7047274597) (lf 98962489376779)) (node (node (lf 125906229436549) (lf 954875279644983372) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980291) (lf 6494019608349008805910) (lf 13758980291) (lf 13758980291)) (lf 679987) (lf 136348770959456))) (node (node (node (lf 73735) (lf 918828890439909420) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 1117024657037197418) (lf 12819243183) (lf 12819243183)) (node (lf 119311441748119) (lf 8781442902787499622436) (lf 119311441748119) (lf 119311441748119)) (lf 3522845)) (node (node (lf 11879456905) (lf 1116991672091082804) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276699) (lf 7305676339897124077576) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038111) (lf 8191210153817619808312) (lf 14967038111) (lf 14967038111)) (lf 3457387)) (node (node (lf 14832378013) (lf 1080966172667281466) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821735768226848774) (lf 7969714092754625363980) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8121032777) (lf 6442893323)) (node (node (lf 2617548809) (lf 1080976068272013388) (lf 2617548809) (lf 2617548809)) (node (lf 130305886822541) (lf 7453367393773962166294) (lf 130305886822541) (lf 130305886822541)) (lf 2007221) (lf 136347495776267))) (node (node (node (lf 221195) (lf 1116987273641721900) (lf 221195) (lf 221195)) (node (lf 132503030833297) (lf 6124994647185017716744) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 8781415882289246978086) (lf 1777753) (lf 1777753)) (lf 3408183)) (node (node (lf 14295670941) (lf 1080976068271767606) (lf 14295670941) (lf 14295670941)) (node (lf 12416589985) (lf 828737103596027912) (lf 12416589985) (lf 12416589985)) (node (lf 57731139264581) (lf 101162049732664) (lf 57731139264581) (lf 57731139264581)) (lf 3187075)) (node (node (lf 12819112095) (lf 954873079279550536) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 7969786150348663422988) (lf 44535120453701) (lf 44535120453701)) (lf 69826572574823) (lf 1026930675263766600)) (node (node (lf 7046897673) (lf 1026937271729553492) (lf 7046897673) (lf 7046897673)) (node (lf 13893198023) (lf 7453232287984164061210) (lf 13893198023) (lf 13893198023)) (lf 2039929) (lf 810733703289798684)))) (node (node (node (node (lf 1138821) (lf 1080949679992946716) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458380) (lf 117656200757334) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1745107) (lf 7305793446681575456800) (lf 1745107) (lf 1745107)) (lf 1040481)) (node (node (lf 7527046286980775231620) (lf 8486403092794760036404) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170917) (lf 720650714149552136) (lf 12148170917) (lf 12148170917)) (node (lf 119311441764553) (lf 7453376409769309945894) (lf 119311441764553) (lf 119311441764553)) (lf 3244369)) (node (node (lf 3825475593) (lf 1080989262411497526) (lf 3825475593) (lf 3825475593)) (node (lf 46734412161093) (lf 891787499989942280) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 108858631127110) (lf 131407143526599) (lf 131407143526599)) (lf 1080958476085461003)) (node (node (lf 12013887651) (lf 1035937872572366920) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 6272631657866327261206) (lf 119310502125765) (lf 119310502125765)) (lf 7583965233) (lf 1035945571099918422))) (node (node (node (lf 2483134469) (lf 94566456148012) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 136347898544224) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564368581) (lf 6789167521225479897124) (lf 14564368581) (lf 14564368581)) (lf 3227927)) (node (node (lf 1695919) (lf 98963160825908) (lf 1695919) (lf 1695919)) (node (lf 8120639543) (lf 7010510420318724866056) (lf 8120639543) (lf 8120639543)) (node (lf 1810645) (lf 792726999885283370) (lf 1810645) (lf 1810645)) (lf 3514795)) (node (node (lf 12550627475) (lf 918836585008037946) (lf 12550627475) (lf 12550627475)) (node (lf 125907840311429) (lf 7231799293808627335180) (lf 125907840311429) (lf 125907840311429)) (lf 66527500755017) (lf 98963160465419)) (node (node (lf 1026919682161262724) (lf 9150548943038434689100) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 7969786155846221561878) (lf 44535388921869) (lf 44535388921869)) (lf 2007251) (lf 1035953267949748324))) (node (node (node (lf 1122439) (lf 954857687458938924) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 134699302060040) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 8781478931584518651940) (lf 135804250415303) (lf 135804250415303)) (lf 3375405)) (node (node (lf 1269907) (lf 1035930175722176566) (lf 1269907) (lf 1269907)) (node (lf 104466155454618) (lf 765686710423339016) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338081) (lf 7453367412465659838520) (lf 6510338081) (lf 6510338081)) (lf 3309935)) (node (node (lf 1302559) (lf 1026922978078392378) (lf 1302559) (lf 1302559)) (node (lf 127007083520195) (lf 7305649320498383061004) (lf 127007083520195) (lf 127007083520195)) (lf 1630363545428901930) (lf 9329000502)) (node (node (lf 7046832167) (lf 963886874932985940) (lf 7046832167) (lf 7046832167)) (node (lf 1062970472097464460) (lf 8191246163922941165590) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147479) (lf 1117024657037197323))) (node (node (node (lf 1269899) (lf 8855473077860397006892) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 7305586267904576503816) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 7969786164642314584102) (lf 5973401685) (lf 5973401685)) (lf 3440955)) (node (node (lf 116560313417874) (lf 1035944469373550646) (lf 116560313417874) (lf 116560313417874)) (node (lf 104465954111648) (lf 8781478916191355863048) (lf 104465954111648) (lf 104465954111648)) (node (lf 1603336999258325028) (lf 999900279326097464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 85765531074571)) (node (node (lf 14966579355) (lf 963880277863219272) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 7453313345080875483148) (lf 48933703852103) (lf 48933703852103)) (lf 69826438291503) (lf 1080973870792310856)) (node (node (lf 58827831877675) (lf 9150666041026793046100) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 828747000811290650) (lf 16040714439) (lf 16040714439)) (lf 13872496543862660726840) (lf 8855337961075482624028)))) (node (node (node (node (lf 1138823) (lf 810742494550982700) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 1035953265466703968) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430134467) (lf 87967910199328) (lf 14430134467) (lf 14430134467)) (lf 3514795)) (node (node (lf 1187975) (lf 918833288486420532) (lf 1187975) (lf 1187975)) (node (lf 34638441930775) (lf 6789140484234552836104) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311374647496) (lf 8781559997477323096102) (lf 119311374647496) (lf 119311374647496)) (lf 3391829)) (node (node (lf 1261056277933719574) (lf 1080990361923141686) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 97926090784102505085681668) (lf 972852292208951304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 118754235842640) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 900818890580885556)) (node (node (lf 3557138469) (lf 1080973869248757832) (lf 3557138469) (lf 3557138469)) (node (lf 972888033719779464) (lf 6272640665065582018582) (lf 972888033719779464) (lf 972888033719779464)) (lf 132507124990128) (lf 117656804900950))) (node (node (node (lf 11074084997) (lf 7822320301741961707564) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 1117018059967381604) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 765702103586127908) (lf 52232775721031) (lf 52232775721031)) (lf 3522841)) (node (node (lf 3288473613) (lf 8855464075059188760628) (lf 3288473613) (lf 3288473613)) (node (lf 991289) (lf 747672310303211528) (lf 991289) (lf 991289)) (node (lf 14832803997) (lf 909820588586516522) (lf 14832803997) (lf 14832803997)) (lf 3457381)) (node (node (lf 1279039888305635340) (lf 9150539925943575281722) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412634141899923931268) (lf 675616916899020812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454227529) (lf 1116991672695062580)) (node (node (lf 6912663591) (lf 112157300359244) (lf 6912663591) (lf 6912663591)) (node (lf 12248998395249496195084) (lf 7969822184643240591382) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 2023603) (lf 125352782102539))) (node (node (node (lf 1122313) (lf 963864885371519020) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 6124949611188743929864) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 7969876235535350530084) (lf 122609976533143) (lf 122609976533143)) (lf 3522861)) (node (node (lf 12013723795) (lf 954873077803057206) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 7453277314084833198088) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 891813886658396216) (lf 7181475939) (lf 7181475939)) (lf 3506547)) (node (node (lf 2080595991) (lf 1116994970625966138) (lf 2080595991) (lf 2080595991)) (node (lf 127007486173379) (lf 738667311682322444) (lf 127007486173379) (lf 127007486173379)) (lf 16175177901) (lf 918836587893719098)) (node (node (lf 3288637449) (lf 9150548947436481200212) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 82470352060438) (lf 5436465227) (lf 5436465227)) (lf 8523800631) (lf 136347898544139))) (node (node (node (lf 42334217805837) (lf 1080958477025542188) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170915) (lf 675614717875765256) (lf 12148170915) (lf 12148170915)) (node (lf 5973401673) (lf 7305739406784581795878) (lf 5973401673) (lf 5973401673)) (lf 3195205)) (node (node (lf 5838921751) (lf 117654187327542) (lf 5838921751) (lf 5838921751)) (node (lf 5033730115) (lf 8781505937789120135176) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 972881980096708670) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 963856087935844363)) (node (node (lf 1318945) (lf 9150548940839411433544) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 8191264172823892541452) (lf 48933166964745) (lf 48933166964745)) (lf 132507192058031) (lf 1035940073541779532)) (node (node (lf 102816082649251) (lf 1035945568885276758) (lf 102816082649251) (lf 102816082649251)) (node (lf 53331750395977) (lf 738678306798600224) (lf 53331750395977) (lf 53331750395977)) (lf 1121531563521802424) (lf 918820094346887196)))) (node (node (node (node (lf 1204363) (lf 810742497369554988) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1080990361923141728) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522516036) (lf 6789149506826970382372) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3293453)) (node (node (lf 1302667) (lf 954862085505450036) (lf 1302667) (lf 1302667)) (node (lf 93696104730989123407855638) (lf 738665111048454152) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354006204616) (lf 1071947978161913894) (lf 136354006204616) (lf 136354006204616)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 131949851967542) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 972852293282758664) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 1071975465952804952) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954862082686615563)) (node (node (lf 99517413499043) (lf 1080973870188331080) (lf 99517413499043) (lf 99517413499043)) (node (lf 118760746287240) (lf 747680006884605974) (lf 118760746287240) (lf 118760746287240)) (lf 974931) (lf 7114326027))) (node (node (node (lf 13221601413) (lf 900814491930394668) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1117018060370149476) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 7305703376888051138596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293467)) (node (node (lf 9731940489) (lf 1035926878798266420) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 8781397851398063046664) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 828759095439196208) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3424615)) (node (node (lf 156132798865420) (lf 9150548933142830039098) (lf 156132798865420) (lf 156132798865420)) (node (lf 1630279) (lf 7305604284502109274124) (lf 1630279) (lf 1630279)) (lf 7047258185) (lf 116553870131211)) (node (node (lf 126455515504774) (lf 8855464088253328293964) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793849541) (lf 7969849206241004863510) (lf 121509793849541) (lf 121509793849541)) (lf 1108019663920054450) (lf 126452897923174))) (node (node (node (lf 900799099506311300) (lf 1026915279752134700) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 132503030849709) (lf 7453115184498247565320) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 999889284209819684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473717)) (node (node (lf 14295474323) (lf 1117002666804314166) (lf 14295474323) (lf 14295474323)) (node (lf 105015844126878) (lf 8781442887394336833544) (lf 105015844126878) (lf 105015844126878)) (node (lf 15369789603) (lf 8781541992974418231352) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 6375596055) (lf 8855355999663247949896) (lf 6375596055) (lf 6375596055)) (node (lf 8486466154191170060422) (lf 7453250294686092181516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1080994217999302828) (lf 1080966172666970123)) (node (node (lf 7046733833) (lf 116555346870356) (lf 7046733833) (lf 7046733833)) (node (lf 5302214727) (lf 6272631660065350516762) (lf 5302214727) (lf 5302214727)) (lf 16712130791) (lf 8412490002516081475612))) (node (node (node (lf 81000834017453136398098442) (lf 98962489393204) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837768498751226002) (lf 6051252706886319079432) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288981) (lf 8191183122324250886182) (lf 6510288981) (lf 6510288981)) (lf 3227975)) (node (node (lf 117657878806662) (lf 1117010363385823286) (lf 117657878806662) (lf 117657878806662)) (node (lf 14161584323) (lf 7969876220142187741192) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820014244) (lf 891820485338775620) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 85770362912779)) (node (node (lf 88521290514576) (lf 109958277103688) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120437257) (lf 972854492306014220) (lf 44535120437257) (lf 44535120437257)) (lf 1080995317645164718) (lf 1117004867103031372)) (node (node (lf 837764100167843978) (lf 8486529212276024311894) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 53331750363153) (lf 747685506053357600) (lf 53331750363153) (lf 53331750363153)) (lf 1941725) (lf 8486466129995403804700))))) (node (node (node (node (node (lf 548875) (lf 85770363469852) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 1035945570495938646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 828750299346173984) (lf 1728595) (lf 1728595)) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 837768493180338228) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328347856932) (lf 720650712538939400) (lf 169328347856932) (lf 169328347856932)) (node (lf 6510288969) (lf 855775195645329446) (lf 6510288969) (lf 6510288969)) (lf 3490125)) (node (node (lf 3825393673) (lf 131948912312374) (lf 3825393673) (lf 3825393673)) (node (lf 14161633475) (lf 891787498379329544) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8781560015069509140550) (lf 61029808136231) (lf 61029808136231)) (lf 94567328907308)) (node (node (lf 11476983971) (lf 8855464086054305038408) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 8191075027137100775446) (lf 48933703852041) (lf 48933703852041)) (lf 7584210993) (lf 1080980466318344203))) (node (node (node (lf 1597603) (lf 94564442882092) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 8456585312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564368595) (lf 8191102056431446442020) (lf 14564368595) (lf 14564368595)) (lf 3260687)) (node (node (lf 1695879) (lf 963869284760207412) (lf 1695879) (lf 1695879)) (node (lf 66524279136309) (lf 6272640657369000624136) (lf 66524279136309) (lf 66524279136309)) (node (lf 122060556288154) (lf 7453277332776530870314) (lf 122060556288154) (lf 122060556288154)) (lf 3277151)) (node (node (lf 10537361555) (lf 8486403096093294919738) (lf 10537361555) (lf 10537361555)) (node (lf 117111478853765) (lf 6272568601973985820684) (lf 117111478853765) (lf 117111478853765)) (lf 66528037642343) (lf 98965375418420)) (node (node (lf 810742502000967812) (lf 963882476886474828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 927853687049044106) (lf 6789167513528898502678) (lf 927853687049044106) (lf 927853687049044106)) (lf 1666396739890462770) (lf 9060728928))) (node (node (node (lf 188423) (lf 954857685445673004) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 131949851967594) (lf 16040468655) (lf 16040468655)) (node (lf 122610110881991) (lf 7010591500505180471332) (lf 122610110881991) (lf 122610110881991)) (lf 3408169)) (node (node (lf 11879587985) (lf 900822184887795766) (lf 11879587985) (lf 11879587985)) (node (lf 105015911211163) (lf 7453250292487068925960) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609909481630) (lf 855785091249979448) (lf 122609909481630) (lf 122609909481630)) (lf 3506539)) (node (node (lf 121506840682637) (lf 1116994970223116346) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 6125057699778824273932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 9328918582)) (node (node (lf 7046750245) (lf 112158642618444) (lf 7046750245) (lf 7046750245)) (node (lf 1062970472097464516) (lf 882787995705966614) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2023543) (lf 136348770959466))) (node (node (node (lf 352267) (lf 94566456492076) (lf 352267) (lf 352267)) (node (lf 16174686353) (lf 6493929528659879837704) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348821) (lf 6789194543922755797030) (lf 53332287348821) (lf 53332287348821)) (lf 3424567)) (node (node (lf 14295670917) (lf 112158642372662) (lf 14295670917) (lf 14295670917)) (node (lf 12752191664) (lf 7969822176946659196936) (lf 12752191664) (lf 12752191664)) (node (lf 57731139018789) (lf 1071957873766563896) (lf 57731139018789) (lf 57731139018789)) (lf 3219847)) (node (node (lf 14966595743) (lf 8855392028460266979400) (lf 14966595743) (lf 14966595743)) (node (lf 48933166964805) (lf 792710507210866700) (lf 48933166964805) (lf 48933166964805)) (lf 62129856897071) (lf 1035937874518523976)) (node (node (lf 10920940896786848202788) (lf 1035944470984310868) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 14966972619) (lf 6494019610548032061466) (lf 14966972619) (lf 14966972619)) (lf 8121147481) (lf 85768349859868)))) (node (node (node (node (lf 1204357) (lf 85770363551772) (lf 1204357) (lf 1204357)) (node (lf 1351104630041640972) (lf 9150666042126304673878) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 882793493264105504) (lf 14295916739) (lf 14295916739)) (lf 991345)) (node (node (lf 385055) (lf 900818889976905780) (lf 385055) (lf 385055)) (node (lf 12416622757) (lf 6125057697579801018376) (lf 12416622757) (lf 12416622757)) (node (lf 136903762043093) (lf 891803991053746214) (lf 136903762043093) (lf 136903762043093)) (lf 3260753)) (node (node (lf 5972959241) (lf 1117018059967332406) (lf 5972959241) (lf 5972959241)) (node (lf 55530505183301) (lf 8781541966586139164680) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 1071965570347958342) (lf 135805726941383) (lf 135805726941383)) (lf 94566456066059)) (node (node (lf 15235113123) (lf 8855473093253559795784) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 6493992586751244533782) (lf 110514274869385) (lf 110514274869385)) (lf 132507192107185) (lf 1035945571368353878))) (node (node (node (lf 4630618117) (lf 837764095133827116) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 8855473108646722584676) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 7010528450110397169700) (lf 14832804037) (lf 14832804037)) (lf 3408153)) (node (node (lf 7600842271574581133446) (lf 1080962874132398132) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 466997) (lf 7231871349203642138632) (lf 466997) (lf 466997)) (node (lf 1810637) (lf 7305739408983605051434) (lf 1810637) (lf 1810637)) (lf 3375461)) (node (node (lf 6862900449933387776138) (lf 8855355991966666555450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182341) (lf 7453160222693544607756) (lf 125908377182341) (lf 125908377182341)) (lf 8121032807) (lf 98965375500340)) (node (node (lf 8412526040113556504708) (lf 963882478899740748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 7010591492808599076886) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 125351439925259))) (node (node (node (lf 1237127) (lf 963864884700430380) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 1103483074781839396) (lf 12819226791) (lf 12819226791)) (node (lf 119311441649815) (lf 7969849213937586257956) (lf 119311441649815) (lf 119311441649815)) (lf 3440941)) (node (node (lf 1466515) (lf 1080966172666970166) (lf 1466515) (lf 1466515)) (node (lf 104466155389082) (lf 8781415865796572561416) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287299617) (lf 882806687403638840) (lf 53332287299617) (lf 53332287299617)) (lf 3482023)) (node (node (lf 2214846487) (lf 8855473085556978401338) (lf 2214846487) (lf 2214846487)) (node (lf 118211393167559) (lf 7453223273088327909388) (lf 118211393167559) (lf 118211393167559)) (lf 1630361895557480490) (lf 9060728886)) (node (node (lf 3825524745) (lf 8412679184486756958292) (lf 3825524745) (lf 3825524745)) (node (lf 8707854107422429315212) (lf 891795196571336726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8121147447) (lf 131950456062064))) (node (node (node (lf 1400971) (lf 1035922480751755308) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 7453160220494521352200) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 792724800862027814) (lf 66526963769431) (lf 66526963769431)) (lf 3473723)) (node (node (lf 116560313335940) (lf 1080980466318344246) (lf 116560313335940) (lf 116560313335940)) (node (lf 12349472928) (lf 7305766411889671651336) (lf 12349472928) (lf 12349472928)) (node (lf 1603338648727093284) (lf 8781650079365475319864) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 900805692213133323)) (node (node (lf 12819095703) (lf 8486466154184659615816) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 828739302619283468) (lf 57729796874311) (lf 57729796874311)) (lf 110620845065368920025317422) (lf 1080973869248479243)) (node (node (lf 90067113590792198824411146) (lf 1080980467258097748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 7305793443383040573466) (lf 16040845519) (lf 16040845519)) (lf 136905775325369) (lf 9150485866255372320796)))) (node (node (node (node (lf 1204359) (lf 6862999537914772619308) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1080989262411497568) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 972865487422292000) (lf 14430134419) (lf 14430134419)) (lf 3178765)) (node (node (lf 1302673) (lf 7896161325630509187124) (lf 1302673) (lf 1302673)) (node (lf 31339772698647) (lf 7010501413119470108680) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354006221012) (lf 972868784883367974) (lf 136354006221012) (lf 136354006221012)) (lf 3424597)) (node (node (lf 1261056277933637640) (lf 126452293746742) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 117111478853827) (lf 999873890375827464) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 122052770775120) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 900818886352863243)) (node (node (lf 6778363941) (lf 1117002666804592712) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 6494001593950499291158) (lf 110514207752328) (lf 110514207752328)) (lf 16175186096) (lf 125351037239307))) (node (node (node (lf 13221568645) (lf 900814489917128748) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 125352782151780) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 8781415881189735350308) (lf 52232775720983) (lf 52232775720983)) (lf 3162395)) (node (node (lf 5435957261) (lf 9150611980239078457396) (lf 5435957261) (lf 5435957261)) (node (lf 16711622837) (lf 7969741112153366380552) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 8191264189316566958122) (lf 14832738461) (lf 14832738461)) (lf 3506533)) (node (node (lf 156132798865434) (lf 954865384040333370) (lf 156132798865434) (lf 156132798865434)) (node (lf 8412670170696942895236) (lf 6051225687487578062860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584161893) (lf 1116991672963498036)) (node (node (lf 95668720124038) (lf 1080976068271931468) (lf 95668720124038) (lf 95668720124038)) (node (lf 1495239061920104460) (lf 8191183113528157863958) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 126453166194790))) (node (node (node (lf 598025) (lf 8855401020266358947884) (lf 598025) (lf 598025)) (node (lf 3288719405) (lf 6272523563778688778248) (lf 3288719405) (lf 3288719405)) (node (lf 135804653068439) (lf 882795693897973796) (lf 135804653068439) (lf 135804653068439)) (lf 3375413)) (node (node (lf 14161207443) (lf 109957605818422) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 792708306576998408) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181492323) (lf 7969885253729721565240) (lf 7181492323) (lf 7181492323)) (lf 3252619)) (node (node (lf 4228112411) (lf 918844281589432392) (lf 4228112411) (lf 4228112411)) (node (lf 127008023044291) (lf 8781388846397831544844) (lf 127008023044291) (lf 127008023044291)) (lf 15906676941) (lf 102263910301754)) (node (node (lf 7046832165) (lf 963886876946251860) (lf 7046832165) (lf 7046832165)) (node (lf 5436465223) (lf 972859989864153110) (lf 5436465223) (lf 5436465223)) (lf 7986798679) (lf 136348771008632))) (node (node (node (lf 80999653353768227677749252) (lf 1116987274044571692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148170899) (lf 6272586614173472079880) (lf 12148170899) (lf 12148170899)) (node (lf 8120901719) (lf 7453313359374526644262) (lf 8120901719) (lf 8120901719)) (lf 3227973)) (node (node (lf 84023517546408279781031942) (lf 1026938369496236086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 7305793433487435923464) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 891820483728162884) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 85768349646859)) (node (node (lf 6509830173) (lf 963880279876485192) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 909804097522712588) (lf 57729259986953) (lf 57729259986953)) (lf 131957436235982) (lf 112157300195339)) (node (node (lf 6862972516324592599178) (lf 1080981565830070358) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 6789149504627947126816) (lf 62127843418185) (lf 62127843418185)) (lf 1121531563521802424) (lf 954848889352650780)))) (node (node (node (node (lf 1335435) (lf 9150395803058917769260) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 1117019159478976608) (lf 130304007577765) (lf 130304007577765)) (node (lf 186922882998354) (lf 7010510435711887654948) (lf 186922882998354) (lf 186922882998354)) (lf 3326221)) (node (node (lf 1433739) (lf 963869282746941492) (lf 1433739) (lf 1433739)) (node (lf 93696104703966975552176150) (lf 7969732104954111623176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967005339) (lf 8191327237512327004198) (lf 14967005339) (lf 14967005339)) (lf 3359063)) (node (node (lf 10404098780955983101962) (lf 136347898544182) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 125908377182403) (lf 999873891047030792) (lf 125908377182403) (lf 125908377182403)) (lf 62129454243941) (lf 963869285364187188)) (node (node (lf 125906229436579) (lf 1117002667207360584) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 7969741119849947774998) (lf 1663051) (lf 1663051)) (lf 974899) (lf 131948912312331))) (node (node (node (lf 1351813) (lf 918828888426643500) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 1117019159479009382) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 7453277329477995986980) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440925)) (node (node (lf 10805715085) (lf 98964503085108) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 6494019600652427411464) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913288357932668928030) (lf 972874283515314224) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3457383)) (node (node (lf 10805813403) (lf 1026922976333529146) (lf 10805813403) (lf 10805813403)) (node (lf 56630687899719) (lf 7453178237092054122508) (lf 56630687899719) (lf 56630687899719)) (lf 66528037642313) (lf 117656804573238)) (node (node (lf 1035923583015338118) (lf 9150611993433217990732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871749) (lf 8191210135125922136086) (lf 130305886871749) (lf 130305886871749)) (lf 2040053) (lf 126452293746699))) (node (node (node (lf 109960357789828) (lf 1035922479141093420) (lf 109960357789828) (lf 109960357789828)) (node (lf 16174686383) (lf 630578719991365640) (lf 16174686383) (lf 16174686383)) (node (lf 9076770979996205891734) (lf 1071946878650482724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3506485)) (node (node (lf 14295670931) (lf 109959619084342) (lf 14295670931) (lf 14295670931)) (node (lf 12819308721) (lf 7010591485112017682440) (lf 12819308721) (lf 12819308721)) (node (lf 15504007363) (lf 909828285167910968) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 6375858207) (lf 918844283602698312) (lf 6375858207) (lf 6375858207)) (node (lf 8486466157489772093574) (lf 7969759128750899150860) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1957999) (lf 102263910547514)) (node (node (lf 3825606665) (lf 1080980466318442580) (lf 3825606665) (lf 3825606665)) (node (lf 6375989319) (lf 6493992588950267789338) (lf 6375989319) (lf 6375989319)) (lf 16712130775) (lf 7896017197248293535772))) (node (node (node (lf 86321394720901) (lf 1026919677798301748) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 6125039683181291503624) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 828753597881057318) (lf 66526426865737) (lf 66526426865737)) (lf 3293511)) (node (node (lf 117658348609670) (lf 117656200593462) (lf 117658348609670) (lf 117658348609670)) (node (lf 15235326147) (lf 8191237149027105013768) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 972885277557784644) (lf 1892455) (lf 1892455)) (lf 810742494416699403)) (node (node (lf 11208532131) (lf 1080973869248675912) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745221) (lf 6051252714582900473878) (lf 57730333745221) (lf 57730333745221)) (lf 131407076245678) (lf 112158642372619)) (node (node (lf 837765199679471754) (lf 8855464093750886432854) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 101553310987325458780586000) (lf 7453250305681208459296) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16376496348) (lf 1026906483659112476))))))
set_option maxRecDepth 524288 in
private def p22221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34b26f1c04f1bc5382616d80ae9c0f05cc69a4e0581d603cc06782909c0712342058d829c03133c1ff4dff85e60d026fec043066534d61298d349bf70fac1ac4ddb876201e26e8c2f90665372e01383349a9716fc2ff4d4785f20d826a1c3ed05f20d6a69cc68907fd1bae19185571aba13d217fc2ff05fa16f2111c2230bfd05660ac86208dcf198c32b46e5896a052a36ec0351a591b560318dda83df019c0f746d387b2372a07bc23d01ed1b462df8d388d9f12dc6a546cd807e351a1a1c3d706851b2e0318dd08d7b0e1c6a1411d80ca047203dc06300f5047e032811e80ef018c03b434180960d021a3c04b068d0d160258344874301a41d0407980c601e203ec06300f917c62df85f08d671b7436946ad8dba1af2333c6dd0ccd18c636e86308d031b7435946218dca1882339c6e50d01198633986608cab19cc32a46458ce6191231ac6730c691a6e356869a8d0f1ab434346438d5a190a362c6cf0d891afe36786be8d0b1b3c34246b58d9e1ad2360c6eb0da11aee37586c08d571bac35d46718ce21aaa348c6710d211aa635486cc8d4f1b2c35346758dce19d22d3c6d50b4d1b4636885a6836f01440db4df98bba1b826c0c5df1b0135860378d609ab701bc6ad45f78b7e17da046c06b01190226035808889ef170427b43a780e20e9a0ddc051037506e602881b883ff01bc0ff41f780de07da0fcc06f03f107ee03781fa83fb01bc0fe435b80a60d6a07cc04f01f103fe02780fe80c30134030408780d6021a042c06b0109022e035808a81fb013c07e40fb809e03ea27ac5c109e913f62e084fc89f3170427c44fb8b8213ea218c5c308610176026805c8523171414845f58b7e17d2097c06d025d0d76029835c86bf014c1af435980a60d626fbc5dd1ad934fe2e28d3e9a770c0469d4d29806a34a20dfc051037d37d60b18d989be7083c6f8c65d0ca31b3c3284def8ab6089a2f8c4910bbe17c26f6c55b078d0d8602983609bd7131c6f4c413095118de37286369bcf009419c4059809a01626f2c2511b41378e0b180ae9b4f0dbc6d34d2180de34826f0c24d0afd377e026803500b9189e1f5851c8123189c0484d9b806201346cd4ddd806a34ba6edcdab00f536660278d989bb316242004dd78cf61a0e37386829bab01bc12080ae84cb09940574dd3818e05f207bc15700ca032414c80f6837b01440de4dd1805601ea1a1c04506e20d0a6e7c0c10b3118ae31580909b9b10b424e446189961182310c6210121372e26584028c971aa43254dc9848e15fa36bc04f02e2112c07d46778dae19da6bfcd7f1b7136ae6d580908c47188c0484d9f857a02446cf811c88c3024420184610c41371e123859083df0af40f74dc58c22260a6c5c0511b151ba603381ee8cb31ba432c466b8dd219aa6c2c04d006636126ddc04d1b75370e34886710c3d187632586a90c3936b603580c1043a36b20dbc243036d370632e86498d9e19226dfc0970146016230ac6150d35362e1218d8a915b183445646298c52024234ac6e90d2936f613782829b77031402c4db984de0a026dbc611144d36d61778da5817e36926d9c16b05b936a605e8da89b27025c04e8d929b6302b416e462d809e05bc6cc40f7808e024431680f68cd31bac3344daf81560b7232cc6590501186637386189b5b00ec0424dab8c421b9430b4da980d600c404246258c4a02426d3c0910686189433ec6d70cf9253e0f6894e80b300cc02c405b8066016a316c62d0dae18926d2c06b0286364a6d1c24f1b4301440db463b8d9618ea6a6c03f1a9918e637386389b3f18e437386229b3b0b7412282ee9b3702f402c41b180de06c26ccc0cb01f1365e12282dc8363092c0fd41a9835200440d84d958722017a6c9c0390109364604b8d8f81320b726c6c051049e362e0bf81b680bf013402f4d898026361e01381a690e7182c4394d85818601626c1c5c3064212cc2184d818b86123c2fa418b8312062c2de4081896e0202370c5bf092617c230ac6150dc135fe36d8d7d8dd219626bdc0ad098d35e60c280288cc71bac3314d7781ea0a726bac26d036a0a6a369c6d30b4d35ce31f86978dba1a5a2f9c5bf0be518ce30a86329ae3015c23a8a709adf00fc0d54d6d8b7e17c26b5c6930d3f1bac34f4d69859a0b3c13c81f89acf0a0c6b2c63f0cb71b7432d4d6384ce097c0574d61831e09340fc408182f602040a54d5f8bb611c407a843c9abb16ac6914d5b849207e26acc4b30aae0cac1e34d578b8213d42fe84309aab102420e4d53801e00941994d51859a0b446a7c06f0302092c0fc4d4d809a031402c4d4b82fa05941734d499a922c541b78b089a93350c58c8373160d351e07480230359351604d80ab02f9350e1c2836d16193506029835b0bc20d6202dc04d0186016a69fc273052134f605080a7005106160c181850b7934ee02983e506b134e602985f10bba177c1b04d378b2216641238d3587de02ba699c5b10b6e11722fbc5dd0bed34c60b1817c9a5f030c696c04d00b11a8637286a09a57032c07545f98b7e17e2694c04d018a017233cc3ff0cf21186372868888b711842d9845a9a4f059c0be4417882a105c2dd85ad052234960d2819f0051348e25b85fe9a4309340fd49d38db61ac637486b088df11bc4ef846b13ed11be237847b13a5347e2078411005106fe0c38249037d) (ReplayFast.packedGroup 6 0x3b7a530ca871ad9042e530810b15052a1e6358bd3014e028c2638449150e17ca5e9cc6b17a617bc543c2b7150d2e1e083810d170d2f4e671804f009a2f4a545c04f009a2ba4539810315153266282874898d7124c77380a3014e12442638bbf193231aa773c0170016345a772c051009e013400b800b15722e840838c7d1a2f0adc0774c9980a6014468b8d0b0a0a32625e9cbd3020e2c5a771c7430c1a1d3a76fc7950c1a1e2a635c7bd0c1a1e62605cd7d05052b5e14c8c0a950f014c028804d0016006476f81ad034e3b6c5438b0716322ad428281cd0ece2b5c2a182630f712a1e028804f00ae1cec3b381b519362e740f1810118d60b945434d6b839a2a4a5fccdbd0cbe1a6c75c4a8780a201345438bf903a6305220ec43d1ad61072770c00b0032098c0d34edf80a2013476f8ee11847308c0e98a9c9dc3014402681c703ba2ad276fc051009a2c6464d81c518b1300e0808c029873072c0e28c389cc315640d18e6105213b760e28b189db7014c0288d9589b21462371c4091cde35ac6af464b8b6e16ec0c8463d85e60d9c1a0463b896a10c230ec0310dc5186e01b8d9483df34f41ad411d87da0d6a004c09b013215fa001c18b1b41000615e82050006047400080090c39000e31e863b0c96186c0f7800300ed1876118861c9db30b841654ed7861216f276ac0cf002209d40744ed380820cd419c842d07353b460a080f29c4f12bc1d18e268dc702f402e44e58cae198436086e309ca17b26b9c0751ae53b3e019805e9d9b124c6c14eb589aa13a22cec59d0b3e3ad2765c199050a197432f86b50d3613ac2d0841e9d9317f4760c14b1d7700e40444eaf89b213d21d9c52309a613a41d98e758d0e1ada731c319065200a26b9c13d1ae610826f3c00f1bcd382e01e808c99a7334c576836b19b932a66308c770a8e3202642c1b518fd30ee26a84eb185f398c35c4c1f80d601bc2ac81a304551d7e3808eab07f21d4c3af4c19832e13ba598c4911d3d2cb660c8b3107562cb260cc3ad075e2f1a5dfc5dd0be52cde6628bbf052e321254bc01f1b411d7e1fc875f0be51eae13482ee8ebf028404e807100da16cc26384aa8eaf05f417447538bbe17ca2d3c5a70d361072399c5510bfd1cbe275872b8d6a1972314c26d050515c62b886a90c511c9e0498e0a8e270b7417543f987f21c047554711832e1c1e26a84ea8e03184430487aa87f3384404f8093001a007c2df82b71a5a368475d8bdf05ca0b843a987070e261c440d387010eae065c395872f03da0fe438dc4b10bfd0fe6393806f0aae154438d873307f20964654475780de2a5a388c2e500de1d7c73a4707856e2f7c17082e50126003469685bf1d8212d42ff87570ebe1c1c30687108ebf003400f8eaf0ab206b23abc00d003e08040d387570c1a1d7c0378b368eaf01bc3ab8b37832a2a5e59b8c19057a307c54b81cb187530666178b8d05323062763c53709d53b162af8ec389aa07b42a54ec1803a003407747538e8e18343a94ebf891e3af62ef8d6c9d6301c403684ad1d613aee00e800d056e03a26bbc5db1aed3ae6204846d083d3ade6b5841e9d6b107c759c2831c2f198434e4bdf80d60074006806d1c2d2cde035806f00da2cdc5ee820517bd3ac620684a89d5f01ac037806d044a08ac1728ead8bfa052a708c09d1c213aae3d2860d0fad3aa6362866e9d4f065c7384ea59a520bba751c5c50bfd37a6038806d1bd13a8630a841e9d3f177c2fa4e9984863a6274ec18d031e16f274dc5bd031e0b4274cc17f03713a5e0f181c918fd3a560638e9382ce02ba748c3ed06bd07de12081f883bf06040fb41c983922b6c0e78c6e839307840e481df15753a3e29c8533131d3a36293852d0a42261a745c60f0c122672742c04f1d093a262098e509d0f13542764e8580a6116a741c02b075a01e230ec2050c391ba601f80ee8c3b01dc30e86e89d0314440dc4e7f80de092c0574e7d889e39ee0b480d301f539e61f5835e8f7f0f943df4221844203040444e7785d205142ff4e75844e08a40a3c147044538e616a8e389ce731ec14a8b9e9ce3134c2754e6f8812119c20f4e6d8d561aba735c6b109d503ce066812e81db03cc00780ec9cd310346c14e67881a10c23dfc30106b51e6e3df860d0f350cee2a8859886630cc4009833a9ccb35b42d884f69cc719841404e618b7213ea72fc27305a1397634a86b109d2168420e4e5b85c20b3217ec5b709ee13d402182fd0665396635d864c9caf0cac27d4e558ac61532729c4b11ca304a42524d57864a355a727c4dd0051393633a868a9c97137426d80289c931034251426584ba0992723c655041d391613182ea9c8709bc1604e41849a38fe0c081f89c7701a40318e3a9c7b01a40338e369c770fe41db4e3982ea0ba271bc4d50a9d38d603580bf015d38ce00781a69c6312dc04080af00d6052a717c4af095138b617c838d06b138ae01e80869c5300c40434e278986104c2514e25808606ac0d4802701ca0ce2711c16901f138860668161027e04ba70fc0b7005e0ec403d4e1d804a033c06883611c37143428785bc843b0b940638da5028600e4110821d010e381470cc4b30b8617fa182c4b50bfd0c0e18283030b79367e03382391b3d385e37280ee9c2b0fac1b04e1387b21882708c01d01f1383e01180e89c1b05c407c4e0b801a)) (q (ReplayFast.packedGroup 6 0x1cc6385872d9c7a135436187298d021c960cc8ec68dff1bfc392458d8b1a0eda37fc6ff0c261cc2388c48d08611bfe39685510e5238f4363868700d2018c2a987190772155437f80670d92195438884e7041d1c462aa86ff0aa21ca43968e3d0d861a043884eef8b6635b2753c5251d4d3b9e12181bc9dcb14940cb81e91ce21ac43234ee18046003c0d64edb82fe06ea75bc5b90a313a3613982cc9d0b00fc0784e29881238a42358eb69c9b0c4c7434e2988d6102421f453f8a6a14a429f8a309ab70dc45454d49931a264c2b08998931b15942b1898c95df1504295899087fb0ff46a446bd87fa2c6435e8b1c87fb2bbc1fe4d358a8615044c44d2b93260c3c4e145338a3e14d4299899099e72624746898499c7013405e8d3499c302f47144cd9806634aa64fc1810355308620684a48fc7138401442f585ea0eac1d047dd85a20b723ecc1871ab50fce61081cb07e515e62bc87d903321f722bcc195032e1f8a2bbc577015a15e264cc03d010919d61bc83b1005e02dc1eb82f3193218f433d867d0cea1a3418a847d07fd32661bc83b1005e02dc2368471062a39341ff4c8988da11c423b89e095b72aec56d81c115450ef61de85fe981b069c27d4b5b80c601a45ad4bd986d6340a545ca8b06fa0e0c6864a85895e0f321f9c1c51879025604a83f300a601345ec8a8515ed2f665268b0106ca2c62542cb0706f62c32526c36f14990fce5ec838306fa2a141f94bef841201ea5ecca85012a014c545ca8b19ed2f362a88eae963704045e44a8586ee0dc41b580951a051c5634e86610511025604a842d012a0d8c00d800b0e2a0cca04ac095179a2a14029804d09723a140278b07161229b42648b1a979b2bbc02983fc97970dc46704bc3870e3352542c053009a2bbc54247a78f4e33e41c58cfc8f4f0e043d34b8786d60ddc1ba8d04963710dc3c54b118e5613ba577c37506ee0dc468a4a859a922c74029804d1a920db458c4a7394e62c2238ac42d0e2a10b45424a5f96220ebc52f4a8b871233f2542c01b00160cdc2ab833294f717042ab8d2294e72bf41b48b1c8f4f0e0c6884095812a02943d086158c121e9a1fec3fd070e0e2468843fd9a120e2c68640f78c2a17b204ac0f7012a0ff40268053160d29361b48afa87fb03dc1fe47cb89b213da3bcc5b70b62117a38ac017001603bc075851b8b8a348a1fec095009a0ff42438b1487fb013404a8363014a373457d836916310fee30687d281ef02541b1805301ee0fcc1c583831a1202940298dcd19ed0fce0298d0c81ef02541b583771a060dd41bb809506c602946e68d148147146c2d88516812b0d8c0528053009a293404a8ae3070e1c546e68cd6812b02545398389070e29341b180a500a6126c688409594e60df41c38a4d07e60fd41fe83fb06c60294029804f086602545e58dcd178604046064095814a028c04a805300a2013c00d800b02fa04fc0a282e10ef229ec2e185ff0f960cd45e18c8919e603dc5f747798b8217fc2ab85510ef11f2e2a987ca94f7014c00d800b093a0cdc67c4a73890e014c526804d16120144558804f14da0fcc1fe8363014a028c04a849b08661344542817d05c22bbc07b813f14f529361fd80a50f960dc41b7836d06c602940268b1d093a01341b7836d06e22c741b28b0108520d8c5398a4d0bfd29ce00d800b0aa6154419a4a6185ee0e823e5c6110f951e362a983a68f071c545714775836a2e623b3c0570a620cfc58647498aa213d239dc26305dd1c561b8837d199510762578ea2814b2c6c029804d002e002c052849109260e5c1858d171636119402785f30b8e17745e9873b1dca1c5420e850517b2041c676441d8e921e0c3c6840901ea107238ac04f009a2ba45398b1f052e3262052cb1b14c2029438a876715160dc4026836f06ca2c042f7801b00161dd476d842d066d1dd60268a8b06de01441b88abb002e002c3cc83f507f61dd40da833f0e7e1ee624780ee8eeb013c0268a7500a22aec3dc87490eea154c14c859905be2bca545c5ef00a60144026800b0032015c5588b0d0a8614c40e381cd15322b4c0d68ee11db61ee23b3ca61009a17cc5e9873b06e20dbc58f473b80a6013c0268cd91616041c5e6471596362984051809500a6013c15b85f30bbe2f4c24a80e502fa2a2c5c3837119b1029658d805300a2013c39d8ce3014a0adc2f985dd17a61d9c5d08bcd0a0a2f62052cb1b0e76327c24a804f009a338c2df80a5012a014400580190e2a2e8c53281e303ba12b45cb8b8b1dc209a40d687658ab217fa38ac715009e01340058019036a1d9c2ee8edb0eca06b40cc8b9303a6298a64fc0170016327a671c017001603d43b08c9f8bbe123c609cd170be52c6e7738b1b19c6014464f4b1b99c601347738b1a9797014c0278371179604046094ce380a601346b685df0736338a634c4391715308661081d518d131ae2ef8c6a9ddb07040e28ad89dd730bc7384ee997222a7c0808bf29dcf2f4c6b64a87973e04045fd4a61950e2f4c5304d1b82122e2a671cce30f16121c3b04ce388e211d43b14c6b80a6013c205845e97a7029c05185df098d2a1e543805117a631ac6718c9f993e074c68d4ce380a2013c6718ba1150e2f4c6fb84710f331d0c0da879899c72f4c543810918d7014c027804d163629cc21c8b0a97a7013c543805308b6) (q (ReplayFast.packedGroup 6 0xc4c6aa4cb78bc2144a65ac30107ca0e9a1c9c393006e0e6a465cdbd050609b44654ca781ba00a2635c6811d0d30fe0098c39819a03a2618cc310c1618244f64c3193de183c4f84bff97fe182c30689de97ff27bc30989e297df2f745f4cbe50c162f9e3048a2897cb2f74515860f14592f7630686130c22292a5c3c2a30c511ed65bc87b496f7182c5134b798c1a184c5234b77918622bc5bac60b1165230e306861311852dce0128b63802603ba5aec01303592d6e20a802896af177c22c4b4f8d361ada5a4c30905f613d25a0c18f030213da59fc3231d5d2cf636d8b3b9afa1a5414185a5083d2ce61f4857a95ab1364563c5dd0a252a6e2b1856b131d28762b1856b14391af607a8d7087fb0ff435e45a98b5217fa53bc2630b312656306861112a91e7e120879e931b26344ca4a4d8cc218a2460c65b05051f460b080ae8f3b1e74305860f11891f364a48609128d1f1650d860b142d1f0e2578d4a8f6b289c3058a228f631c5421147af8c1a22723d3c5df09291e7e12685928f3b230c30488c08f2f11e423d846712e91e1e4f0860913c51dde30488068ee718244594001846600023b7c0551d2d1dae0ab8d9e8ebb173471443b3861e0eca398c3ed1c391cb60358ce2805b00b45f74729839e30e2386c37714991c2e5c387a68e1314847474705816e376a37fc167098d1bee2a985988da702e436942238962088a1dbc4ad076d1b2e0c481ba85eb0f5417a46c782c603ea326c51f1ce116361288e808a9b12c474444cd81a6388a10dc0b30d95086613982ca841b123c63541398072021a03fc5550aa601fc09c809b0f0a022a09cc5550aa601fc1d387850026023203fc6530e060222033c20d0dfe0194034806300ce16342a6807f02722dd45ae8b3f0436086438687290cde1dac3ae82c716e618143e8421980c6019c0348b5d0c9a156410c87b1169e38f436386870772139c5bb421b80fe04e403180690aaa154437f821b03522d3a10dc5510aaa1c2209cc07f0dfe08342c6864d075217f43b7821b0e1a1ca4320866f0ed61d7409c86fb0e0a1e1209cc06500c604e43cf84cd09a22dea382c06500c61f6438280ad07d20f940fc81fb031e04a42528b3916822cf42d9872c8e0b0e9c01383071ca207f210dc21b00fe018c03386ff041a1dbc2a881a90e122d22381c0110026145e0fc80ad074d086e37f820d0ede01fc10d824d0482165a10dc7d90aa219341d4806303f2009c0c0818f074e0fa41f28709169a2d5c5a385070a2e1e6a03fc6ff041a1634381870b0eee02fc06080990a9a086c32683a900d2018c03385510f0e01fc3b98cb7196a2ffc26587050e621e5a3b9c0990fb207e40c087728f0f01a4033808d002200ec0fc870918611dde2a6821b0eed088e09484a6843719342fe85fb00d2018c03385590aaa088c10d87b1186238f436386870772139c65c47038dfe08342c6854d0c9a0ea42fe878701360e9c0098307094a1c0c0a0808c8f0f19341d4876f1d751e162fe877f825212942dd82d08e1306640ca87088edf1534381c7030c99153632685fd00d2018c033854c8ed701940338e428ca7026404d81f9004e0e9a2c6c20d0dfe19342fe806900c6019c3b7854d8f8616342a887af0336083c32786530cb61a1c1dc830b06260c3c3c2876b081a10c4249854d0f891dbe37f820d0c9a1c0c38585510ede1dfc0d4806900ce018c5ae864d075230c43c38221197200c40ee8ac68f0f019c0348c3100c62d7432687030752329c3c380bd03aa2b1a3c3c06300ce01a45ae806517d20504045477f8ede1bfc106864d0e0601a403187d90f0e02640fc801103021dcc0608b7716b6071c5a7477380d2018c3bf864d0752019403480bd011a05043b947878dfe193410687030fb21dbc38585510eee1e740d487868f3b01940318069167e05b43ec8b5b0b1e09045bb8b7903f2140c00c818f0f3637541f585168f0f018c034877f969e2d6c0e08b628ef70fbc12680ae8eef19341d48eba8ee72f943b98a9b039630fa3b9c1c1038a2b523b7c6ff041a1c2c2a8864d0e060ea4032806300ce0f9c1d3802700260c2418084a1035e1dbc59d8bdd0112088405e8be703aa29da3b7c06500c61f640fe81f90132092c1268089059a2d0459e8b390b6a1cb6283851d0f351ca603180670ca20654107470f87d6111c716470b8f3e18343e847038bfa01a403185590aaa1ec471e86c70d0e0ee41858313061e1e1c3b7840d0862124c3cf86110f9916363e185550e15083637f820d0c261e722c3c19b041d15361598288876f04a4610420d8c9a08340348067076e38f472a854c8b0b05fc6d0454d8e1e15643da43b78c9a1b1c3438e3b041a0edc36386871c761b0c340879709aa1c921dbc5590e090836034806300ce0edc2a686c90d8e1954343858d04190ede0318067076e161c10643b780d2018c32986870b0a0eda326c06900ce19342ac85510aae1ddc3bd87030e5239543bf472980c6019c364865504b20832326c64d0ee6154c3d886130f2d193603180670c9a1ca439685530f861c34398ce3d0336391c364472d8e52018c033870303361ddc1078e591c791ca62aa855b0ef5193632687310ab61cb43bb464d80c6019c0cd820f0c9e193432d86bb1c7a1ca42d184d305021e6c30782a1177e1f12394c06700c6066c10787290c9d) (ReplayFast.packedGroup 6 0x15443e54be78aa213f25abc3530a312d0e3428698967f00440138332958f11f42408980942b278c242896a936b12244f149b3921211e446e49a78b7213743c2490591d211fc46b46ad813a1ab245fc3e7098d1e5e0358071079911ce42f82ca83eb00640c881f5015d11a62348797091232244ea446988e622fc23446e389761b8a239c9cd13c211cc4b148bf88d611fc4b648bd80da007c3c24469930211a44fc479d8b92173c2e58916876f03941db84b50f3a1fdc5bb479d876e22f4072879c917b12d42244871859a0b3c037885e90df01b403782ce90c311dc245896c90bf09e413d8028909f02b404d82689017153c0f582ce8fff17342e788f48feb0b2c6b085bc8893170439943b784fe12d42068eb1076e04a425483e70d5a131c40587f50862112407187ff0f0a16e44278be504fe103425a812909520edc1f3880b01c63ac435684c7086211243ff87850b72213c3fa860b0c1a2f9a427c5511819202e195880185f60e9a3ffc5c104f213742de47fb82f60baa3fbc5511a9510962d984251ad91fd6205848f08611fce28c85150eff0fb41ac46ad815205cc6b446458aae2cfa28bc77f0a2e155c6ed40f181e212b420684a502360edc03f85c316860ee445687f30c8a271c30688711366246a09bc177026d19164da8861136624121dcc5550bfd0ece3958e7080ff03c425683b700fe10342528c3f168632d41d380ad07d20ecc56380a309c236821d9c0f1081a12b4252812b00fe2d0c65a8b5719c60edc61f83a707d23c1478080fb0136170c2ff85550272046c1cf87ff076622f4306880087670ecc3068eff134e1fec1dc89b310bd0ee63fb8645106e1ab442743b389aa21bc45f83b90fea202c1d987f08773066c26a83b912be270c2918e4e917f26ec1dc88068fff22fc72a87ff1e12183442e864514293c264358911136701d43644801911622ac356889e8ff71fec40086ad0fd5269e4d389b30d5a255a780c493073636ec2cb4a1594361fdc50a4b57891e2d5a77fc90311ea1ab446b4ef9804a004c0744d6780722d4e060808496871804078490f8f0a16d428e8f010fb2093c167478585a20b3412581f88c03170c2a984b30bfd0dce1c2837f06e633da03fcd7101e20edc6cf8ef901e201fc2e184ad0f0a17fa03fc0f11df20edc2568ce30b8617fc2aa807f0aa2154c20684a51686243c26a8cb502360e7c0cd8e8100ea19143fb85490c1a157c3008a1f16a600fc0d7817f0145243e20684ad094a170c2ff85530aa2155408d8869137e01d448786c984da0a946b3813a8c8b1b243228f088d5b174c26a856b0fee0cfc29186c30d5a14225a1c877139628f40cd8075145a03a40bb8013007e0e9c6a28b429df335c40788ef9076e1dda77cc0f10c123be21dcc07503360ee4187897711be03a407a803f1645393e72784ea9df312b42e185ff0aa615442aa839f1dfe135430889bb10ce242c03a819b04da0a9c77c82809e1b010419a4f0b8bc216f2784c07502753c1e51687f7143d3c162a885909e0715542c846a98b6a17ca33fc6a90cfd3c066d0851c9dff3bcc51e4efd85460a02437c867107a21bc1d98844917b22cc45c8895117a0ecc4474efb933e18344c04d718e0635c272ec3131cb93be632e86510d8a08442a482550abe165a77bc0f908c53ace75984229de7184450d4e8f88121b02526c2a1149a1a72727c6b90cc23a3a71dce3b0d6d1e162aa89a081e303c42aa855301da145c3c2432d89fa13dc1968e4e9ceb09b41404dc79b8e16626e4cdc90b31376e2578ce3025212942db85bb1aa213ec19680ee81e303c42578ddb1c3b17042ff4d9f8eee367a6edc0f1095e39d46ed8d4b1c3939d653b80f11cea3bcc25783a300e2352c25785ff0b5a12940958ef90c1a1e8477b4ef98fa63bde6b186fa9deb3acc75c4ef3873e18243088a1b09aa219c0cd85910abe1524361865b0d020a242f584ea9de31a7431a81189daf03d434e8635022939d638184af1a9635c21dcc3b91cea13b2412c19b10493b1e32d82869d6b0ee473a8eb49d77196c14082a10be53a5e01d808c81e303c43bf80ec985f30bc726477f89621dfa183c3071dad394615187b0934321dc306886490130a0c32e86b51d2d200e1f485908fef135c2b585488ee701d41dc47038c221dca28bc5170e0603ba2bcc5ad0bfd03c607885791d761fe430687f68af303c453b85171ca215e440189eb0c1a2772401c1eb073e200c71b86c90caa20240cd820f00ea203e4d2860d13412026426860d108d200e4f2860d13b115e6078889d0c1a2262078ca770a2e39440f5839f01e23aec2bc87f3901e183440145799d761ffc71b86c30d021fcc2bc8e4c8fe71fd430687f28fff202430687fe9d7712c409485ff0b5a12923bbc6110eed03c653b85170e0604c407849c7936a18344e34e9783323932747c84511ce066c744c26d050d3a064dc860d139526c651e860d143122fe4d8860d138122b645688be9cb3225430688929cab22e430688a88f3f1e7c0fc45178046009428b4e518e063944013830905f63032728c3a7168234f2723c03b010d390e14d86e70c5138f639582869c771a6c21147878f0e183430889f09c53184444c4e239bb63876524860d1449376e3088609144d367e409860d100935c6462860d1161338e20c812d09490ece1fa83b29973)))) (q (q (ReplayFast.packedGroup 6 0x6546dc40d781ae16f2515ca4903da255250ec36f07122b8a50cc4f70b720a4250ac4f709b6137406d802893e309d413b802893c300242ca499f81560d6a0f0c99f03c127462bf859693672b1c78a89e0933f07540e08aaa931f2bac65e81cb18fd25c64c78971142923c64d988f0931f267c4f88479145925c623f847b1305258623e896083c3319c3948ad0839307240f281e103a22aa24b2c0cf01a216f2156c5c9055922f645e8c6703a62b424aecaef131e14bc4cd490f8962128a47ec26f04da2322460c1b5143d106620c84a4917b07340f18aaa8fff0b6470447cf87d60e6a3dac7cf0f691f8e4f6846d141d1f3e240846d12e11ed64e8847512c91b66305897688b3117c70684588d5b04a4254455f985a31342a38c488a9b0be41ae45238a4629022a4c6db0bd90ede07a8bb4859f182c44742b1832e088a156c5d30baa23f20f5c2b705d10206188853d1831006600c83b7010207ac50c860914350a9e15882ad10fd07d6231835309390206308801903d60edc4d8401983d6388c1678019096a07d4040826b0b7607ac36c860917d2219c485860103360a9c4dd828106160c3c2188983091a1ab2140cf3d05010b3e0fa81eb010209cc45885bb003212d4432826b09aa066c76386c30f421e9409486ad09520e7c2a48f070abe153200cc6d9003207d404085af04d607ac304878717ca219c48582cf03360a9c61789ba8db3020413981eb1ae11aee0cd8e3d1d0d07d630881f48a9b09ec13c85b90b6a038c01483570a2507d60fa8019010209cc0f5854c83eb02042dd86ac810307d4040451b8bc216f4273c4df0fc502060f58e23003207ac04084c589061e1a040c4d50032146c27381eb01021ab43ff84070c121e1c262890a8a371aec304851a83eb02040fa451b89ce07ac4598be90b8a146a35dc4e703d6006407288b08ca7010c19a80270355139e30884e68a9b183420584b50b86247c4628a4910ee09b415284d503360a0432e8bdd0d6a0b3c27689cb06160c3c218848d133d147632d828889cf139c040c8bd025235443c282d10fb20202273c01903eb1034356401983d60edc4d881eb09ce00640fa8a2510ca22c426a819b0a3a16ec2d785b904f22fa416789b91c9a04a425884a90d5e0e7c65a86bb1e0e15242af890e8a3b07ac0fa80191162139c5f481eb10ca066c51284d50f4a28b4094851d05a235443c289b912121f640408e4d04da17544fc8e8f0d5d07d60f586531341020609482d1031e009c16682db0962153420984c3095207d404083a68ca7139c00c81eb0ca609ac2d78d711c4618345ee819b123e0b3c7408e4d0d72198477e4653803204a478d87848a3b04a41688785031e1f6416682db1aa222f404082cf03ea16b471386ac803307ac2e2801917d2146e16782730b8a04a474682d11aa2194c69f43958aa60f42111c3131c76393200cc2730b8a07ac09484b11d1a0b446a8878505b60b6469f801905c2194c0a58e310a36366c1d18e27078a088c24b83eb072a0ff4306899e89cf07ac3c344e59b860ffa262c26d054e1b042d384e50db20a0427385ec859f154c69141eb9e720edc79a81eb098a0b3c3e244c5876e3ce479a81eb0c1a184c51d82cf9e5a3cda0f5c1eb1d7e25740f5c51d1e6a3cdc25b8f290f6a147426a84b71e523cd42ef85bf025215342098de91c4e020474d8b77097213146f5826b014a0e7c05782d9059e07ac120854f05ce1b0c15088c08a3b14747888f368a3b12dc79487b50f9e04a471780810b6616dc2dd88bd059a3544168878505b607ac3ec81f50746088c1f583ef0a3a287479386c30d2e2ffc5158eb90c1627da5bcc19b1e5d25760728f37081a38ba3e7c7cf1e7121d63fd80ae90170c4c188895c8f9f3cd42ef86130c1a16fc09484b11e6e15342098de91c4e020479484c51bd63a6c5bb8b790f9e21d41cf826b09aa02bc0cd8ebb05b21b0c4054f399e223ce27a0c26d054a3bd2788c1291e213cfe5a78e4c9e7b1cac7434f3b86260c444ab4f378b7e04a42588f390bbe153420984c3098a37ac74d827b01f23cda048c0910d4e12f277fc353014528ae4f18eb913f5287650e8eff14553ce609486ad0b761e142068f1a9d9714dc7654f378bbe32d41d3845f00261ee279ac5df1e670adc2f94f3184f61e12797c19910413cb625b8f289e570c444d24f298aa6352a793c4d50a953a6e74d87848d5b12c40948e5309521ab445f4e2f825238bc72983a30d5a131a792c2a910f13b960da8ee49e4735f43174f2189ae17642b08f1f836a142a78ec48f1bed3c6e008802301dd3c4613982b71e21269e0a5803901dd0ede53d89a7076d3c6612880029ad313d402181a6934f29ec4d34961890e11c44b04b63890211b44b649a784e604a46a88d3f05a23a342e086528a2f026c26343b7876e145c7388129134e12c42e08d690bbe104c26185bd095209ec5b14d698962352c09486ad098e0284056809b07ce35a476484a905c23c5e2d985f28ca712c409482db05c217fc764809b0ca637ac1114f15890e25a2789c0d701f93c466a882908f4f17cc3d385f896c72d8c1d34f0f84da065477e4f0989720292780c32909f13bfe2b08a209ce32fbc727c4b10891376e1f383a68a2f04a42588517094d358626c8c3e96af17845ab4ce3830207da65bc4d909f130fe1a98cb6981b) (q (ReplayFast.packedGroup 6 0x35ac54742378fae1df404e801d001a007c16983470a0a1eec3a585350f6e1d343c98d6d01f206b411b80f5038e298a3a6c09f013a0b743ac4535813e02842bf4347813e02842bf809f003e06e40388ab300de29b455e85010f6d08de28287ad00e20084006806f0f1e17c42478769066e0da429a8ac315f22c0c11b83dd05ee151c1a342d38b6a027c00f81b9013a01bc03687dd05a61d643a687b70f921d6c28282d715591d66708809f003e06e4050806f0afe21fc52b8a6d0a0a1d2c3e082d70eb129b655385471579295e560854715e921fe04f801f037201c45788a6f156621fc14c874a8faf027c04e806f00da1e943eb85b50fb91f5e3d2809f013a01bc03687d70b721f723ebc09f003e368428c47b3809602dc6d347a590de1d7a3c9c06f00da397a3c4ca571522082455f477d8f121df42ee85f30bba027c037801f00da368428c85b905a20fe23c4cb0514d91df63eb87b3014202740388021001a01b43d287931bd612bc758877d06721e241898af68f2701b40388b0b09761e4c587c41309552c16050809f003e15fc0dc8ac5961e140c5584a6d8f761eb404e801d0a7a1da42f880fb0f1e29b407a874a8f8f01bc5628071160a2c3c2a387c715aa1eda196c557065909f6013802504f93d9e2ab84f49ecb15546a54f639ec207cc2394f61805204b44384f5f8182021a7aecd4d05dd377e0618dde9eb705940be4f598c2221f27a1c8a9032e207242ec199032a217232cc6590cc921d67a188748cf316fc5f745938cf21ce22bac5750b250b0613781ed05813c7e2ec8f1e9eaf304c77385929eab31fc5dc8299198d37060b08dd283cf37040f34f538d56195a182c5c306093d460cc82a304da30ea0c4c24f1b1a36840c482909b9700446e54f4f807202327a6c24f00053d2e13a82909e93156427b4f3989660cac2184c6f87de3ce25b2c16d16c92b6e56d8c6f039607146214c6f9852075463748318b8612b42ff47918bfa08a2044c4b50f2100c60188088902f20c40cc88169a0f01042184c9585ae09c415f4c8d8aae13f220cc0cd08311c462058710849b09340ff48b78392078243fc87f191a140464a487f8a0a140c683405d802601722a0c5411e9120a60ca8197116d205640a887f032a20a240ac199032e20522a0c52f0a7615045174f499e9228e42958a309e93149429b8a40975b14f451c4a97952e02ba538c28f0d9904465d68111020a040c5734111975a29a40888a70975b043c086810117692b6656c810f02022eb256ccad914cd1c7e7a4810f0e3d2b660828ad89e932a7c0828a629e8f389c0744f4580420cd276fc96501d1047e064811e9d9b02a41344e67856e17e2700c23d0c4109260b880fe835f010c014831f035d061e0c382491b4137660658dbf01f103be01980ee99870f9418083608cff0db47004309861212a425284f90adf0bec6ed43478a020d1c33f856e995715541134c21819603f2609c25103792f4e0b780fe835f010c0d74ba189be0d5c28c43098b6e129425483091bb52e6e77884228fa716ec2da845c8f3312cc1e847919a3e10c23c0c04319551d86283850319b507c60f880188e9f02ec6ec474386c2009c0dd463d87ae10e431e473987ba0bdc1a04735895a308238fc1011721185614c8cc2802f36f470b8e6e801710d43088edf0c2a10d400b800b01de1d3c25d87910e72124c3b082af012918561fd871f0c2a35b43e9471f8c1a10d21fdc4350c221e0421a83fb0e6a1c7c05284bb0e710fee1fd8017001603ba1fdc7810b6610d41fd80950e8602945e987611d9a16cc053801b095a1dc61d384a28ec31d8425d877087f71e0421a879907f51e8619287488f330a8c39f47918fa612ec3c8474f886a0fee05283fa8e7f1cfc25d874e8f170a541498ba08f03177c3b1c6150e870fec21a46158c2210d63a186150f42399c04a87630be21e2c052805300a2013c07a87811bf21b843cc8f45086a2e6a3c0c6150f42399c04a87630be21e2c3a180f5002e002c3c0846d18263d1673386150f42014402785dd0f322e642f78b9e9ccf0aa43a14e578aa20c9475746ad89621ab2396c5571cad02d60b9872c805b02d401641278962049a1e5c4ad1ccd0f261e585fd07913d0e130825b015d3cf60208d5301d53ce61238e949b9337242c84a73845a08ac12d81fe879f01ac03883ce8e171c2c5394089817a0222616c4db063e13d2000c0b5000123c661684fc91ab23544784f37808203ba793c4dd1c993c5662d8b1d038a328212ec22b045a09740ff420b83da082a788c03f034d3c1e036806f05a138260048596995701c47044b6582e60b325afcb5f19562d941038c4096bf3c1c101820916bd3c1e5a882051865049e09384189dfb09040fd4e9b83da0afa747c03700bd361e0218d87066539362a884f68e0b00bc3824e3d830207f2719c1ff049a3c0a6b4c2af1161060e2dc81831ad138c630682a9121138be3748e27804638ca706c04309e9382617d80289bd316e427b4c4d80820cca624c1b513b530be131822c985b0ccc26d84f69833098c11382eb1367092c0ff490592e218244d948d5920a121446a4be9917e12a25f2c2530afd2f761f5835a945728ac43b4aef9bb612a246ac8d511ae11ec46e4ad181b63492394c2f913e107860f08a950e523072430c48910c1079e0ca81e6958f) (ReplayFast.packedGroup 6 0xf1a208c41101d137fe79c85b70e5937c60068f44900f201c23d87f89bd702dc6f4477997ba1de26f4c3ad07aa1b52293c9450a4e2502562c26f158908e611e823918c1378e70b82869bc316d42d785bb03fd30ee308860f13ed03ee06a80fa94c32d6c25445c98b9e172447f4a598c1a284a3b7c5d118750f7e1ef8a588eb30dbc3ac47018b861c023a7c3db0e9d00060ab80008b57072c3b743dd87ba298229cc5ab0a7129e61eb8a789b4f156c20e404d80e20132655c26319552e862f08ba0985f15546174d79895a392229fc1430a7d30662aa8c1884bb155412e4b7984fe2de23b7c2550edd33de01f8d788fbb03a40768041079515c60af86070ae1044608887dd06ea0db41b38afa8223044467b838106f22c1a67bccf7070e2bda088c11119f11e0e3c18cd48a7316c42dc85389ad7038c06e84e69ac7093c0de43058aaa0c126a3c3bb0031348e12a82ea9a2f099c19d4d098bba2b546ca87cb04a21612679c39d1a8e0e6a659c4931cd12b060b38ac09923134c78f4a418a6206d464841118222342251fca3f148215ac5224a3f8ac6159451f4a499486292c2b08a48995b30245dd810115d930ee26b856b0a1530d60ca8197116930ae191874896c7120c4eb496192c22d8c4b18475139916362598430841310b4104407380e616345934c2989b23c2a613c27d0605308e22f80cb08b1306e41b860d10790a9607a82a4980b06f412782ca97db14ac79043b3833214941d9828897bf0adc3548290978b2fdc5cc810115552e9615b82910b6a17d25c6c3d7080107666b182ea838707640e1496784a605cc258814b02520b72405c80b12ce0c3c4d14b858bca2fba5b9c58f0bfd2d9e225824896c30c8c64645218a423baa394c0530e512d6e097816d09452be657d83ad15f12d065968bc4841301045b9833680e701cc2c68b8d04122e92594c30306b12c26008802301d52c1607080db09cd2c0e14786e895eb02fc04543d1895e0f42578c5511681152e0688b5a857f152c75482be947337845f282ca945f1554418453f817e04e2152c2a5022a3c8c314453986060d72299c611137514b62e289f10b79076e30589ba83b3076c0e881d88a4714cc29f85230a7214b451745238a7e148c51c41c383b607640e781c31545148e271853f0a4521fe2aa887e9543008c00781aa94ef392c27c47ad89663ca23c4c789194a317c0e28b208f131eb455e81dd18551da653b87690f122a842658c229543309c0e98aa08ed31da40ee81c71572132c55a4a7794ee2fd462e84cb18b129de53b8af1038a2ff42658ca295e32a342658b1e94ef3b7464d46478aaa29da235ce6b0c8d03de2ed853b08d61b9415580f689d30c4c2744adb89b23c0256bccc719660af45f64ac5833230ea561c3531b29275664489d5090612244e64a8f80e20f9c7494203951e2d9c5aa820316c1275664489f9191211f44ea4ac19a8a131a3b2c5c10ec92afe13182e682231f741be8b08821704440854aa98b6216cc6ab4a9783da325254ace530d5a22fe5b288be952714ec50d4a9187b2057c3104a8f951e32b41038c42951f08241028c348e1302e4709453399e61c24299899a8983132c26043ed84820fb2115c1871b1608aa545c0371a5901361f4824700992a2601a805e95030e9c25784a488c3054c230462587b608fc3124a7986ca37fa0ffce9d03fd29be2fe859894b310ec1a243ed842609a21b0c3ed06c103ee0b780fa94af031c6f140d781f6035406b446187b21182529c173098d013602680c5015d263e05d858b080521fe2a98ec88fbb1f7457e837119fd1f761b2836b16291f5e01f80ea8f93113422185bc8217042c5448c05020e2e12085c10b0212044c5c147c793421f0630487bb8c22219a3dcc0971a5916362c6820704062ca22c6cb23040a2e3a288c3ed0b1a14440138360835b01ac0d6822a83b7076c6258c7f038a2baa0edc1db03a6071c54a41db983a077455541d983b230a40f28a8e83b307640ed8aba8f170a843c58b368393072445e898e8f6f060c0d447ad838e074c552478f8ed21e265f881d314f91df65c48ad717f91da60ee81c714fd1c9e06c812e85a72b6c3b4872705a51da656d81d703ba071c554475b82022f523acc37106ca2c023a6c37b1a111c460628060846f003400f8793046e3c1a380c40b1e151b96204846b083d0f3e2ab83ce8da301ac03686e4802b1c0400a43cf89660cac1e74513864a1c420d6c00d003e06b200ec7930ebd005675580150142008400e800d003e144c0f785f106c1144e0508021002a144c1ac801d001a2efc36882b70f71144e00e800d177e37e468b43bb8ab6348a1a3c5b50b72144a0dcc0750775027e1bb8a8a802b06e4755875f002a02740508093013e2a5c006806f003e01b43c9886f0fba16d42f982df068e069c393c1d303c6077460d43478f2601ac006806f003e08941a381ac8df32b1c6f8820a83731f5c0dc4237834e37a20dcc2370e4e01bc036875f10de0b4416f81b90b6a17cc3dd42378e4e08dc3af434780d601bc2ac8228846f1e4c3eb87a5046e028404f809d00d601bc03687dd17ca06e42da87c70f760d1c2f982e117be073437c8a5914f204cc540474b8f121d2c529820314b11d2e1028207152506e604f80a10afe007c0dc8ac50a0a0d1a29ac5b51d6d08de393823685a7))) (q (ReplayFast.packedGroup 6 0x7d46994e7f9cc60e9c05580f31cfd3de617f833980820ce27bbc5e106a6102c246845893df27bc4774f758f2609cc06f870c9ee70d4c2f08f718816308a7aecddd1eb9048e04b81229ac32b0c6f28d6093df27a44f7884b152e24ca7b7c1731b2d375e07f8bd31bad3db60d28ada9ed717942978bee9ed309b44674f67864a2f9a0f8c5bb0b6a000c70941219d1a086409081f1015d04ae0958f67094e16ec5b24f67825612a21a3c5af068d1bee2a88b6106461bec6d683d08b9b172c2e64f318b7209d413b8f019a4a1d222a2c5451d293bee0968f30807700ec77d4be59a8a2f92297c5450a5d2a4e012801301d5082e0e6820a8e6316ec13b84588bd30a4407089f082df05cc0b7845a8aeb362c05141d98132025c04d817b05ba07622a2c5e91526151472b8c0d179a0ca42a8819f0aea2b0c2c8819f0aa2151478085e51a2e171424b873107253b4e65a8ed28ae30f8c2b84f63807e00a23ebc29115421f5a2f5c5a109d917a62a28a931cae2f34606830b032617942f582ab0bd235c43d887868bd718242f585e911e61ec44404ac38bc22b0a2e6c5cd0b9e23e27b0c11b027537162ad8e1896df0c7c50ec27516c51c362e18b6e813f027c3868af706f62c1a1bbca1d15ca0ddc66a45458a8a37122bacd8b0aea36827a2c6091e8718444854f398c1a235a28ac4e70a290c7618e8f669e5f25940754d9589b2365417c87f29e470cac7b349df9a4a13e2244c4830912277a38ac7151d713c863748f3709f13c6626d84dd16c53c2e0548f09812e09a2783c09b19e53c0600a8d251a6e13d21b0c361072514be30486110a5e288277dc0851b5a38221b0c3610b213bce0558dc8830716e40c14eeb95123a3c27e4183830613da3bcc4db0ef13b8e32381a68063382c018839c9dbb009c00981aa946714ec5194eb78c22288274ac53b0c1228ca73fc73507ce398a519c52f1465048e0bc84b102463b024c2c53b0a8a2612731c40d095a298653080cd095139763088bac8a2f025c28b4a938c122a4a725c5c3081a16f2549c611152517ee2fd85989c6f39ec746439387360e4c6964b6381ce38da0b6c4c702da12a223bc47716c50d462b983510145392623b848913f538de06f8028882b105428d4e35819a03aa239c7ff08e5385e6e28efa9b1f05946c7817c883b154c20e4dc58c1237124bcc60d12f1333674e81fc92b306d44ac452184da14824c2c52f130931ae1828018854b05dc23882a496df102c28d47dd88321f725b6c1ed1c6d2cb638f8a5f17e604245bf4a5f8e3e29f252ecb2d086a041c5b783ab94ba0eb41d58b6a94bb33341d88b6c886b10d452f83ab076229725b7cb6f19be0ebc6674c01963a041c5eb4ad995b23002594cc6b0cd9148e2918ce8933f267c6cc427d84fa2ca23bdc0c10115002e005877a8fa3002c3e84cf7801633da438c00b10e135ae0058d6a94ef002c53b4a8f80162a3a2a5c00b0a95139e00584e68a37002c28d4b0580162c12296c00b0a59076600581d88f03002c3c04875801621d2703c00b1ec537560058f609a6f002c72541af801606ba044c00b011111ce005847298df002c6374a1580162852568c00b15a11ffe00587fe994f002c65349f1801627c242fc00b10bd0cb6005832c9a4b002c7314d1f801637525c4c00b1d292d7e0058e7e84cb002c1324af9801638d2546c00b1c0d2a0e0058d3694b7002c69244178016105a057c00b015d00a600580289493002c68f47bd8ab63a8a3cac08b018216522a4ce5d0a911e362ad8d4a8e571cac753477584f609cc074476d8876132c4b647639492392239fc31b0b1910d657c8a5a87f7385c73a431594ea04345c4420d820e040c54640a785e60c52052c1a30ab2286204aca8315d2132c57240518aa63a8a027c48309d1002e00582a91dc5006e03a821080171d8c00d800b009e2cc43d3404f801601440278bbf014a10d4306873f0f7a1e54029c0f50ee9002e15b8053009e029400583fb0972104c231401b96be025410684350c261db400584ad1d46029c00d878d1e1235e25afc20d092617e415b800a8e9707145cb40738e962d7c08480728f1f1e3c5fa8a8d038a2ff26adc5551d450a5614a829317452f065e08c869463075455b4989931228c429e8990931314c4292898897b3356c58c8bd91a19378663181cf15990d1e2dc85b50b76146478c83468497092c6f04eab8c8e261a6adcd5b0eb22c32754c27104de21f26f1c3231ecd370e0da85311575355e6b685b109f134d62d885b30926355a373c6e7053d344626e817f09ed301e6038bb902022baa5e8c6091de52eb642e8f428fa301b43e84987975a14ec69a8545130d2eb65e88bad13352f4629b8d34968b18244334333866e0ccc2ab87ca8e9b0da43a64b419a0a34441b28d1487c3378c211434587c20d122e4c5cd0b9101ee1ea83ad07fe370c03d4b2f816e02e45a2446f8c1e11ba596cb2d16822cbc1d88bd08b130f6c2c484028fc70f0c715446f88de1f8a749c38d0f7d2fee0848bfa9cd70fa41d3477b80de1dea0acc06502b10b160b582c50e4d35fe6bf85ec9cbf03c46bc47798ef234ca5e0c2971781394e0cb8f2e9c7705bc6ebc16305d12926219886108e2260251fca3f14911ce61ee8dd70e7113a61898e3b09d139264308975090e27e2709c5b50b72145264cc3cd1932) (q (ReplayFast.packedGroup 6 0x7e2297c293161212644f682d3022e0a4c58484990a5e27b417286350aa228624f6c83b1b4114be7198caa89330a4c5848117133612641398d3f0c8e26741694499822e0a4c584899b17be11a424c8c1903fa27b42978a248c6b0a4c5ef8a31022d14be150829317be126423481170aa2303427e854d18420ff431a852f12e7305c4b98b1c94632c240fe8469093228964a58e16941f341467f838915f9252e78a853d0a5e252c51a886903da015c56549ed9842042a4cec25f05be07e4165499b836e368c1754997932e3bb454f81cb1881265e6368a31184925e60208a93066d256602083368f6732ac55f824b05210a4e54481170f661254733829305ca165c549877f0f6b0ff470b42938f66256424a8e67022e0a4c2a887d704ea06ac70b80130f6a0ff2149cc210f66256424a8e6708d2045c2cc859105c625e46c58293132e0ff446e852f1301265e3bf8e9105f22f324bcc7d704ea06ac70b80130efe0ff24acc647022d1ed66a283588f670a3c610849502151db653f8ab114ca2ad43b68ab88f17074c0f28bf705e704045cc423b94fe2ac45578abd14aa29945538ab505e60f6c280823b029e1eca1d5c3ab156d185601f81850b7a33dc26d81aa8757322c1be8c9686ef25e44c5429787920ddc1d5895885271e2c149861517690a4e14b829317791e2e7398c82862b1e2c59b8bb7053231f208bcecf022d08361068314822f045c24a87b513362e945848997163a316c78a81d5036e32fa4cdc1170f6a12547338997051e26024cbcf6b132d26066108c0119d125fe6c58d8d05cd25d617c83fc92532c744948d0492e704045eb492986fa345248dc2730f0a010471a4117970a045a41dc099015205f208bc1170542246c41d82910b72381424c84691842010401984f912e52466709853506aa15ea41dc91b022e0a8424c84691842246405281a51e323b3c71e810b180203ac0128469093235141ac81e507fa2b2c41d81ed1251246608b82a11232246c08b8c2108d212644b9c987180125a61098ce2929f3b340be491b822e0a843d3481192361fb40e88810923707940e78de1194a151c64949199bbe3a9246dc60b11b5244e3d5886d8c16184c4c1482b9a922dea408ca6d1565027e04f8bd88fdb2c4c566854716411b663c983f88beb15745a983c889c33e0c270838906f62b82270caeb06fa3342243c48708ea27e21bbcce719be151c658437586ea2b941b68ae286eb0dd45e141eb856e244c0f542d9815a13820f5c2b706ee07ac2fa85dd0aee33ac6a487ec83d70adc5df82b70aee1fb46a486d9056e0b640f582e71a8a2b04063835f19de05f466e816308762eea16cc2b7184220ac5dd8d3f05b60b642158d4b10223514270821f05dd204626388108fdb25fc4ce87ed12e605dc54d891890570adc6108bbb105607ac6a28ac1102120ae48d8a03102333bc1af843b19b91eae512897e89c3026c6a287aa86ef0adc2fc82b709c22efc1bb47838c2627ea3accd8b036e3b5414845618b8a1d621bbc2b70ac207ac1738d45018e0d7c030837715d633941b88cda8ac30adc61087831a7e109c215842d151215dc40885608f070adc6108a0306be363c1778f0904c201845c144e18f0613842b14783856e07ac1738ac1018e05f40b0873489c30adc5df84e08eb31e4c13984df1f01138615b84e10be616d41488d8d151210ac6a5821f0391138615b84e11a7e2a24213842b085a3e0c3ac8783102334ec73c84a28ac727dc3068a1089c306c46108a0306be158a26fc4df09c22d8a2b1c81101ea2e9c5d9833f0ac52046467891510560cfc0f68cae8ac7253c436456199a620442b08563140e03d448b481197722ec41b48bb28fdf1aac349411798120adc08b863592c225d43f78969130223740bb8ed71d71045e15b881112c230c44cd82b70c26291c75c80570d3a18d408b499b8c2627e2408c961133628a44088a0f13da015c0bb8ef11d7130265f784950bf12dee54d899c948f03d44844a258c1a2672511c4091421280e0568dae923705cc6d88a52901b20341dbc3b71449246625d8c09158233ba1dbc2b7076e244e23285f8876f0adc5988bbf12320edc6108577176a33ac4898565123603d45064913922603d45014919856e2cc42498b7b1446246450489e90dc6291a6c0ccdd190214146784b8386ee301a522c9990c1a25f2406c80d1449265e4cb85431489289652286131449203615b8b7b144620340bb87a71b02291c6108919141212ec07a8b8315822eda1dbc2b71d3e308448c83b714113e0e6728ae50706333a7c0c4270b792dee3098b7a931b26344cc4f0985de0ba46cb82451e113c7e15b8bbe9cc3103457782fb0951307e2d0842094b7135c2b58f1e835b155403781ac8a2712b428949f18346307c730829106320ca44f8432d863a296c1964aef881a2bbc39a4e75833239d27bfc4d90e013df61ab849d08b13dee24e87309e332c241398d3f0f0a069471a4a159b1a061c10c434b8b6a1cc41a589f09313307c2ac80e114292616203858c8e5b1cb41e78f188ef313643bc4589930a262205dc0bb0b1113061ec84c08cff02e433f432d863a0cb2703cbd113610c7626d831c84970b0c1254dd5828a10ac07647b380c61eca384c1530e1113060a984c09a6721bc6ea467f87ae19fa568c86f1c0d17a656885e883eb) (ReplayFast.packedGroup 6 0x37a2121c28f07560a5c0fa86d90486045a149c3bf0779090e145804112f2037c300831b0e1a213c773835b07fa15d42bb878883eb0a5c15b81f50ab6386423441f5822e0eac38582970db20adc1458d6705260f242e2844d0886113c22387bf0f92090c2fb81f4852f0a5c2788299885a3cf214bc28f052e13c436c82b709f2137426d8b6309390a5e2788297085a0cc214bc28f07560a5c1308139056e0eac16f82971d56385c04f848709e2045c12d85c50886113400186d9013e1efc22685c505160c0c08e849d013e11342e28303089e110c14c8b62890f0eac14b84f1056e385c08b809f0db20adc12d85c5088611340018762852f13c415b849d09e2121c21582968487090c0014487890e027c27883ab022e1134221844f04be1714001876d0f7e0adc2c4849d01be097c2e28003013e099c04582df0db20a2c21580e706062dcc01482999d3a0a623b6c6d9056e045c3b1c49d0bef037c07385f68eb704045d144f1851e13c22aec2f91a860d6c2c8884e89e31d6c2ae83ab0db2045c31a84f10aa215641458f3d1efe0c7c773857716c60644120826901360d6c1fe85750f1118d627b87cb0c691d6e08b855d051e13e465b86348abb1b6415b870b0662372c2ae470b856e0dfc70b451b9dd2071454343ab851e146a1c5c3fd1ba20dfe38583ab07160dfc1c28afa86eb0dd453a473b9642072c652470b87561c2c1c0837916311c2e58083871a0518d62db85b109b61de44cf8c228ac302ac6cc4469893a2414234452396321d6c60a451b8db20adc08b828b0a3620ec2b0849d01ce037c29145f78bc22e84273852c8ac30adc2b08905161210d44cb45618a3620ec2b0458d886217f427d456181ce037c08b828b0db2148e38681bd05a5146e15b85230a3612722a2cc1116362c02291c51b161210d415b8905132d146e07380df022e102c175828b0db2171428d8d6305a507e669f82dc822f3b3c03581f91cce045a288c0e50661045e08b8bee88e703841478a7688d3385c1d5ca0f07560dec1be8b1c87572c541c18d14849712d425b8330822f01ac12580e500d6393c08b80510661092e08b806b096a12dc7278330822f045c03581f981ca125208bc11700d6399c0fc80e508d2385c270897f0756074449441f9851e045e0358e6701ca045c7278d5b1d46385c07084690e1634ec2a9801903f2165c11089290a8a14f423941f99a4214444a54117896201ae767811700d6092c29186d9056e126c0fc855d94da2d8a21ac9ed1335092e03582b70936092a14cc29900ae07ac21a87ed11c507e630081f91b95148e03582b717dd121e15b8e1688e726fc02b843486eb2f541be8bc88533314464381c515e507ae53a8299157501ae767806a836f0dd450c41a38c6a2aaa0d0c2b505522372035c11703420a4469f82750ebe2d8c035842d05f22e943da406b83420a4408b806b04ea16ec0d184310bfa16640db81c280d7045c0d0829104ea01ac69f875f16c607ac5b7842f06360a5e2ae8ea283d7068414885b90b76045c0f58ba508620f3c2fe84fb1c2e261c49441eb834606860d081170c0201ac0f5865303f310bc22441eb822e21842fc81a1177e01ac08b85c50be616c46108edb0f5a039c216842b011a1d2476e81ab193e007c0f581f905ce2f942cb41eb977e0d7404f87ad04ce2dcc73f84731a8a07ac6ed823b180e28d44c9896f12f612ec3b6423b841a1e2c0e8823a83d7027c0f588111952289414b88d883d729744ad41a183d6045c24381a10796153429185891055121e2fc81eb822e17142b081eb085213cc2ff41eb834201ac24d82d906be121c0f54561822e126c03581eb034210b407381ab004e0d74243c09f0552236c46f41a1822e06842fb83cf14aa121c291c19f063e3ac45b144878bee261c4c043cf890e1d8a1e6c58d079e2922125c3cb022d06865df849a80d7045c0d0806b03462e941e58e1703ff15341fe406b822e0684073829100d617f42ac855b136616ec2188df10e520d1a0f5c5e5022e07ac40641a397be126a035c29104ea16d42dd8d3f0b8a29cc0358227049607fc41d82ec80d70a4413a806b16c61ecc12d81b7123106860d0819d022e148c0d1807116c60bec1e583cd043e3b6c0e4452384c6155439d8abf02ca27840be41a38342068c08b85230ac2399c1e585890a9a20ae1fe87630aee34742bac82b1319158608b849b03f22b046bc4523822e068c0d0821f1d320f347338589079615341fe87630a462c740e78ca0879b126c2158d4a83430f340d082630ae9068608b819d00e22d8c17d83cb093615840fc82e702ca17f40d0457584b634ec59c8574879b0f344bf81c893673c7c24d41a1834206742e2817d0126137c524828d086216f42ee849a8ac3045c24d81f90bba0b9c41d8d4502ca2be4114856113650f3608b8dad177e126c52a821f0342068c21783cd066a29b617c87b494ab045c5df886189360f2a243c861090d044e0898c7b02122e62089c113020e2e7a103cb8b172a081c5924a35946a140c2828cdc946b31d42808c809463339466883b116e12896656876117891db6512878b0eda07445744a2599da2c7c0e78ca29433335c5e58ae68c6b31d41b88c788a5f2f4c71b449992be18344ab4293813e385a0fcc2b705dd045e76782931612045c24c852f04e634fc76c86471076))))) (q (q (q (ReplayFast.packedGroup 6 0x45e029806b04ea07f47a78c210561014e035808d00a60ad413b80fd0c12381c2e484770a76045c7a78486822f17b436d86950a923ae44d740f79d4e2112029c05300d6038413a8b63069a0d1a029c06b04ea09dc07e81bb05160ad430886091e8a288402989fa811b01ac2dc827704ea277c070406b80d6071407b800f011a032c07082071bce0c1c08b82ac840f032c007808d004607f41588bef181a06ec30682068563204c4e58877060628ac03a8b2681ef0714035800f011a033406880cb01c20a4415082b11bce03dc08bcdbf1a5e01646dd81168613279c23989e485630ac43e585fd06110ac67b582a10b920f945f3830b13aa17b436d869508461e1a0e2c0df00d7071419b83b71e9e03f40758033008201ac18380e1055b0d9c19e89d50f0e26c415689ad10b20ac450542ad8c1a0ab4204841f0d261a7c523843e80d72b6c03543b7866e07147a780fd01d600cc02080e105223db415080f786ce0cf430485c908ee121c07b88e7076e244207bc4150a7603dc2a489ae882b105450044878ff226944eb88f313ca213403a80f50a762cd220ac0f50eb90ede29d8548866f1034256833701c239fc65a82fb072e36fc09781f4860f204c4e5887706060c1c03a8b22860f28f40cb8876838b17142f18307038a3de407080eb0066125c1ce41c58bc60c1c0708291161203ac1508d2500662f9c58481fd037603841f283b7147e15dc20a81c5145607b443941c598ca30dc0e28ace8757182461884771d4217b2183c5c5060d06c62e280e71a6e16f41278a490c9607ec77e81b1075511ce753884c88df02ac1d341eb877e1df423781eb15e511be0e2875a88d30fcc55881c115a5117677382ea88b7183c244444d856a17b220ac95111a224f449a895317da1fbc75c43f183763b6c7a543e997a603fc0b18e4487cf184447443e58b9a0ad42378f6b0bda1b6c34a8c3b0dca30c21e3c19f0779081e4328909143e0dcc103424f9dce06f412783aa877f2fd45c981011545081e0da8206877b34dc78043ab90760baa1ccc1b503da318a1bcc0df1eed0dce52389f886db1f3c67943079cfe0c1c7314367892e0e621abc4d30a150cde20684ad01ca2982196c55306421e6218dc31716c50c0e50980f5123d0b6e748859085b3134c2848e6d09d50a5e16c8373052e340c1b68cfc85b32d043a68cff06de33e214bc37906ce3432146c4a5095617f44018a80848716e42dd8b6f0b1908ee740820d8c1214ca0fcc60d143d07d65f484a483df083460341ab85b63a320b7c6091c91038676780e0822f026438940e182de038472781f5022e1d4c00e816f03ea03842f48025022e105c196801302de07d40728117120a12740d5838b03f106ae01285e11ef903860b781f501c2039408b8753093a385c14b837e83433cec4b1416f83ea045c3a9816f17de154c2cc81a117de098c0b785530356359c3df855d079106865f781f504c600740d581170bc206840b78d6704760a340f7423b803a154c148830307a107be0f787d6835705bc20e81aa83df0a342e284170c2a16f4065849d0ef106ae0d0801d035607d424e890507fa07e20d5c117034207d40f78291007e2c240d541ef822e17847bd41ab8bc2152c24e8c22834305bc0fa8117096601440d0801d03561efc121811703561efc259805101ce037c196823b06b607bc0ce82d8847712cc18d823a848712cc00e82910e5a039c181823b878e0f242ad85f51b6906ae1ab84df143a1c020d0c16f003a037c19681f502de12cc02881ab04863b6c0d0823b07f906864c38e8b0342264464288dc8487045c0fa82911c2e16d4398823b885a027a0d5c4b3022e102c2e285e10476061412183470e02039c26f81ab0ab61e5a121c28d1efd08ee1a3829082df07d408b875302dd08ae2b0845c82df05bc5f741f992ba0684674416f82de07d43a9811682df08ac13381f502de02ac3ab816f015607e4115826303ea365c13981739e321f5a0b7c22b03ea098c12f8267003a02bc71d81f9022e05bc0b982e9093a05845c487d30fae105c65a84aa82e705bc115825f04ce0074057811702e605ac65a8b0e82df08ac00e81f903ea045c0b7825f04ce02bc71d82e9093a2e2422d416f822e097c00e8267015e12740b741f98456045c131825f03ea17143ac8243015635141748d9703f200fc6cc8f7504760f9414cc3eb1af108ee3bd823b09860fc422d842b16e508ee01f83e707d2116c14c842b0892327c2c4823b180d0c0e0208728848708ac0fa825f04ce0074057824305d205845c48734848708ac12f8267003a02bc0b581730e6908ae0fa82e70456363c177422b83ea0bbc08b822b093a351441d8d3f007e3dd44e8422b83ea0b9c177816510760b7419d81f51a7e09cc2cc85550fae194c1e541f5845607d453d81f5056e385c12180e501c2373414bc975066d090e072849d06fd08ae08b82b70db207d41158e4f0486171406d80e501c20a2c6e68c4d120a10541c585770aea257468e42938ef213d2121c1f504561b6406d8472845707d428881f5056e1c2c072849c83eb0adc08b85c5052e07d4149822b1ab2155c24e828f0c6908ae11581f5056e3732115c5c507560a5c0fa829305be0b9415b82430402156c13087bd1d5638643f189050456345460b8cf5163a2df46508d13165e0544022802b047a) (ReplayFast.packedGroup 6 0xa567aa8295178102d605a89668b9f05ec05745cd8b9a20a40cc881e8b9b20a443445c981c20abc792428789aa066c14386bb0cae0c2c4c286c08b3f09b40da86e71e1d167626c85dd0fe61614056825106b22b522cdceaf0e1e34220f3c52b04b206d40f38f0e857f0b5c15f45718ae225da2c4c2590ac115c6306896c8ac3065437c41e58aa22d247358f0483a307440f28aac8abb2b7c63881d3198d152e7a2891e8a931f9c03a88268a773c4c252453981c20ae20c2c5bd030a03643c04533996a0e5a290c5511b91144606282ec8a17052c06680ee8a13122c248806100be025c00780f889e321240ca889a83f700640fd411d823a164213ec27d06b10b060cd826f02360b04763866c89bf2fb47a98628898b0d945c6448b81fa03fc00787b888d317147bc43f389160fcc26281c108d210e453244c5953210e453143f387e607540e58c688917122c21c8b8f0e96299a24ecf5f05a507fe0ff837e822f262c08b895e891711a461e405d86be0d7404d805c8913014c1958c8c890f0fbc31344838a9a1382239c4730905043608682e889070ad46b444738c1a1844239447f9c4e34da23dc6eb0df511de6b4860d08e70abc462446b8a72153427a44618c1a22e222dc7c50c1a184c51d444d8aee28fc660443f9aca04f2086cdd305cd041e0cc81971031040e0818a7d020e2dfa081c103021a298a21ac60d12a91086305878287cf25143058948811739ec04583e6882b3cfc1a64411822e3caa1f3c4ad03e907e60fc8a4283eb10340fa40f7815202ac2bf40518822360a027c2b51ed60e0402780e500a218241f340518702013c5c2805101ee064c3048db71e8a1c1c2e786b50dbe1132028c4b700a10f9e24189b487cb367417443cd82860f221dbc5531ab90eae0138b5c809f3dac02742438b9e3d0a027c5e50486013c20e8bee841b19cc69c404f89c6083429d82b5009d0e1e321813a809f17945f786470702038418c8e9715421824027838707563ddc07e43ab8bca18447a28d9f070e219c03a8f77166a03d44fd43878bca3b6c3088f451b3e219c5108075036a0a3c5ac404f8bca013a1c0cf6b04850d9e1378f68869b0c4c210433780ea2cca18cc2b501ed0c262928c90860f0cac1e642b3895a3982158c4ad15dd0ab61518e748557103c39f428b9a6a1b8213ac23f0ae102e605c8460849f12b43ee41fd88fe09d207bc5e517de191c07b41e196ca131a07bcf6b01ee07f412780e101be0de407e81e10c121eec308890b13f603d413bc1971725093e0298bd10487182430888b312163d4451341fd8bca18240f08787090614cc30885490b9e242a08bc313061e25aa07bc0f700a6182408b80e51e9e2f443dd8eb7032e18447a28777049e07f44dd411797a217943088f451ae228845bc852081ef014c74a85e5098a1824029879d0bca381c2f686db0d62045c07b89c2840f358c17541eb84a60baa0f0c05317a1071669b8e4a80f702dc03d41719cc60f2c17d8e7e811705c439a406b8c8e2fba029cb850b82014c2a8871a80a70ad403581c507ce2e140298c2f19c2098c6068f2703760782029c06b170a15446068f27037607140298609011626943fc884d03d6279a0fec075036a2d1a029c05300d638a40e2cb85038a30bc68b8e2b17cd0716121847b08ca081c03581c51ed6179430488d5006207f44034243840e2e147b5824306162f9a13ac59d167a17b2121c2430db617b42cf8eb284871a54211420780a63d640e2c1c50b9e2e147b582070bda1b6c6be8628840f11ec7b58d1717ce38ac617877703fb182443389bb00ea06545aa41eb836a065403a8b4680d701ac15a81ea83c3014c2f281e083d7179402981eb170a30bc30e8cab030e098c0f0c2b903c107de21485fe83d707ac159805305563d620f5c1eb0c2207dc245883683ef07ac7b58b85181a07142f38611032a07dc4bd88d7036a3c3c136865d0cb2192414f810903d107de3048611137607ac0e28f6b170a182430885e51e8a0654787865d0c921a146cf8c0d03ee07a40da8a2083ef0e041c381b883d71f045c28c0d1ed6071430881eb0bda1b6c6be8f0f1e8907ae2e585cf12050716029870283633be473f405380a626245c2805301c230bc68b8b610271014e0298019036230345c241b183622f9c5c241b180a60074070832901b634dc726805301ca116c029801d01c20c642f482a10f3a0c2c0728f6b0bda1b6c33586950846183c4f7408b811600243ca40538c12014a046c1f705be0b2a029c5e5003a014c0d881c501c22f9c1398b090f0a38d456d879d1a7e0a847b5860f186224740468a2307550716584891a83630384035cf671709014e00e85e500a62d840704053856a01ac304861100a626ec7b58e07009f182402785cf0f0e120c2a4404f91e6013c241859b0a91045e2a485ed13a60c22029c05300d6182430889bb1e8a03841bc8609146612343088e071b3e219c510824f00ea065c26981b5184a2d1c23581e915ea043c5f8406b9e8a0384029806b011a045c148408d811a03847b58b0903762fbc68b805917ce0b4c69282e505be032c0f541179e622fba046c0e10b8a178426c8f6d1e5d01ae070840b064a037c24683790b1a090c2d881b080a7023408b805300d609dc13a80fd0c1a3a046cf8e07134210d41b98075032e2c8c3bd8da905a5)) (q (ReplayFast.packedGroup 6 0x2d641d8821a806f111c22a8112800f001c63d861b000a192c0678041085a05ec0754007800e119401b8aab021e044c05ccdf517ed00de23280050b6a16ec04980370172117c17c885f1b2102e600285b50b76035422a8458800f026c04c8093000e2fdc0618b890d6101f60ab815b17c613345cc400782ea001c2888aaa80f302f405f8aab17ee001e05c86e4800b01f463d80051556001c5ac80bf021e2fda003c005155601f463d800718f2025c03c8c73022619d463a845501fd01e6049809b000e026403c8bf717120014555807d012e294408980ff0196115c22982ff19ee22da03cc005155601f4372400580fa31ec00382c318f202c405e80c316b22fdc267800518e60ec403c866b18ee0f5410682f480f302f45ac8c79000a31cc1d8807d18f6030c5fb84cf018a319c16180b10e0a187c3488343080900160028c75018a319c00382c318f2026c52882f9071e2f741ac845118fe386c2c58232800b02f45ac807d18f6001c63c807918e600141d483ad0ade31da002cc7907ae030c5fb807d18f6001c16180970cfe1a34345867d0d0618640538005068210cc21c8652814f02f45ac80c302a62fda03cc0c317ee02f45ac82c318f202c41d8802f0cfe1a34345867d0cee186431e80a700f22e6420d813119b101f60038c79016201f463a80bb16b2056406280c318ce2fdc1188c73076200bc63f858b098a1a2c341861902a508ce2cb87aa8463186c0acc007013602640498aab02b22fdc5c486348437024c04d80991712319c63c80b104360964262868d0cfa1bfc2198a7882b305d43254153816201e41ee86728177001c05e80bf0c9502e622582f280fb001c2238517000f001c03dcc7d18f2132c016cbf701862aac0638634800f31e463e82c3060231d40038b59005a2fdc06180c71556319c015804b18ee077c12b807a8097030c55580c718ce02ec63c83d9058602c402583ff0d1622dc30c821b0402081432c404b98f2026c1d483b1100231ca016c063009631e4161802d0172054c55580c50686319a016c0bb18f20f640a98aab018a319c119823118e23184338868b0d0618640168c7705ee0eb41d0402d98f202c404c8159005a30740c08e3f049a080416386df00f905661d483b11cd60bec639415380aa05d4069c0970c4d02ee64080bb18ce03140638bf700960b0c63c809701a6054c369868d0d120564350856d09822f1421980fe82a702ec63380c717ee054c63c83d90ace15a40ac86a5097d056616180970cfa0d141ef84330ca5034e5fb8c8100c631e416180b90b0631fa05dc063009631e41ec82c30162025c11a80bb0d1218840ac815d17c62e6406980f8800f0c0463a8c7d000e31f463b8069017e2fdc0608c67009631e416182f118c208c405c83438b1631fa178c0c1017a026445b82171c7d001e0608c6718f20f6416186bb017e2fdc05e804b18f20f6416180b10d1a1a2433e82f10e1205640038bc517c60d042198e7a85e3030463380bd155631e404d8235046232046308419074e009c178824d068613fc51c44198182319c1188c61046a320405e85aa860331f436c850d18ee0c0420c8b59017a03046338235046232046308e6b0b57020c72088b6883331f463c83d90832187c348867118ce031c06285ab1555106663e86d90a1a31dc18080930dce2aac0628c67046a08c46408c611cd60ea401684af183a10640c08f628dcf143463b86e718ce031c2d546e7860208d46408e6b0752095c10d46e5821e31ea36fc13317c516ae5fb8055012e16aa286cc7907b2025c36f868b0d0618642868c67018e03145fb8aab0b57043c5e28c7b089e03fa286cc7914a208cc11a823118e2320463086e516b20eb40168c1d03020bd463980430b562aac04d809305f20e3c014835b1a8214344b246e598c202f45558c7f03ba307410b8d4e8dbf0b0c63c80b107fe0eb45ac80c10d76319a36ccc7918fa0f64161809116b202f406080bf18ce1aec555804517ee31e41ec80b10d1205640878bc517c639f463d467185861aec63c409198f231f41ec82c30162026c03180911732011c0ae86210c561a2433883ff076231cc25e8433086e1b067168c7a8123026c04c809301222fdc0618a570d611aee4c78c7e8d6318d455541df955600ac0228c6700c631e41ec82c3016202641d6807b07fe08041028689116e31840ac8a9103be2f8c1638c708123018c63c8c7d07b2024421986b10e1201142458aaa8d630b0c63c80b101361a241ff83b1075a31cc63b8e2d1a7631ec1c7810f1555024663e815300c631e41ec80b1012201146ec8aaa858731e41618c7b070a31fa339c66b18ed0b0e1b18c79013629443398c7f07120dec5558c73018a02f406182f91c5a1c3c6338b5917ee0d6c219844f088631f426581531732011c35d8233046a08c46388c8118c2386c16186b08d7731e41ec806301620242358c2331b2231c2339c36318f2068c63a83651d1e31ca335c13309422f8a32cce4118c1194e07f8b988c972d9c5e246358b56319a313cd9917890e066888de4854f0e0415346078c0e317230ec4b70ec910fe5c38177087d1856276869b183d183e1388a9705ae19b43338d768bef0aa447f45d18bb2174448f43f387e6265a2fac42d1e6d0dd607a83630bea01742a6835d004a03f41ba45f598422f3a2f3c0111c1d) (q (ReplayFast.packedGroup 6 0x34240218dd0813b2ffc04e8647108d02d62bb8cf0814f0fc4002409d813a2ffa03cc4d70ad601e204ec78711d2029c4ec80b512c614f404e88991ea2277205ac09d113216fc05389d9032e278c10085f1139a23a42ed82a901ea3a24136859f0cae276c331869f0bba37dc14e829f08ca0b5416b860503661104498843d067a101c05185350fe9027605389d91e3e0adc07089db0be6149404e80b911d1029e2a8878711d2029c44c8f1f18923d5c05b40a78f0e029c05a827f0f0e08044b185310186276a05ac27f0f0e0804061878711d23c3c32e8649054606544ed8c49016a07a402b8962818715442e085dd1bee136460680bd1a1236243db87c90b3902c65fd8a7e814f17c44e68551014e171c2ee89db11d23d5c62480b701622262053c5f1139a17cc15080bd13b6175c05340bd9ada15445e680bb871a3422053c2b71132029c47440b98bba276c62480b5113202de15b82a9000902d62f889cd0bb602c615180a781ea167a04ec5dd1eae15444ec85550fb2211c4ee85fd11d217c44e680f501222ea40f6893104ee28540d44091899a092429d408f832e206a046c9cf08fa27ca03ece5d0b9901e60f68271057d01b60368e4d09ba16c42dc85b717ce0ca42a88c0d00f206ec0e182d31a2e098c046875f00fa34dc055834f1506032c231407d80da3034290407b80f601f459081d518bd01f60f181d7154901ee6608add03ba311203cc06d006b00d45f383291a2e34b2037c5cb0ba101b62f88bee808b0114002404d993634642838d0c809732742828d0e808b1d846c04035806a34b42f88d1717dd010619d8d291c9900be07680eb007e34fa016c9f104d1005643f8d4a800b001463c400781da03a40688430800b00546cd8015000e2fdc0a180051a6200540038bf70a7e36942ad8aab005a00145288113005e0f042ff402f9b4a00e40a1853f1bda10ac3678dad1c0900b600a800717ee294429f83c3078a17fa00aca51005a31cc0258015013a02ac0228aab02260104216802f05f20e3471689591a820d6c22184d90a5a25942fa402f96b2001c5fb801502c2059c63e8c75008a068c0258b99087600bc63b802d18e62aac089842d008202ac0bc80eb152603445404045805a31cc0028a8a805f0eb439c401580962e64022802d18e62d640038bf700da31ec0898aab00b631fc1b1838f002a0b8c638401598ea10e400a802f008e02dc031815b009a31f46378c81146a189433e8344809b31d405b8063099201bc0268c77075a164a037cc81146a160c13a406d808a001c5fb804b17322944002802d18e6186c55582e318e2056c0238b59016e05f4098813f1cee2f8c064806d18fa0f643b58c61048208540fd406d816e018c002870f18ea0f5c3b58c610482002c5478c8118ee08fc6d58e828097001c05c404598fe00140168c73151622f2016c005005a0d8c1be8061155500b65ac83b10616001c5fb802d00960114171806c808b001c5fb802f1556011405b806305c631c403782011c3e186403c8dd3029a188c11c8213038501e60038bf70402387c30b8c71005e294403c8239042a39da03ccc71016e018c03c406f800e2fdc1718c71005e2aac02283b1016e018c002806f02621c1430b861f0d2210042c08269045e01e603e862080df001c5fb802f076202dc002806f0d22001c5fb8a5105c631c4555804500c6374c6e0814d02c63c2c3158113047208fc6408b73038638f40d58dd480df10042c0894e80db31c4036806f00e221bc5f18c6107920af43aa404b8d6200b6019802c806f18bc08c402f87b60f646408c6f18f9001e002800700b22aaa016c0051a59001e02a8175178a38ec02a81750c4d001601b800517c600bc5ac81330059001604b800516b202f405f8626800b001463380c7018a034a002c005006e04c406c8097025e0b2463082c518e208e40038c7d02be0954102804b00f22aaa025cc79000e31f41ec80050b7216d42dd80b114a20154022802b1bd61b5445b8c77076206146394037806e001c03d4037806e2fdc06380c3005e2d640038c7d014e023c04881df18ea012c63b40a7816231e4161800718fa0f640178b59006e2fdc0618aab018e319c05d80a718e6001425e8433016a2e6406a86c6817700ac35186a70c321a3c03b8259080500de0178b5918f2001c63e83d9000a0b0c058809702ea132c01b8b99014e31cc5e28105019d02d60038c7d013610cc21d84370d8231d2053c3b109ca1c12017c005012e00bc01bc0d501f100be05f80bd1789001e01b80a7005e2fdc0028097017a2d64003813317c61c9c03cc0330ee9001e03c8c7318f202f45ac80a7000a001c0178bf701761c1430b8637016a03ec1628b99023e2f8a05ac0c5005e0bb2053c07918e600bc1618c79026200dc06280bd18ce2d641d887050c3e1a443a78c81016a0bb203cc0791556029c067c61b18f502ee0a8814f18e203ec5cc40a7805e2fdc00380050b7216d404b8a51020a035c5cc407980aa00de0178007000a16e42da809714a2035c5e2402f800e026c37f4007806e030c5fb800718ea111c22a8c7b020a2e62003c00718e602f45ac802f18f20ec42198a790cf61a0c30c80a6806f001c6398c79155600dc63a80bb089631ec33a807916b102ee219800718e631e4555803718ea29e433d86190136025c04c8bc515f2) (ReplayFast.packedGroup 6 0x40a0d1c4d3055a0664292872e82e310346c181708177184c04e40818aa22f3405d808082ab0a8c0f3411f82aa047a0cfc0550a35063e131899c831b0d8c1c54185834a0f1a0a6c48d1ee504863c98120816f024c0ec40818aa202045e6814d063e02da0c0c55d03a22bcc0e78c8682cf3ce446f416392c618344b54161842616620afc8c11211055e0fe809c82a73b6c0df8caa81870b846b18a7f156e04143168a64817b002c5ba8647115d0206606831d0b39002e5bb815311561c0c4588df710fa002c04e8f1d1bf2227c05e888b11522eb40d480570a7a03d455185091725002e00581031d5221f44568153115620740f687031162020444f84090bb602f445484d50d6619b464a88b2817b17746068551017a36240a6408190fa22b40a988ab001620740818703116217c444588b3152e19b43408081018622a2005c1531156002c4548703018622c2005c01902a622ac456800b103a1f84449807509c61c0c4588df708ca065c0d48157111637e4111809c82af0c3c29e8b551c16315a0a9c4ff0e0622c4456881d02a622a42a888b310fa3d5c0da8079020600640ab888b02b30a2c076415786c614c402b8eeb1575054e456881d10fa22cc0a8c5251d4e39b452d414f84de066c6dc865d0cae1b143348ec30c063a6a099c2a30ac104be3098102824725ec2f889f482070f9c3e68133025e221c08185f1024637e449c8943127e02740a78199081210544964133820625043e685f1025e054c443412f8f9a3c7c15b894111920fc406741038f9a055c1f3810302462502081c9250a6213fc1f3810302ae15440a8892500ae04cc775812f1545040e1f3819301c2221c081815f02ae15440a8861d1e4e13f4478803d04b9040e0ac810282bf0654417415982a209fc076415181f21f32081c0e1110d03e607c81570aa23afc616814d020503e64a280e101f2221c0a88df7128103e649289450a86055c247893900ae03e426c8f23119224b407a83f7163214245ea40f9924a123c07c415782ae0f9c0a7893e82af038444388c9124a24fc496830f0a7a066458882ac82a7232415181b50bb223f449c80f5053e302c332415191920a8c26f894281f3040c0a88941119203e449c4103919225040a9893f1d7e24e407a81b50a4a055c2498e6702063c0c1f48c131745055e49c8941119203e44924153928223242a8828b1d7e24942358939067e3d5c520415192822514293851f0a52251c49f828b1249053e0278947029e221c2a988c91e3e0adc4a08f57019f0294067414f9192013c4a388fd05460544492853d029d05462f88cb312723bd404e414f91923d444a141239bee15446068bcd1a12064c1c682f9029a3afc091414d8b3a1f2a099c941127215444928eeb05b61d9a097c5f1124a015c54481931192048c4a08edb1b85048e46480a51d7a119404e85511d5e0c2c78f888707f6108a081c887105e1cac156408b825e12b45178103083a3a8c2a880e5092626847038e231d02123404584651b3e3d3c03a81970192048c0bb813d0c7e190434086310ca21c1c08c81e30035048e06489f9024629c45238b2a8247291c5914103892612b42e181030e66381a081c4931c4635c451789a1095a12340818d9f18d6180409181f5058210d44a34103892628bc256848d0262040c196800b1b263b440fa41039ae204c451789a10336022c74080751df206c41588e5f001e046c56080e9027600fc019863f02061472097c49317dd04ae03a843e8227046c1c340df81be039c1e38f6681f7038423940f9867e0dd2078c03f1e8d03ae70684f681b3136c27d40238156025c05481670fa22a02007c0231df5002e0058553095e3a8c0078e1d0351035e2e08c28810706043cf40719ca621ac0ca88b8801f12bc2a98071001e3a8c07884a1010617fa060c5cd1895020e2d782d080e312bc2a9800f00e212842ff85c501e101c6005800f095e154c1d280710f3e063c00887d9074616646e4808316ae294c4384083831e063400884af16ca347c26380c10e020ccc1ca40718af20a32007c553095e17fc2a98a850b5a1ab400584af0aa6373c64c400b8aa612bc06c800f0256098c038822d044e020c005859480e3003c2a984af0bfe11246d380d900e2085c542407184c616bc0d6855304520b2c0418a8d0b29003e06c8553095e12841d1800f0bfe16bc1318b65059a0b445af808301ad003e06c83a50746128403885530046003c13d8d3316ca0b445af8265010608b425784491b4e3b8206cc0d9095e154c2bc84a281b3369c07840d78aa608a4116839503e61e02064ce310552035a052c2a9014a0ad448480a50542242c30589070c8e209c2f985df11ea2efc48185f90e8e0abc43e80e117be0fc424981931eba00fc04e81c91d72095434c86b50ca23a9c1088901078e032406d854911c1029630680d9014a0a8406b891101c22efc2fc8bdf1e6a245c24981930bee23cc73786990d6a1934753891d0c8e20b2052c0a50c1a035e15a891e814b03ac15080a5003a03842f9828b16622f7c2d881a5033e378c06b83bd0e92036c185860d11ce17dc41688f30fd210240bb8d7281d7183406cc2af1101035e30686131239035630588fe81a7182c45240d185aa348a067c1b5000903262f985f90b62177c6158f23092902e65cd84e903ba088a05bceaf0f96)))) (q (q (ReplayFast.packedGroup 6 0x17e415b808f0bf20adc0008a7b000e03b2000c0010bf20adc05e8021086601cc124805080e700842fc82b7000202f421984af012202c406a8a7b00a301442fc82b7000201cc306882080e717e402882b703520084238807303f62cb2039c0510bf20b946d28997030e01ca06ac5f9056e093c07640b18bf20adc01985f9056e017625b8ecf1cd20172019c0331d9d01462fc82b700a2023e25b84b301d902162368471013901462ad80178b5235b2000c0510bf20adc07680211e5a000400b846717fd005e236809c800317e415b805101da12dc02e8a7b0b7e351c01082a100021e3400b405d81da366c6c2850a800316fc2fc82b700ba00040764017832a066442e8817002e212202ec0ed0dd20eec71340518bf20adc02e85e700a20c1c01f8dfe80a317e415b805d0bce00842198c210966014476782ab14e202143c68b2d032a205435e8c1a810b008421985f905ca20ec6a28da106b20fca02ec4b3004229ec028805d0bb609b4042847506ee11c44be878d050e306a042c05d004210cc6108a7b00a23b3c6e286bd0bf20adc0d48377020e000202eca7b0bf201447678021056e01746e281a9102a000202ec47508e2235a028ceef1b0500062fc8021086630845c88131153e04045f982e105ca050c09f8c4f132e31045a88be1030e0004619403d9dde18ea01cc12300b900866fb80208063182c08b40218bf2014415b803100421b32018c051007200c40a480210bf20adc1508c21007a1ff445188f9135227f431481990cbe190c0428537140a30bc108885300b201d438f813c810b17e41508149007a23e415b88a3004218a432e86b500a227f40cc80ed09de0c2c1e5403d80a205242fc82a1007a02141d988f6810b00f42fc82a10bb206d40428d851b760bac16a81ac810b06d42fc82b70042179c0dd8149184201540aa80b080ab1c7c02a8ab7020a299201ec1490bf20adc01882a100a2008461085e7037621ec0da803d185e034a02ac05503aa02144cb82e5033d0216084810f17020b945cb403d9142023c01e8d1b184901462fc82b70042056406a403981aa00842fc82b7007200ce076803300a100f643d88a310363b94450403981aa0584190839c8063052406a80211b3600c401c81bf03763b6c0de8ee70022026404240319ada16c46f180311e923c1c72340398bf2008415b86cd0bf2035401082b7007a058401c805082c300842fc82b701d900f66cd802102c200f424e41619b360e7406a415585ca0b4a0a4c5f101a905060cc8195108101260248e00810f06fc3658c04810b02146f7808682473be4076835b17ba102c115405d9ee203b2010cdf71d7a017475e80211bee0d8c503860d024504960cc8313050a197432f86b50c290446088808f114104460cc81d0804313fc01080d59d7a01762b881ff1d1e017414b408d9ac61172010c149004204942fc82a11ada17c42da85c7011a035442b860b10b50356088815501a9044647d8a11036a06b416a82d712760504166408d8bf200842f88d6d0b6213fc088848b02c20b840bd8ddd1a5e2a2c00880e309f206ec046860b11f627fc0da8525041904462fc81490be235b427f82b7184206340fe82e505a6304c0df811100f507f60b085f9056e35b40a484ff031a07f401084ff0292213c2f88cf283fb081c169418d8352389c5548b0282c3052402c8dbb05d600646c84149829217c46b685b50b6601646dd87fb152a36420a4c021024a13fc2f881490ab230842bb8161142223fc5008a0d09a61c947368bec82c30584295856517b62c840848d1c82c323ec4ff8a090a4a06640fe41498b7e1c6a046ca1111fe275c4fd852b036a11f4650402189fe063410880210292098c27f85fd1eae023416981610f2102366cd86dd0459008627f8021042206342fe85f1040a0232108c0990136099c4e8420589fe34b40098360811b13fc010818d0bfa12d410885f905ca17c46b68f570b62049415b82131c9a1e3c610871f040a066404642138bf20adc71742118bf23d5c15b8e2f05a5063601084ff1eca006405b808907250446039885b0ad62152044cd6d0b6617c405b808900260d246968cf28113330c70a890e80433af408882110222004c02f84ff004e00842b88f2d0a9a02240c642118026017c1fe857082233b3c27f8f2d0ae20d7410884b50bfa04447328dfd06fd044627f8f2d0ae20d74108824b022108462248ecf1e1a0442102c19f14be2adc0da8814824b3af409241539dc22c0a092c4ff0bf20adc43d88a7040a22940928f5702a6154440d88a102a222b2092c5f9056e0814452887b036a04941708bd3042232845d1810517f9084629288a109621fda092c5f9056e229c6b6887b036a049444282d7190e320c29885250ae2228455480bd08fa225a092c5f9056e08144528d6d0b6216d443d81b50e460b2c1668e7b024a083429885250ae222843a48af11a4908366508ba30212041455d8d850ef908162fc82b70c16229a0feca5b1cda1c1a0fdc60d00e107d61738213059507a63068a0683cf096400d41df8842158a069c0d3114d07766b18ee705cd076630680bc83af3be41ac41d1832a2142050c0a109ce121a017c0cd1c4204fc01741cf836a029a058c0b1170106c61578288835b09b472141a79b2234b2006c01f001a069a003c32b1bfe00fc00341ab8c22) (q (ReplayFast.packedGroup 6 0x2464cc888f1256162441e408f81c20764447404d83520302025c04b0099023612381ea8103065c51e403d807a154404685f101023c146e383ef0afd023601e8001011a12542a8859b09861482046c551106100f62a8803d0516023c15b8bdf1e6600740d281850b6600942f48e350119023e04786470aa2060c19d803d05163c9c72685b10be6063c17282a1000213f41c8830b0be202047ab84650ed2002c04e88fd1d65023e01e828b0c8e38ba01ec449007a00040708091091e12dc076403d8aa2000432380e1011e060c048809b1a12123c01e85ef05fa024a048c5510002170424a842b0bfd00f62a8833b013e038404881671dd6097c2f98bbf037a070c06785df007a02244c9897b09760c5204fc00105be17cc3d385b10b5210a427a409b8aa2047422180d68127118c7798d988123024400085511dd6123c04082db0b8217fc214809e8123191c2a880e1030600042e08495012213643e48d088123154432380e1011e04743d380010bde12547758f05013e03dc0488f2d01d9024617e8d531ded02060408df6811f004c6c48c2d063a23c2046c28d169212aa025c04b0a061404647408983d227d2042c0a51ae901ee18f80d880ef1374788406380c635fc0d54073911e0b5c44140338066188a034c3130332029409285a30b4a13b45a7834c80cf08643db82ca80cb3d745ef405f8a4a0b62024c04905cd016640c888f02a22232024cd3f12d20862022c19503cd00ae2228f12802301840628cbd0132017c5448011189607046d080048047008c177826100b2191c5df85f30bbe00ac01182ef1bae0114773800503a629a42bb8aed0092160c5724049940a03d448a40459dce001428181d30aee2bb2011cbbf1b0a07740e48d85008a087c01188310f4d008e2f982611b0a011410f804905c616cc00084930b7e39dc549802f02fa008c25540498b7e1c6c6934045977e07740e1402b80d200ac05f80451eb600ac034821d05cd01160158073177e077403485bf028e070a015c033177e01cc0ee800500ca2bac03485f30bbe375c5dc80470002191c1008b71005602cc0e4826104b60b8c66387a5047a056c0338045026205e403b88750c2e0f4c024404596e2349c6a28ced0afa0114678838d07c628c436a40678c8e01cc5df81dd00ca17cc2ef806680e73614034c2ef04c201642f985df1bae07ba033c577016a0114241857480cb01941308bbf03ba17cc2da85df0c8e375c0f782e3052a070c1f681f51c422b5c4664065977e07740e440638c22002a02eceb101be2fba019c0330c1200cc30887a880ab03b42e18ede80a306546f94043891e15c2019c0330086000423285bf00ca018c052805100ce352c38d84af00aa0174248806902ee04d431f865b0d2e108c20f85a505061c5c186871880d301a403186ef0de20fd4186842316860ed202ec05d0dfa1bd437186ec80bb01940318177026a18fc34b8e6f0e4210fc3a0405580ca018c05e87450d921bda028c04300a2015404e4051808616fc028805580ce20c2028c0630e3a1cf4033843f0e361bca021c2b71e3e07743cd80cf0ea218343a240338faa18343d140319d7e14e2010cebf060a2fba004c00900860c9c01080e9019a380c1594021860a00cc5f74009803a00240ce831b0085007e4dd86091371002600e8043062e2d8c0728043064e380c00f8ce11ebe04e41bc8099037a0024701831900860c942468ebd145e1504010401f803e00c40728043064e0c5c246817115a207cc16f8224809f013c7034043891a0f2a019c5df0dc100c624680e706960a42010ca3f0e76113200bcebf17dd001e00c8172800337dc00080590bf2008400082b7002e10cc28b80ed024e03ba000c0210002005c019800700620e6c1ce82f9067100c6219896106620dfc1bb87ab0a6e00c46824007804210cc0288043000e0e6a021c021086600cc028805500ba010c169405d909e33ca02ac5591a9617e415b8017096203b2028cd6d0b62005c00085f9056e0154021855900a213d202ac5f90002005c15b8d5700a3354c79b4043802e084a019c017000217e415b80330aa235b473285b101d61d240218b3f1dc5010e2fc8021002e00cc2a88e651ada10cc04282b7007a03b40c68449028a098c722897315b207340f180c2807b03f41f48e268067005c00085f9056e00cc6f38f3680670e7400b8001004217e415b837f0c8e06a4219896106ee041c62a81170c1a068200bc051007a005c02884b51ada10942da85b10bba16a468380331b363a3c5458dbb1b0a0c5c04987fb1d5a023465381a7058e0642019c021086635b42ee804303fe00ca021c051084a037425a8d07062e014425a8d6d0b5217742d885b5002e00842198cf3073602b404d8d3d000e0644169821504d231ac04440338bf200842198001002e35b42d885dd0066308415b8dcb06ee06ec16982e5165a1e3c0cc8055111a06d443c403385163934767857703fe15d4019401780a212d40218eef086213cc00b404380a200f42fc82b70756000402183351bee0084219805d06da3b4c6bc405d80a212d42fc82b707560004212802108661b7404d85170ee101462fc82b700a2093a003cdf7000d01462568eef0bf20adc0288001056610c2028c49f1a0e30e2019c7891dce01ea003c1bd015a1d0a000c5f9056e000402e80328003) (ReplayFast.packedGroup 6 0x5342c680d90b62137426c8e1116c600e20a6c077019610bc2fe803f09ea384469b4077885610bc2fe82930013002400b814d00ba1e8403b8f66829b05340d14197832e1f1a0d1cebf0346039408e80870012381c20587c70476367c75380750d6e190c34381a70ee60e7c2568f610951069e246840b061612b421841a39d7e067e08e8e071ae2067c30681a301bd028605680030141069630688948343333c572817f19a9020604080fc821f1e4c0874117822e1834097419f8346152a0cec06b0031066e6018bb2833305e42e740eb83361cbc075415982b203e421140fb96522a5a02ac52d00a9014e07d860d00a504ae095810883231834473418f8a4a23da0c6c16702a624520c5c0f90f0d006e1b2801a830f0dbc00d417f86d6006a0bec371003505ce1be801a82e30e2400d416f870a006a0b3c5310035058e29e801a82c30dec00d415f86d2006a0adc38300350566240801a82af0cfc00d415588f2006a0a9c54300350496052812482a30a3c0a9414f8b022fba045c08b092d02162ec808482930294563405d851601720a3c2af1d9504e64b883e0826b0fd400d41338ae6165a07bc60d0a95002e00580f68117002c045412f80160dca095c00b14b102060058080809b002c02640c980160322091c00b02bd047600581f8822f002c181410f80161cda084c00b13f1041e0058804820b002c43240fd801621da07dc00b1451037e005890880a7002c525404f8016272a020c00b142500ee0058a2c801f204c005c5e500d6013c2f28e71009e002c020808700a6003c3af8b85064a1d2401f80df08fd003e01d804f0016010404380530bca144c0078eb1007e178c3ba81c48077013c00580410bca395c5f7400d9ac205fc561400b8c1217945f7804f007613642a8800b179a0c2c0068c3f07022b0a006cf6b056a17940b7800d0db618443c386951aaa27ea01dc0fb009e179403585e517de002c01d83b7185503ee07d804f00a63b6c5c286471c7a184408180fd0c12288207ecf6b0bca2d147a283991c4503ee2f2806b0bca2fbc00c804f0aa2002c01d8053046e003c0c28e84807700ec005409b9ad6026a07cc30d003500ce31c803281ef02940e781f881df3ae42368ed6813f154c04f408b8116126a047c01b011e0c344e4803d138103ae0cd8288805700ac61340e7805609f206ac02b03e103160158ccc818700ac1dd40c18056259205fc02b0fe902d601583b8816300ac0c540038056000a04fc02b0bfd026e01585bc8127209447b4091854e11da043ccb30c022fba033c19909e1018e270801a8083002c5c2401180561c6a005c08701c2006c0058f6b0bca18440ab8d70801b182412185ec8017013c323855101c2060c00584d9181a2f340068e27035e05fc0208f7f1b2a1644287802b003607dc1fe400b809e191c0708489001a389c005803f1a6d002e02785510c8e03842448083185a04747b581930f3a021c00d84f50b320954008806700c61214081800b0c12242c4338133144d0046015808705be17fc008842919d10046043801b08ca00440db408f8822006a027c5e5009d00467b585e501c2021c15c8010810f179407d405780ae006a039c02b1a8d0186188801a808b0c4c2f5834c807715445b08645064600ec1e8404381c22f3460686471b0d00ae33c85fb008619e42df85c5057217042e28263035216fc01540438b7e1714239402b80fa293a00dce17003600ac1bb401b9c2e0004021848f011e006c02287c30931011603481628087385c00084951c2e006c2568d4a805700f4489401b948a03842fe8e1700360aec01587ab007a3ca47b28377020e13540528043111e206443c80730baa2a5c138866d0cde1a04333865109d6082c14d40439c2e03841bb80450bba0294000826f1b720a0475d86570c9e19b436186630086237c0a7882280870ddc26a804303da2a5c2c3854f075e257a021c26f014a385c41e883305ae20246bb804310690116052804504de2b1414085251a56236441c8059814a2b1c32b8669152d011602c88788057172400d80e1005614dc04d402b8b92006c15d80e10bfa0ddc3b2860b0121006e015801b008a264c306897a808b17f470b85250a56024c1bb401b805617f400d87ab0a6e0ddc3b2809f0056006c3d585370c160ddc2ab85fd0eca03843d5888f107a1fc40ca80a505121974309865112ae011441b401b9c2e00ac07085fd007a3ca47b28377020e018400c801b111e257c46f883d0fe204ac4c1401b9c2e17f47b28f2901c2006c2b88ebf01d9006e70b803d06ee021c00d88230fb60a9441b408781c21834005401b9e72174c70b85dd014a03d413682ad0c1a3aec32b89570fd6193c331801b039a0a7a030c0a51c2e231c4418921125609b440489230c1a03e2015c0e11c2e17f443687ab007a3ca47b28377016206a408380610bba2efc015805b05ca0b4c3ec853f0406306a015c5fd1eca00f407081a9000216fc04382eb1d9e0efc169802b1e99021e2fe80be80c3385c000886d0f5617f47b2803d01c206a41bb8107016a1c1c35786ab016216fc0438061017f0b7c3888b7318a20efc62f8b670c0d01861758d6305a63824030408780b60b945518c4305a6072c043876f124d02d60528c4a8163385c01e837701c2223c7a888de813f0064097409b958a0b3a049c7f70f55))) (q (ReplayFast.packedGroup 6 0x2c00b800109263b3c5df800901560d7c018c0a5009900be00584b50be6038c2d4802f02f20ba4177816b0442052a017c00b003e0f94016c0a50046006200ec01d15fe2c5c00d8b0a803b00740b9817d19f50076680817f1a15005e005842d0001005600585db01ea09b4052800108ca302c3178665022a38e414e400d967600da003c0a5001600340708017005a00f45df85f90be6124c2da8007003a084432387ff015e1f5c6d9816509620052016c00b17be002c0068017005a0b740b280231e1100b600580e10062124c006858504e600fc016896905a204a471a402d9eba072200bc03b001a06f400b4007801617cc2da8a030046001a00bc017000900360068245005a06240e4400d801a038200bc017198e06cc0e381cd0302311c6a68cba801b005c017800d198a02a407f8baf02ba011c11780ad01320ba4086802d05ce04c40908adf048e33241f181431c422da45f580b30066047a017cb31001500b6032800a802f002c16a8f3505d20b9c063802f002e002c01684b105aa0ba409f8f17094900b600582d505d2038401680008083022448184bb122d00be00580e100020b54174802f005b20ec016849316122f7c6b7800b014a008a017c4b100160b5417480e10002124c017800b00823cd400684a680830b541748179003a0b9c06380af009201041f58e21028a129a020c00b005a0b5417482e7018e038402082691e5a2f7c0328e25072d010600586a900160b5417382e90522087c0a28d4a805b002c16a82e705d2031c070803d005900ee5df800a80630004005402184de010437c401f881a12b4004813f02f61cd42548017801a2a3a005cbef001618040058647003e005c0048031008601f40d480211c4600ec6bc800d095a10340b680510192013a028c5b50b72000c243404f83c215cc1a881330fb20b2c16f855e807732d403f8347117d00863238017006201f47038021047635c40528e2300762654022c14904de07b432e828100a21b141d78b6c808700c47038163002e00c432381a900fa002c004849b079e316a018c5511062002a00fc06b0062005c5f7801f1c4e00fc72780e8803f00c45f7800b00123d9c00f849b1bfd007e5f7803100163d9c72780090aa201ec1ae811d1e9e04ac0ab80170f8e35c40ca801f169900c60cf801781c2005c0ce806b00160174703800b081a12b471180870012007c04581971b3e10c418583171d0e011408986b6802f002c00480e1010e039404584ad081a00c2006c0a91af5002e0a7800b1ae2014c0068787002e08ec0348e4f1c0d005e00b80528083034474d403b8076037c01ac0590205007e3e38d9f00ea08ea00bc00d001f12dc04f400d81da002e029800f00162754052800b1842125c08b8bb48017191c00b875f003e003432380e1006a1f5c020800a806b25fc070800b160a2d5a005c0c912fe002c002401f819203841488041014e002e091800b01ed00360648647002e038401a8d1708f601b4006875f089204740538417030a29bc09180db019a032c00f82e9021607bc7b78505095614cc749819b0129007e69381e50955003e3c38053001e010c01d812f092e042464480df0c8e0414150841d003e040c3078e22803f007c082819d0a5e3d3c19b8106808700ec32382a101c2388c00b81050206037c03c82d7152e1754138811d0cda19bc33386c5053606cc5618eff1d8a381a007c00f00a501061a98346801f183400780e100de11f415081770c1a01041a98e23068e1074021804f0072381a020c54b01de0102037c06f0c1a003e23e800f0c8e12c420e8449009e388c7038081044501be323811d08fa05dc30680fd083a013c03a813d0c7e1a0434b8ea70846381c185828f17cd01460288148806310c418b8031008901560048d4503ad01360d0804d15c205f4665404d803605cc57140458952376c25240438826035a01cc4d5062602e200bc19d009a002400b8bef04fe1e1c01c8449008900e600b827f009a002402185fd0f0e00e4022ce0700fa06c432e865f0d6a1a6c022823a8073104c00b8bef007209fc0c1806d01ae064c041811d03620b2c32b82d50cc60212021c0090f0e013400b800917de00e413687c71b3e08ec05281951e1e062c092865d0f6204e470386850d7e055402181b9023a048c0b7876f1c45013602a8bee807303dc06f40179ae2043c00480170bc22fbc0708039009a0156257809e809b029470381971b3e1f1c3c382731e9e08ec234807506262dac1478b4a802f2fbc6b8810f0012038401c8e071c46047403787870f8e367c0cb85251d4e1abc35c86ab0caa013404f823b00ea0c4c75a820f0a8e005a026c11d1c0e1f1c75386b70c86367c1398b090f0a046c09b813b095e01d400f403984e601b46a8812d0309005e1ab811d02460c2407b40099d7e005c703800902c63afc5f78ebf001214e475f80170072024400b8ebf0c8e013201cc00901c1008632387c6802f002401080171c9e191c07080f08043005c0108009007210b43bc8e4c80732f9c00b4031819a2d6c23780f2804300e403b832b065e015401882911bea032c2668d9901d2025c0104031801200c202ac07706560cbc70880cb063e00e469b8d990b6a37d4205809702d20154010c0211d8101de0658039081610c426686d70e6900e6004840b0bfa12d4217842b00ee) (q (ReplayFast.packedGroup 6 0x2c0088001000a003479680730012030c00783670542119477a82831d66197c306869b083e168400a80610026008a00ac00b001a3cb453d845a8027002c0078009000a0a8407581630be22842008c00b001a030c0028f2d0012003c039836714f60a844318a171dea006c2f889f6801b002c001800f000211940068013007a191c008809d10ba00740348e5101f217c47a089f280230044009859700160054007800d00d2004c323803d000a0a8400382e50032232c306865700e225344358a370cd2008200ac00b0026191c01e800d003218340018017000a0a8400789e5126e213402289ea8023004c00a858f002100560058007002600f432381a90b32006405b801505d60094128801e804b002c175800507f2191c003803d035206642b981bd003f36141694015800a0b841298db31d91004e006800300120014150800f00261a74330801511de01a46de890d119e007c00c401580261a743308b87001d004e006802500260054005800f004a09b40048eb9024a05642f889fe804b002c004800311de3ae40ac85f111f5004e009801f89621d92009c00b001a000c00480190026007c4258eb902b2008e2f888568027002c004800312663ae40098158803f002c0078f0f0cbe18cc32b86690012007c2f880151d72158a00fc00d0016015c007819500120014150800108ca000c0ac811913d205d4010400d8016000c0048001000a17bc150800f08ca007c4db89a30046107c75c84230962101c4d585f100ae202c76789bd0eca210c4e28019001a24bc06284d103da2b22011c00f0012001452688e4803f002c01e80030012003c00084650c8e050400f801900463944744865f0d363ae44e38025135e17c40474025801e183401a883e8047000c407401f83222382004c003001202ea00bc00f000e000c0334009800e000c07686130c16005c004401d801e240403488e0802f030c007890b137609b409280110ab2286a004c00b0c16184c433800f000211944858f0f04da3d0432f8147002227ec34d8a1b0be205642ab81da800b001c0028008802b000c5ff4005800a00b400540138be224ea002c0a5001617cc2ef800503be000c0028bff001e2fe40078103002a183446940058016000c3d3800b0be217cc2e3800b0c8e2efc01e800f000e02940ee81a9000a02240678093031e312a002c00b000e02945df81dd000a191c01e81a9001e000c009881518961c5447688eb0a0a140c02f4013802a003e003800f1cb2002c00380bd0026007c00e4013800e02f400187af0016001c45684d50026029405e800108ca10241898cb90d261a7c01280170bb6357c2d384b904d609c44448023004e1f92011c00b000e029400184b1024e006409480231cb6269a00bc0071101004e0058007014a02f4001800f002600042328897112200a401e88a7114221ec18988ad002e1f7c25880b51036006408880fb1109005e0bb8038801f005c00380bd001e230a014c0070026034a013c1770c1a03bc440401b800e015c0b18c3503523b3c5514013801617c400380bd002604d40d2800b003a3cb400d800b000e029400080bd000617c42328057004a22743f2806102ee2e6a012c00703b1006e0058007003a00f472a40138016004c000801b0be2015c2848b188027002c000801b089e111400380bd0be2058c0a98013003f00f42304013802622d41a380d68037002c2f8801b00b6005c00380bd0006007401e86471e5a06a419881fb004900760038b768037002c2ef80270be2001c001801b007a004c26c80c11e41006e00585df003a007c4cd85f3000e000405e85f1000608240a8801b088e1da2013c00b0be2015c013805b1631009e00e8522803f001c0018f1a803b002c2f88ece802f001c004401382ce054c45d400780160adc003400981da000e0058001085a002c00084931d9e002c0008493000617bc05280628007000c005842b0001000e00580130002124c0708009004e000c00d8d3b0532075a001c00b003e00042f980270012124c00980e105c20b946a2883b00aa005c37f801d000600a405a859713a20d1c28c85b7017d000e2068002805315ec051804b0082022407a8bd5175607345ce401f80160004009801f1a8a009c2498009003634ec14c401f8016000401380090926038400f86ff1c421cd2013c0091841009662c8a9d02b6314a00fc0e70037005c00d80291a05006e012815b02be2c1a00bc01702e205840c38af6802f00c4580801b1619004e005800109263b3c0048c21002e007c0098545004e00a400d8173161900a6686817f1631009e0058001092600bc2f784b5001234ec06e80e3084e00da009c00b003e0004249802f1d9e17bc0048c21002e0384009802502e2061c57b8a6b005631ac0b38027031a03d404440278016005c0008493001230840178ecf003e004c012817101c217bc368818715ee00ac63580dd01c6109c013802900660d5428a808d0af5009e004802704f2026c1ae40338162266a012cafb178e040460740138016000424984b5005e3b3c00f86d10bde00240ad815f02c22c1c69d8033004a004c20780379af239e4050816c8067002c004849306ba0d643bf80ad01aa109c04d402b801234ec0158dfb1af100c60b9817d19f900be00580170002124c0048bbf005e01cc767803307ca0f3466180308067) (ReplayFast.packedGroup 0 0x1c00180ed0016000c0068f2d17fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22221 : (runProg 6 (evenMask 217) (s22221,get4 s22221 0) p22221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h84 h91 h94 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s22221 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5037 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1076,(R Z5806 u127 127),Z1076,Z1076⟩,⟨Z2053,Z7440,Z2053,Z2053⟩,(R u64 Z3219 64)⟩,⟨⟨Z288,(R (R Z5326 u91 91) u127 127),Z288,Z288⟩,⟨(R (R Z1310 u30 30) u58 58),Z6782,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u12 Z2257 12),Z7596,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3661⟩,⟨⟨(R u12 Z551 12),(R (R Z5488 u91 91) u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1698 65),(R Z6861 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z7809 u104 104),Z2619,Z2619⟩,Z4192⟩,⟨⟨(R u65 Z843 65),(R Z5691 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z7189,Z1833,Z1833⟩,Z2878,(R Z4562 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5207 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R (R Z5846 u112 112) u127 127),Z1118,Z1118⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),Z7494,(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),Z5384,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1394,Z6803,Z1394,Z1394⟩,⟨(R u109 Z2336 109),(R Z7628 u116 116),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3750⟩,⟨⟨Z628,Z5521,Z628,Z628⟩,⟨Z1749,(R Z6883 u116 116),Z1749,Z1749⟩,Z2668,Z4279⟩,⟨⟨Z907,(R Z5710 u112 112),Z907,Z907⟩,⟨(R Z1893 u45 45),Z7224,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u57 Z2945 57),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5262,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1158 71),Z5866,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,Z7518,Z2214,Z2214⟩,Z3455⟩,⟨⟨(R u71 Z363 71),Z5415,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6820,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2426,(R Z7732 u116 116),Z2426,Z2426⟩,Z3801⟩,⟨⟨(R u74 Z683 74),(R Z5567 u112 112),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1787,Z6931,Z1787,Z1787⟩,(R u20 Z2684 20),(R Z4335 u91 91)⟩,⟨⟨(R u20 Z971 20),(R Z5742 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1959,(R Z7263 u116 116),Z1959,Z1959⟩,(R u126 (R u121 Z2996 121) 126),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5294 u112 112) u117 117),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u96 Z1222 96),Z6749,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2240,Z7568,Z2240,Z2240⟩,Z3570⟩,⟨⟨(R u74 Z483 74),(R (R Z5457 u91 91) u112 112),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u96 Z1638 96),Z6840,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2548 121),(R Z7759 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨(R u71 Z733 71),Z5663,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,(R Z6980 u116 116),Z1817,Z1817⟩,Z2826,Z4478⟩,⟨⟨(R u20 Z988 20),(R Z5772 u112 112),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u7 Z1996 7),Z7316,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3058 121),(R Z4945 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5046 u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5811 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2086 57),Z7452,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z296,(R Z5339 u127 127),Z296,Z296⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),Z6789,(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R u12 Z2261 12),Z7605,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3689⟩,⟨⟨(R u12 Z555 12),(R (R Z5492 u91 91) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u65 Z1704 65),Z6865,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z7823 u104 104),Z2634,Z2634⟩,Z4231⟩,⟨⟨(R u65 Z851 65),Z5696,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R Z7200 u116 116),Z1837,Z1837⟩,Z2888,Z4584⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5216 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R Z5850 u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2173,(R Z7499 u116 116),Z2173,Z2173⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R Z5397 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z6807,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7638 u104 104),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3756⟩,⟨⟨(R u109 Z635 109),Z5530,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1754,Z6906,Z1754,Z1754⟩,Z2672,Z4291⟩,⟨⟨(R Z912 u84 84),Z5720,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1924,(R Z7236 u116 116),Z1924,Z1924⟩,(R u121 Z2949 121),(R (R Z4671 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5271,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5871 u117 117) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2221,Z7525,Z2221,Z2221⟩,Z3512⟩,⟨⟨(R u1 Z398 1),(R (R Z5424 u91 91) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1490,(R Z6824 u104 104),Z1490,Z1490⟩,⟨Z2459,Z7740,Z2459,Z2459⟩,Z3809⟩,⟨⟨(R u74 Z696 74),(R (R Z5571 u112 112) u127 127),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1792,Z6947,Z1792,Z1792⟩,(R (R Z2740 u54 54) u61 61),(R Z4350 u91 91)⟩,⟨⟨(R u20 Z975 20),(R Z5751 u127 127),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z1972 u104 104),(R Z7270 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z3019 57),(R (R Z4720 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5301,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1231 u84 84),Z6754,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2244,Z7581,Z2244,Z2244⟩,Z3589⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z5466 u91 91) u112 112),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6845,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7764 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u71 Z742 71),Z5670,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,Z6992,Z1821,Z1821⟩,Z2834,Z4496⟩,⟨⟨(R u20 Z994 20),(R Z5783 u117 117),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u71 Z2019 71),Z7337,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u64 Z3088 64),(R (R Z4965 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5054,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5815 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z7466 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z317 7),Z5364,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1336 u94 94),Z6794,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2276,(R Z7616 u116 116),Z2276,Z2276⟩,Z3696⟩,⟨⟨(R u12 Z565 12),(R (R Z5498 u91 91) u127 127),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1726,(R Z6869 u104 104),Z1726,Z1726⟩,⟨Z2658,(R Z7828 u116 116),Z2658,Z2658⟩,(R Z4252 u127 127)⟩,⟨⟨Z859,Z5700,Z859,Z859⟩,⟨Z1859,Z7211,Z1859,Z1859⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),Z4614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5229,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5855,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2183,Z7506,Z2183,Z2183⟩,Z3434⟩,⟨⟨Z334,(R Z5401 u112 112),Z334,Z334⟩,⟨(R u20 Z1409 20),Z6811,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7647 u104 104),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3776⟩,⟨⟨Z652,(R Z5544 u112 112),Z652,Z652⟩,⟨Z1759,(R Z6912 u104 104),Z1759,Z1759⟩,(R u20 Z2676 20),Z4303⟩,⟨⟨(R Z916 u84 84),(R Z5732 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1937,Z7249,Z1937,Z1937⟩,(R u121 Z2955 121),Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5279,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z6410,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2226,(R Z7537 u116 116),Z2226,Z2226⟩,Z3531⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5429 u91 91),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6829,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u64 Z2474 64),(R Z7746 u116 116),(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3833⟩,⟨⟨(R u7 Z713 7),Z5579,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,Z6955,Z1797,Z1797⟩,(R u126 Z2809 126),(R (R Z4367 u91 91) u127 127)⟩,⟨⟨(R u20 Z979 20),(R Z5757 u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1976 u104 104),(R Z7278 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3029 57),(R Z4727 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5309 u117 117) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z6760,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2249 12),Z7588,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3613⟩,⟨⟨(R u74 Z491 74),(R Z5471 u91 91),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1659,Z6850,Z1659,Z1659⟩,⟨Z2592,(R Z7768 u116 116),Z2592,Z2592⟩,Z4079⟩,⟨⟨(R u71 Z749 71),(R Z5676 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z6999 u116 116),Z1825,Z1825⟩,Z2850,(R Z4510 u127 127)⟩,⟨⟨Z1051,(R Z5788 u127 127),Z1051,Z1051⟩,⟨(R Z2024 u104 104),Z7398,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3118 u116 116) u128 128),(R Z5001 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5196,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,(R Z5841 u112 112),Z1109,Z1109⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7489,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3373⟩,⟨⟨(R u71 Z321 71),(R Z5375 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,Z6799,Z1358,Z1358⟩,⟨(R Z2292 u76 76),(R Z7624 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3712⟩,⟨⟨(R u12 (R Z572 u10 10) 12),(R (R Z5503 u91 91) u117 117),(R u12 (R Z572 u10 10) 12),(R u12 (R Z572 u10 10) 12)⟩,⟨Z1741,(R (R Z6876 u104 104) u116 116),Z1741,Z1741⟩,⟨(R Z2663 u116 116),(R (R Z7848 u104 104) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4271⟩,⟨⟨(R u20 Z879 20),(R (R Z5704 u117 117) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1868 u116 116),Z7217,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5253,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1143 7),Z5860,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z7512,Z2198,Z2198⟩,Z3443⟩,⟨⟨(R u7 Z343 7),(R Z5407 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z6815,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2401,(R Z7676 u116 116),Z2401,Z2401⟩,Z3783⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5552 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,Z6919,Z1763,Z1763⟩,Z2680,(R Z4310 u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5736 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7255 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),Z4698⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5283,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1195 20),Z6720,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2236,(R (R Z7559 u104 104) u116 116),Z2236,Z2236⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R Z5449 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1581 96),Z6835,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2535 121),Z7751,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3858⟩,⟨⟨(R u7 Z720 7),Z5658,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1813,Z6961,Z1813,Z1813⟩,(R u126 Z2816 126),Z4404⟩,⟨⟨(R u20 Z984 20),(R Z5768 u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u7 Z1986 7),(R Z7290 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57),Z4921⟩⟩,⟨⟨⟨Z269,(R Z5315 u91 91),Z269,Z269⟩,⟨(R u121 Z1279 121),Z6768,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z7592 u104 104),Z2253,Z2253⟩,Z3642⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5476 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u65 Z1689 65),Z6857,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u116 116),Z7799,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4104⟩,⟨⟨(R u96 Z787 96),(R Z5687 u112 112),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1829,Z7026,Z1829,Z1829⟩,(R (R Z2873 u117 117) u127 127),Z4542⟩,⟨⟨(R Z1072 u117 117),(R Z5800 u112 112),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2044,(R Z7418 u104 104),Z2044,Z2044⟩,(R (R Z3123 u116 116) u128 128),(R Z5020 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5038 u112 112) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1077,(R Z5807 u117 117),Z1077,Z1077⟩,⟨Z2055,Z7446,Z2055,Z2055⟩,(R u64 Z3220 64)⟩,⟨⟨Z289,Z5328,Z289,Z289⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z6783,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨(R u12 Z2258 12),Z7601,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3663⟩,⟨⟨(R u12 Z552 12),(R (R Z5489 u91 91) u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u65 Z1700 65),Z6862,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,(R (R Z7810 u104 104) u116 116),Z2620,Z2620⟩,Z4211⟩,⟨⟨(R u65 Z845 65),(R (R Z5692 u112 112) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z7192,Z1834,Z1834⟩,Z2884,Z4570⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5210 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z5847 u112 112) u117 117),Z1121,Z1121⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R Z7496 u104 104),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),Z5385,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1396 20),(R Z6804 u116 116),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7630 u116 116),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3752⟩,⟨⟨(R u109 Z629 109),Z5522,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1750,Z6903,Z1750,Z1750⟩,Z2669,Z4280⟩,⟨⟨Z908,Z5714,Z908,Z908⟩,⟨(R u109 Z1899 109),(R Z7225 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u57 Z2946 57),(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5265,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z5868 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2217,(R Z7520 u116 116),Z2217,Z2217⟩,Z3456⟩,⟨⟨(R u71 Z365 71),(R Z5416 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1484,Z6821,Z1484,Z1484⟩,⟨(R u109 Z2438 109),Z7737,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3805⟩,⟨⟨(R u74 Z689 74),(R (R Z5568 u112 112) u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1788,Z6932,Z1788,Z1788⟩,(R u20 Z2685 20),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u20 Z972 20),(R Z5746 u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1968,Z7265,Z1968,Z1968⟩,(R u126 (R u121 Z2997 121) 126),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5295 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1223 96),Z6750,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2241,(R Z7576 u116 116),Z2241,Z2241⟩,Z3572⟩,⟨⟨(R u74 Z484 74),(R (R Z5460 u91 91) u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u96 Z1640 96),Z6841,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2560,(R Z7760 u104 104),Z2560,Z2560⟩,Z3864⟩,⟨⟨(R u71 Z736 71),(R Z5665 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,Z6986,Z1818,Z1818⟩,Z2827,(R Z4486 u112 112)⟩,⟨⟨(R u20 Z989 20),(R (R Z5773 u112 112) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1997 7),Z7322,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3069 u91 91) u127 127),Z4946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5050 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5812 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2112 121),(R Z7459 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨Z297,(R Z5356 u112 112),Z297,Z297⟩,⟨(R u74 Z1317 74),Z6790,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R u12 Z2262 12),Z7608,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3690⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1712,Z6866,Z1712,Z1712⟩,⟨Z2635,(R Z7824 u104 104),Z2635,Z2635⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z5697 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z7202,Z1838,Z1838⟩,Z2897,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5219 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),(R (R Z5851 u112 112) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u74 Z2175 74),Z7500,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R Z5398 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u20 Z1403 20),Z6808,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7639,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3757⟩,⟨⟨(R u109 Z641 109),(R Z5531 u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1755,Z6907,Z1755,Z1755⟩,(R u20 Z2673 20),Z4292⟩,⟨⟨(R Z913 u84 84),Z5722,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,(R Z7243 u104 104),Z1925,Z1925⟩,(R u121 Z2951 121),(R (R Z4672 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5274,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5872 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2222,(R Z7529 u116 116),Z2222,Z2222⟩,Z3524⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5425 u91 91),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6825,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2463,Z7741,Z2463,Z2463⟩,Z3823⟩,⟨⟨(R Z702 u94 94),Z5575,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1793,Z6951,Z1793,Z1793⟩,(R (R Z2741 u54 54) u61 61),(R Z4352 u91 91)⟩,⟨⟨(R u20 Z976 20),(R Z5752 u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1973 u104 104),Z7274,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3020 57),Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5302 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,Z6756,Z1235,Z1235⟩,⟨Z2245,(R Z7583 u104 104),Z2245,Z2245⟩,Z3591⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5467 u91 91),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z6846 u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7765,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u71 Z745 71),(R Z5671 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,Z6993,Z1822,Z1822⟩,Z2836,(R Z4499 u117 117)⟩,⟨⟨Z1023,(R (R Z5785 u117 117) u127 127),Z1023,Z1023⟩,⟨(R u71 Z2021 71),Z7353,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u64 Z3089 64),(R Z4995 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5056 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5816 u127 127),Z1103,Z1103⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7470,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z318 71),(R Z5366 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1346,Z6795,Z1346,Z1346⟩,⟨Z2282,(R Z7621 u116 116),Z2282,Z2282⟩,Z3707⟩,⟨⟨(R u12 Z566 12),(R (R Z5499 u91 91) u117 117),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1729,(R Z6872 u116 116),Z1729,Z1729⟩,⟨(R Z2660 u116 116),(R Z7838 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4260⟩,⟨⟨Z864,(R Z5701 u127 127),Z864,Z864⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7213 u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z2926 u116 116) u128 128),Z4616⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5247,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u7 Z1137 7),(R Z5856 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z7508,Z2189,Z2189⟩,Z3437⟩,⟨⟨(R u7 Z335 7),(R (R Z5402 u112 112) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u12 Z1410 12),Z6812,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u126 Z2391 126),(R Z7650 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3778⟩,⟨⟨Z654,Z5548,Z654,Z654⟩,⟨Z1760,Z6913,Z1760,Z1760⟩,Z2677,Z4304⟩,⟨⟨Z917,(R Z5733 u112 112),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z7250,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2956 121),Z4688⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5280,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z6717,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,(R Z7541 u104 104),Z2228,Z2228⟩,Z3533⟩,⟨⟨(R u65 Z424 65),(R (R Z5430 u91 91) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),Z6832,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2509 57),Z7747,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3837⟩,⟨⟨(R u7 Z714 7),Z5584,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1799,Z6956,Z1799,Z1799⟩,(R u126 Z2812 126),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u20 Z980 20),Z5758,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,(R Z7284 u104 104),Z1977,Z1977⟩,(R u57 Z3030 57),(R Z4730 u127 127)⟩⟩,⟨⟨⟨Z247,Z5310,Z247,Z247⟩,⟨(R u121 Z1268 121),Z6761,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,Z7589,Z2250,Z2250⟩,Z3620⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R (R Z5472 u91 91) u127 127),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u1 Z1663 1),(R Z6854 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,Z7769,Z2605,Z2605⟩,Z4083⟩,⟨⟨(R u71 Z751 71),Z5677,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,Z7003,Z1826,Z1826⟩,Z2857,Z4531⟩,⟨⟨Z1054,(R Z5796 u112 112),Z1054,Z1054⟩,⟨Z2035,Z7407,Z2035,Z2035⟩,(R (R Z3119 u116 116) u128 128),(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R Z5842 u112 112) u127 127),Z1112,Z1112⟩,⟨Z2136,Z7490,Z2136,Z2136⟩,Z3376⟩,⟨⟨(R u71 Z322 71),Z5376,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1363,Z6800,Z1363,Z1363⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7625 u104 104) u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3713⟩,⟨⟨Z599,(R (R (R Z5505 u91 91) u117 117) u127 127),Z599,Z599⟩,⟨Z1743,Z6878,Z1743,Z1743⟩,⟨(R Z2664 u116 116),(R Z7849 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4272⟩,⟨⟨Z882,Z5705,Z882,Z882⟩,⟨(R (R Z1869 u104 104) u116 116),Z7220,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R u57 Z2939 57),(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5256,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),(R Z5861 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z7513,Z2207,Z2207⟩,Z3446⟩,⟨⟨(R u7 Z344 7),Z5409,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1447,(R Z6816 u116 116),Z1447,Z1447⟩,⟨Z2407,Z7688,Z2407,Z2407⟩,Z3784⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z5556,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1764,Z6920,Z1764,Z1764⟩,(R u20 Z2681 20),(R Z4322 u91 91)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5737 u112 112) u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7256,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),Z4704⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5284 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 Z1210 96),Z6723,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,(R Z7562 u116 116),Z2237,Z2237⟩,Z3566⟩,⟨⟨(R u74 Z472 74),(R Z5451 u91 91),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u96 Z1582 96),(R Z6837 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2541 121),(R Z7752 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨(R u7 Z722 7),(R Z5659 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,Z6965,Z1814,Z1814⟩,(R u126 Z2818 126),(R Z4408 u117 117)⟩,⟨⟨(R u20 Z985 20),(R Z5769 u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u7 Z1987 7),(R Z7292 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57),Z4925⟩⟩,⟨⟨⟨Z270,(R Z5318 u91 91),Z270,Z270⟩,⟨(R u121 Z1280 121),Z6772,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z7593,Z2254,Z2254⟩,Z3644⟩,⟨⟨(R Z541 u76 76),(R Z5478 u91 91),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1692 65),(R Z6858 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2611,Z7800,Z2611,Z2611⟩,Z4111⟩,⟨⟨(R u96 Z798 96),(R Z5688 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1830,(R Z7028 u104 104),Z1830,Z1830⟩,(R (R Z2875 u117 117) u127 127),Z4543⟩,⟨⟨(R Z1073 u117 117),(R (R Z5801 u112 112) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2047,Z7419,Z2047,Z2047⟩,(R u126 Z3204 126),(R Z5022 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5040 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1079,Z5808,Z1079,Z1079⟩,⟨Z2056,Z7449,Z2056,Z2056⟩,(R u64 Z3221 64)⟩,⟨⟨Z294,Z5331,Z294,Z294⟩,⟨(R (R Z1312 u10 10) u58 58),Z6786,(R (R Z1312 u10 10) u58 58),(R (R Z1312 u10 10) u58 58)⟩,⟨Z2259,Z7602,Z2259,Z2259⟩,Z3675⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5490 u91 91) u112 112) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1701 65),Z6863,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,(R Z7813 u116 116),Z2623,Z2623⟩,(R Z4227 u112 112)⟩,⟨⟨(R u65 Z847 65),Z5693,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1835,Z7198,Z1835,Z1835⟩,(R u64 Z2886 64),(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5213 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R (R Z5848 u112 112) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z7497,Z2164,Z2164⟩,Z3385⟩,⟨⟨(R u71 Z328 71),Z5387,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u12 Z1397 12),Z6805,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7632 u116 116),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3753⟩,⟨⟨Z631,(R Z5525 u112 112),Z631,Z631⟩,⟨Z1752,Z6904,Z1752,Z1752⟩,(R u20 Z2670 20),(R Z4287 u112 112)⟩,⟨⟨Z910,(R Z5716 u127 127),Z910,Z910⟩,⟨(R u109 Z1902 109),Z7227,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u57 Z2947 57),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5267 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5869 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2219,Z7521,Z2219,Z2219⟩,Z3458⟩,⟨⟨(R u71 Z366 71),(R Z5417 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1485,Z6822,Z1485,Z1485⟩,⟨(R u109 Z2440 109),Z7738,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3806⟩,⟨⟨(R u74 Z691 74),(R Z5569 u112 112),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1790,Z6942,Z1790,Z1790⟩,(R u20 Z2686 20),(R (R Z4343 u91 91) u112 112)⟩,⟨⟨(R u20 Z973 20),(R Z5747 u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1969,Z7266,Z1969,Z1969⟩,(R u126 (R u121 Z2998 121) 126),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5296 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1224,Z6751,Z1224,Z1224⟩,⟨Z2242,Z7577,Z2242,Z2242⟩,Z3574⟩,⟨⟨(R u74 Z485 74),(R Z5461 u91 91),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u96 Z1649 96),(R Z6843 u104 104),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2563,(R (R Z7761 u104 104) u116 116),Z2563,Z2563⟩,Z3866⟩,⟨⟨(R u71 Z739 71),(R Z5668 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,Z6988,Z1819,Z1819⟩,Z2830,Z4490⟩,⟨⟨(R u20 Z990 20),(R Z5778 u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u71 Z2016 71),Z7326,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071,(R Z4951 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5051 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5813 u117 117) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7461,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z298,Z5358,Z298,Z298⟩,⟨(R u74 Z1322 74),(R Z6791 u116 116),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2270,Z7612,Z2270,Z2270⟩,Z3691⟩,⟨⟨(R u12 Z563 12),(R Z5496 u91 91),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1723,(R Z6867 u116 116),Z1723,Z1723⟩,⟨Z2651,(R (R Z7825 u104 104) u116 116),Z2651,Z2651⟩,Z4243⟩,⟨⟨(R u65 Z854 65),(R Z5698 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z7203,Z1846,Z1846⟩,(R u64 Z2898 64),Z4602⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5221 u91 91) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),(R (R Z5852 u112 112) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u74 Z2177 74),Z7502,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3425⟩,⟨⟨(R u71 Z332 71),(R (R Z5399 u112 112) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u12 Z1404 12),Z6809,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7641 u116 116),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3763⟩,⟨⟨(R u109 Z644 109),(R Z5535 u112 112),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1757,Z6909,Z1757,Z1757⟩,Z2674,(R Z4299 u117 117)⟩,⟨⟨(R Z914 u84 84),Z5723,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1928,Z7244,Z1928,Z1928⟩,(R u121 Z2952 121),Z4676⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5276 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R Z6022 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2223,Z7530,Z2223,Z2223⟩,Z3527⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5426 u91 91),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6827 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u64 Z2464 64),Z7742,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3824⟩,⟨⟨Z705,(R Z5576 u127 127),Z705,Z705⟩,⟨Z1794,Z6952,Z1794,Z1794⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u20 Z977 20),(R Z5754 u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1974 u104 104),Z7275,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3021 57),Z4723⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5304,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z6757,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2246 12),Z7584,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3593⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R Z5468 u91 91),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6847,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7766 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4063 u91 91)⟩,⟨⟨(R u71 Z746 71),(R Z5673 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z6995,Z1823,Z1823⟩,Z2843,Z4502⟩,⟨⟨Z1032,Z5786,Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z7360 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3095 u58 58),Z4999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5193 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R Z5838 u112 112),Z1106,Z1106⟩,⟨(R u121 Z2123 121),(R (R Z7481 u104 104) u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3337⟩,⟨⟨(R u71 Z319 71),(R Z5372 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1347,Z6796,Z1347,Z1347⟩,⟨(R (R Z2290 u76 76) u112 112),Z7622,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3708⟩,⟨⟨(R u12 (R Z569 u10 10) 12),(R Z5500 u91 91),(R u12 (R Z569 u10 10) 12),(R u12 (R Z569 u10 10) 12)⟩,⟨Z1734,(R Z6874 u104 104),Z1734,Z1734⟩,⟨(R Z2661 u116 116),(R (R Z7844 u104 104) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4266⟩,⟨⟨(R u20 Z875 20),(R Z5702 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1866 u104 104),Z7215,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R Z2928 u104 104) u128 128),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5248,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z5858 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,(R Z7510 u116 116),Z2194,Z2194⟩,Z3439⟩,⟨⟨(R u7 Z337 7),Z5405,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z6813 u104 104),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 Z2393 126),(R Z7673 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3780⟩,⟨⟨(R (R Z674 u10 10) u46 46),Z5549,(R (R Z674 u10 10) u46 46),(R (R Z674 u10 10) u46 46)⟩,⟨Z1761,(R Z6915 u116 116),Z1761,Z1761⟩,Z2678,Z4306⟩,⟨⟨(R u20 Z926 20),(R (R Z5734 u112 112) u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1946 u46 46),Z7253,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u121 Z2957 121),(R Z4691 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5281 u117 117),Z141,Z141⟩,⟨Z1182,Z6718,Z1182,Z1182⟩,⟨Z2233,Z7542,Z2233,Z2233⟩,Z3534⟩,⟨⟨(R u65 Z427 65),(R Z5444 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z6833,Z1553,Z1553⟩,⟨(R u57 Z2512 57),(R Z7749 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3840⟩,⟨⟨(R u7 Z716 7),(R Z5586 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1803,(R Z6957 u116 116),Z1803,Z1803⟩,(R u126 Z2813 126),Z4380⟩,⟨⟨(R u20 Z982 20),Z5759,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),(R (R Z7285 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3031 57),(R Z4731 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5311 u127 127),Z267,Z267⟩,⟨(R u121 Z1270 121),(R Z6762 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2251 12),Z7590,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3633⟩,⟨⟨(R u12 Z503 12),(R (R Z5474 u91 91) u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u1 Z1666 1),Z6855,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),(R Z7792 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4087⟩,⟨⟨Z758,Z5678,Z758,Z758⟩,⟨Z1827,Z7024,Z1827,Z1827⟩,Z2858,Z4534⟩,⟨⟨Z1060,(R Z5797 u112 112),Z1060,Z1060⟩,⟨Z2041,(R Z7409 u116 116),Z2041,Z2041⟩,(R Z3120 u128 128),(R Z5011 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5201 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R Z5844 u112 112),Z1114,Z1114⟩,⟨(R (R Z2157 u46 46) u58 58),Z7491,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R Z5381 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1364,(R Z6801 u104 104),Z1364,Z1364⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7626 u104 104),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3715⟩,⟨⟨Z620,(R (R Z5507 u91 91) u127 127),Z620,Z620⟩,⟨Z1744,(R Z6879 u116 116),Z1744,Z1744⟩,⟨Z2665,(R Z7851 u116 116),Z2665,Z2665⟩,Z4275⟩,⟨⟨Z895,(R Z5706 u127 127),Z895,Z895⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7222 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R u57 Z2940 57),(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5257 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5862 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z7515,Z2212,Z2212⟩,Z3447⟩,⟨⟨(R u71 Z361 71),(R Z5411 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,Z6817,Z1461,Z1461⟩,⟨(R Z2423 u45 45),(R Z7695 u116 116),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3787⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z5557,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1765,Z6925,Z1765,Z1765⟩,(R u20 Z2682 20),(R Z4331 u91 91)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z5740,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1955,Z7261,Z1955,Z1955⟩,(R (R u121 Z2964 121) u125 125),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5292 u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1212,Z6725,Z1212,Z1212⟩,⟨Z2238,(R Z7564 u116 116),Z2238,Z2238⟩,Z3568⟩,⟨⟨(R u74 Z473 74),(R Z5452 u91 91),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6838,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z7753,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨(R u7 Z723 7),Z5660,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1815,Z6976,Z1815,Z1815⟩,(R Z2821 u117 117),Z4411⟩,⟨⟨(R u20 Z986 20),(R (R Z5770 u112 112) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1990 7),Z7308,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121),Z4931⟩⟩,⟨⟨⟨Z271,(R (R Z5320 u91 91) u112 112),Z271,Z271⟩,⟨(R Z1282 u91 91),Z6779,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u12 Z2255 12),Z7594,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3645⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5479 u91 91),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u65 Z1694 65),Z6859,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u116 116),(R Z7801 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R Z4119 u127 127)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5689 u112 112) u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1831,(R Z7032 u116 116),Z1831,Z1831⟩,(R Z2876 u127 127),Z4548⟩,⟨⟨(R Z1074 u117 117),Z5802,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2048,(R Z7421 u116 116),Z2048,Z2048⟩,(R u126 Z3207 126),Z5024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5041 u112 112) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1082,(R Z5810 u127 127),Z1082,Z1082⟩,⟨Z2083,(R Z7451 u116 116),Z2083,Z2083⟩,Z3231⟩,⟨⟨Z295,(R Z5333 u112 112),Z295,Z295⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z6788 u104 104),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),(R Z7603 u116 116),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3677⟩,⟨⟨(R u12 Z554 12),(R (R Z5491 u91 91) u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u65 Z1703 65),(R Z6864 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z7822,Z2632,Z2632⟩,(R Z4228 u112 112)⟩,⟨⟨(R u65 Z849 65),Z5695,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,Z7199,Z1836,Z1836⟩,(R u64 Z2887 64),Z4579⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5215 u91 91) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z5849 u112 112) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u74 Z2166 74),Z7498,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R Z5389 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1398,Z6806,Z1398,Z1398⟩,⟨(R (R u109 Z2345 109) u125 125),Z7637,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3754⟩,⟨⟨(R u109 Z632 109),Z5527,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1753,Z6905,Z1753,Z1753⟩,Z2671,(R Z4288 u112 112)⟩,⟨⟨(R Z911 u84 84),(R Z5718 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1920 u117 117),Z7228,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4670 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5270 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5870 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2220,Z7522,Z2220,Z2220⟩,Z3509⟩,⟨⟨(R u71 Z368 71),(R Z5419 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1487,Z6823,Z1487,Z1487⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7739 u116 116),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3808⟩,⟨⟨Z693,(R Z5570 u112 112),Z693,Z693⟩,⟨Z1791,Z6946,Z1791,Z1791⟩,Z2735,(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u20 Z974 20),(R (R Z5749 u117 117) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1971 u104 104),(R Z7267 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3018,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5297 u112 112) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1228 96),Z6753,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2243,Z7578,Z2243,Z2243⟩,Z3575⟩,⟨⟨(R u74 Z486 74),(R (R Z5463 u91 91) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6844,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2576,(R Z7762 u104 104),Z2576,Z2576⟩,Z3868⟩,⟨⟨(R u71 Z740 71),Z5669,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1820,(R Z6990 u116 116),Z1820,Z1820⟩,Z2832,Z4494⟩,⟨⟨(R u20 Z992 20),(R Z5782 u127 127),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u71 Z2018 71),Z7332,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u64 Z3077 64),(R (R Z4959 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5053 u117 117) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5814,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z7463 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z314 7),(R Z5362 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u74 Z1328 74),Z6793,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2271,(R Z7613 u104 104),Z2271,Z2271⟩,Z3692⟩,⟨⟨(R u12 Z564 12),(R Z5497 u91 91),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1724,Z6868,Z1724,Z1724⟩,⟨Z2656,(R Z7826 u104 104),Z2656,Z2656⟩,(R Z4251 u127 127)⟩,⟨⟨(R u65 Z856 65),Z5699,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z7204,Z1848,Z1848⟩,Z2908,Z4604⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5228 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,Z5854,Z1129,Z1129⟩,⟨(R u74 Z2180 74),Z7503,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3433⟩,⟨⟨(R u71 Z333 71),(R Z5400 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z6810,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7645,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3775⟩,⟨⟨Z646,Z5539,Z646,Z646⟩,⟨Z1758,Z6911,Z1758,Z1758⟩,(R u20 Z2675 20),(R Z4300 u117 117)⟩,⟨⟨Z915,(R Z5724 u127 127),Z915,Z915⟩,⟨Z1931,Z7248,Z1931,Z1931⟩,(R u121 Z2953 121),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5278 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z6362,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2224,Z7535,Z2224,Z2224⟩,Z3530⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5428 u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6828,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2472,(R Z7743 u104 104),Z2472,Z2472⟩,Z3830⟩,⟨⟨(R u7 Z710 7),Z5578,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1796,Z6953,Z1796,Z1796⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4366 u91 91) u127 127)⟩,⟨⟨(R u20 Z978 20),Z5755,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1975,(R Z7276 u116 116),Z1975,Z1975⟩,(R u57 Z3022 57),(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5306 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),Z6758,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z7586 u116 116),Z2248,Z2248⟩,Z3594⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5470 u91 91),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z6849,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7767,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z4075⟩,⟨⟨(R u71 Z748 71),Z5675,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,(R Z6996 u104 104),Z1824,Z1824⟩,Z2848,Z4503⟩,⟨⟨Z1044,(R Z5787 u127 127),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z7370,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3107,Z5000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5194,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5840 u112 112),Z1108,Z1108⟩,⟨(R u121 Z2125 121),(R Z7484 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3372⟩,⟨⟨(R u71 Z320 71),Z5373,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1349,Z6797,Z1349,Z1349⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7623 u104 104),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3710⟩,⟨⟨(R u12 (R Z570 u10 10) 12),(R (R Z5502 u91 91) u127 127),(R u12 (R Z570 u10 10) 12),(R u12 (R Z570 u10 10) 12)⟩,⟨Z1740,(R Z6875 u104 104),Z1740,Z1740⟩,⟨(R Z2662 u116 116),(R (R Z7846 u104 104) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4267⟩,⟨⟨(R u20 Z877 20),(R Z5703 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7216,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5251 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z7511,Z2196,Z2196⟩,Z3441⟩,⟨⟨(R u7 Z338 7),Z5406,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1433 96),Z6814,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2394 126),Z7675,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3782⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R Z5550 u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1762,Z6918,Z1762,Z1762⟩,(R u20 Z2679 20),Z4308⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5735 u112 112),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7254,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z5282,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u20 Z1183 20),Z6719,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2234,(R Z7544 u116 116),Z2234,Z2234⟩,Z3563⟩,⟨⟨(R u65 Z428 65),(R (R Z5447 u91 91) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R Z6834 u104 104),Z1566,Z1566⟩,⟨(R u57 Z2518 57),Z7750,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5656 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1805,Z6958,Z1805,Z1805⟩,(R u126 Z2815 126),(R Z4396 u112 112)⟩,⟨⟨(R u20 Z983 20),(R Z5760 u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1984 7),(R Z7288 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57),(R Z4732 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5312 u127 127),Z268,Z268⟩,⟨(R u121 Z1271 121),Z6767,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2252 12),Z7591,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3635⟩,⟨⟨Z519,(R Z5475 u91 91),Z519,Z519⟩,⟨(R u1 Z1672 1),Z6856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R Z7798 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4095 u112 112)⟩,⟨⟨(R u12 Z771 12),(R Z5679 u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1828,(R Z7025 u116 116),Z1828,Z1828⟩,(R (R Z2872 u117 117) u127 127),(R Z4539 u117 117)⟩,⟨⟨Z1070,(R Z5799 u112 112),Z1070,Z1070⟩,⟨Z2042,Z7413,Z2042,Z2042⟩,(R Z3121 u116 116),(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,(R Z5845 u112 112),Z1115,Z1115⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),Z7492,(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R Z5383 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1365,Z6802,Z1365,Z1365⟩,⟨(R u109 Z2334 109),Z7627,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3716⟩,⟨⟨(R Z621 u45 45),(R (R Z5508 u91 91) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1746,(R Z6881 u116 116),Z1746,Z1746⟩,Z2667,Z4278⟩,⟨⟨Z899,(R Z5707 u127 127),Z899,Z899⟩,⟨Z1871,Z7223,Z1871,Z1871⟩,(R u57 Z2941 57),(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z5261 u112 112),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1149 7),(R Z5864 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z7516,Z2213,Z2213⟩,Z3454⟩,⟨⟨(R u71 Z362 71),(R (R Z5414 u117 117) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6818,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2425 u45 45),(R Z7728 u116 116),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3789⟩,⟨⟨(R u74 Z679 74),(R Z5566 u112 112),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1773,Z6926,Z1773,Z1773⟩,Z2683,(R Z4334 u91 91)⟩,⟨⟨(R Z969 u91 91),Z5741,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1956,Z7262,Z1956,Z1956⟩,(R u126 (R u121 Z2992 121) 126),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5293 u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u96 Z1217 96),(R Z6726 u104 104),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2239,(R Z7566 u116 116),Z2239,Z2239⟩,Z3569⟩,⟨⟨(R u74 Z476 74),(R (R Z5453 u91 91) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u96 Z1637 96),Z6839,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2547 121),(R Z7754 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨(R u7 Z725 7),(R Z5662 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1816,Z6978,Z1816,Z1816⟩,Z2825,(R Z4420 u127 127)⟩,⟨⟨(R u20 Z987 20),(R Z5771 u112 112),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u7 Z1995 7),Z7309,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3047 121),Z4943⟩⟩,⟨⟨⟨Z284,(R Z5321 u91 91),Z284,Z284⟩,⟨Z1288,Z6780,Z1288,Z1288⟩,⟨Z2256,(R Z7595 u116 116),Z2256,Z2256⟩,Z3649⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z5480 u91 91) u127 127),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u65 Z1695 65),Z6860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R Z7808 u104 104),Z2613,Z2613⟩,Z4191⟩,⟨⟨(R u65 Z840 65),(R Z5690 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1832,Z7188,Z1832,Z1832⟩,(R (R Z2877 u117 117) u127 127),(R Z4551 u127 127)⟩,⟨⟨(R Z1075 u117 117),Z5804,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2052,Z7428,Z2052,Z2052⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5036 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22221 ok22221)
