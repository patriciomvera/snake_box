import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522881) (lf 882793498230161434) (lf 90117)) (node (lf 8486322024707295297670) (lf 139646432772120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1116987273641361452) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608643271) (lf 9372062994310682837068) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1400971) (lf 3424633) (lf 7453250307880231714852) (lf 1400971)) (node (lf 12819226795) (lf 1035947767908483096) (lf 12819226795) (lf 12819226795)) (node (lf 14966989007) (lf 1008911876090232884) (lf 14966989007) (lf 14966989007)) (node (lf 16040911055) (lf 909820591472197674) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 116553869918219) (lf 7674737344151785357360) (lf 14161207443)) (node (lf 136352328261814) (lf 1144014369366392860) (lf 136352328261814) (lf 136352328261814)) (node (lf 14161600663) (lf 112162400469046) (lf 14161600663) (lf 14161600663)) (node (lf 1007725) (lf 828755799320117260) (lf 1007725) (lf 1007725))) (node (node (lf 12819112095) (lf 981890277923356683) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 954857684640038952) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17114587295) (lf 1008911876090298432) (lf 17114587295) (lf 17114587295)) (node (lf 3227925) (lf 1071957876316946452) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138823) (lf 3342667) (lf 7453340374375221149722) (lf 1138823)) (node (lf 11611234467) (lf 426008) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 7527136367765052981292) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 8486511200076538052698) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 253969) (lf 3408255) (lf 7453376408669798318116) (lf 253969)) (node (lf 105564995961004) (lf 94560953106460) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502292496) (lf 1117004865827602484) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 811059) (lf 1103492972131467326) (lf 811059) (lf 811059))) (node (node (lf 83418980840616371454885892) (lf 9328607272) (lf 999907981276201030) (lf 83418980840616371454885892)) (node (lf 35738356244511) (lf 1026926274868150300) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608357357895706) (lf 126456051843126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529118) (lf 5682272796012252938260) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123158188531856) (lf 13691347020) (lf 123158188531856) (lf 123158188531856)) (node (lf 15235342531) (lf 139646432870440) (lf 15235342531) (lf 15235342531)) (node (lf 17248821457) (lf 9371927879724791709760) (lf 17248821457) (lf 17248821457)) (node (lf 3375389) (lf 720660612841160726) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 101166882226224) (lf 1409392645)) (node (lf 95119232770189) (lf 119852807700504) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 9371954890327439704108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835916005) (lf 139653278580836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 9328558104) (lf 1044936279760633894) (lf 1433735)) (node (lf 1387172460461588500) (lf 94561892663324) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916739) (lf 15033172020) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 7010429357724455305228) (lf 958517) (lf 958517))) (node (node (lf 819742003734659206) (lf 11543863340) (lf 8560226106682844512324) (lf 819742003734659206)) (node (lf 140200686117039) (lf 13690830876) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 136347495497786) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 882793497827508244) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 1026943869671735392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 112155286896680) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859779) (lf 14227767368) (lf 1859779) (lf 1859779)) (node (lf 3244331) (lf 7674584207470803320854) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751668241) (lf 3506533) (lf 1044942876427747396) (lf 2751668241)) (node (lf 1433647) (lf 125351037042712) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 12214255668) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 1103492969715548186) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 126453166161944) (lf 909828291207708714) (lf 11879587985)) (node (lf 135802102669479) (lf 123151745187868) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916693) (lf 12214288438) (lf 14295916693) (lf 14295916693)) (node (lf 17114783927) (lf 747685508469276684) (lf 17114783927) (lf 17114783927))) (node (node (lf 981871590588432522) (lf 954863185889493046) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691421857) (lf 15033171996) (lf 106115691421857) (lf 106115691421857)) (node (lf 69825498701855) (lf 1026940568519524410) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 7305658332095684329492) (lf 3260681) (lf 3260681))) (node (node (lf 125355869642884) (lf 4832067608) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630151012419) (lf 1144034160575987752) (lf 56630151012419) (lf 56630151012419)) (node (lf 9003074085041039229124) (lf 116561923440716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408183) (lf 7453340372176197894166) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1044923084815794202) (lf 155659)) (node (lf 7046766631) (lf 1008900880973791256) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077023300) (lf 7527091331768779194412) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 131407277777063) (lf 9150566961834990714964) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 16040583343) (lf 1026943867054456856) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 1116998268757737524) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 909823889604427824) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220629) (lf 123151744991243) (lf 8191264192615101841456) (lf 1220629)) (node (lf 16644571321) (lf 116553870163996) (lf 16644571321) (lf 16644571321)) (node (lf 16577519767) (lf 116560447045686) (lf 16577519767) (lf 16577519767)) (node (lf 2105581) (lf 7453277316283856453644) (lf 2105581) (lf 2105581))) (node (node (lf 14966579355) (lf 112159514787912) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1035922479140667432) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818524) (lf 7822338327135587500096) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227927) (lf 7305793440084505690132) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3211601) (lf 8191264180520473935898) (lf 1204363)) (node (lf 26941055131661) (lf 864791188308672536) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162635) (lf 7822338316140471222316) (lf 59928820162635) (lf 59928820162635)) (node (lf 9076870067985174806694) (lf 126458467762266) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 9059893259) (lf 828755801064947750) (lf 647199)) (node (lf 1466419) (lf 105557411561500) (lf 1466419) (lf 1466419)) (node (lf 123159329751244) (lf 1026937269984591924) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007267) (lf 1103509465343000646) (lf 2007267) (lf 2007267))) (node (node (lf 116558232961156) (lf 112159514787880) (lf 1044946176573243466) (lf 116558232961156)) (node (lf 69823350956079) (lf 1144019866924613660) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245001371) (lf 105557948629050) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388927) (lf 7453160227091591118868) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2886000675) (lf 981901276328181844) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 12214255656) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 9371954901322555981888) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522845) (lf 747685509140365334) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 107764488863812) (lf 10000375941)) (node (lf 97318390243469) (lf 475160) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 126455380754476) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355080093924) (lf 134705744666728) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695919) (lf 105557411430411) (lf 7453376409769309945894) (lf 1695919)) (node (lf 65425170161703) (lf 1008900880973791260) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728659) (lf 1117018059967332404) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 9060286516) (lf 8560289158177139441734) (lf 32437673631771)) (node (lf 864796144030826654) (lf 1008922871206674460) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6241755165) (lf 1008918473160097850) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 999887088139354132) (lf 3227907) (lf 3227907))) (node (node (lf 55528357437477) (lf 15301959780) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311429) (lf 954875276826345512) (lf 125907840311429) (lf 125907840311429)) (node (lf 59930430971941) (lf 1026943867054456904) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440941) (lf 7674593214670058078230) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1188972293469110276) (lf 3285391) (lf 936859783905542218) (lf 1188972293469110276)) (node (lf 7449485359) (lf 1026932871938015256) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 112155286782004) (lf 5436465227) (lf 5436465227)) (node (lf 1941733) (lf 111061412831306) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 2684583947) (lf 7453376411968333201450) (lf 1204243)) (node (lf 100617327796375) (lf 136347495333916) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 7822284278442500816950) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2039929) (lf 882793497290637324) (lf 2039929) (lf 2039929))) (node (node (lf 1279072873654468620) (lf 105557411708939) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115691323553) (lf 15301640220) (lf 106115691323553) (lf 106115691323553)) (node (lf 12913288357382577569822) (lf 1026943867054456890) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195149) (lf 7453250299084138692628) (lf 3195149) (lf 3195149))) (node (node (lf 56628540137507) (lf 126450682527768) (lf 56628540137507) (lf 56628540137507)) (node (lf 1468229558850879559) (lf 15301640232) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 9003074085041038983332) (lf 119860458373196) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 7674737329858134196246) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7453232287984164061210) (lf 548883)) (node (lf 7046832169) (lf 3892740120) (lf 7046832169) (lf 7046832169)) (node (lf 12175256455500821782538) (lf 8486322023603420708908) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 131407143526599) (lf 9150593983432754987092) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552868493) (lf 3391869) (lf 855785095276511268) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 15301640216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8781650092566125297862) (lf 589876) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007735) (lf 1103509463866605616) (lf 1007735) (lf 1007735))) (node (node (lf 15944596496389) (lf 126453166161948) (lf 909831590682116158) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 126450682773532) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2040033) (lf 8412724203990356328502) (lf 2040033) (lf 2040033)) (node (lf 2007261) (lf 936849886958714892) (lf 2007261) (lf 2007261))) (node (node (lf 8191210140627843104918) (lf 126452897726536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644359235) (lf 100059182432296) (lf 6644359235) (lf 6644359235)) (node (lf 123710025212065) (lf 8043735284817523802176) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408153) (lf 8191246162823429537812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1044925284241702948) (lf 1597587)) (node (lf 26941055082509) (lf 981884780365135896) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551710733) (lf 112161729380396) (lf 59928551710733) (lf 59928551710733)) (node (lf 57731273498665) (lf 125359358771296) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1187975) (lf 112159246352395) (lf 7453277330577507614758) (lf 1187975)) (node (lf 3557187603) (lf 119852807553052) (lf 3557187603) (lf 3557187603)) (node (lf 123159329751184) (lf 1144030862041055284) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 123154362794024) (lf 7674737351848366751806) (lf 30238247673875)) (node (lf 69823216705591) (lf 123151745351708) (lf 69823216705591) (lf 69823216705591)) (node (lf 990912328639266970) (lf 1008911876090232890) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1153061708849987774) (lf 828747003763834900) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 11476967587) (lf 14228217940) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 112155286781992) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913024035) (lf 136352327729216) (lf 6913024035) (lf 6913024035)) (node (lf 3211559) (lf 891800697216483350) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 122058140024926) (lf 13221666949)) (node (lf 103915460010125) (lf 954868679756480536) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 864791188308672564) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040878251) (lf 1103478675124649996) (lf 16040878251) (lf 16040878251))) (node (node (lf 3288473613) (lf 116557292929048) (lf 7674755353052736733222) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1144008871808172060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51132995624981) (lf 17046683700) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800631) (lf 720658413146783756) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 119852807651339) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9371810785588483047582) (lf 1117009263874179100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101305045) (lf 1144026463994478650) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 828752501322055700) (lf 3350935) (lf 3350935))) (node (node (lf 88255274378863047984037892) (lf 16644137080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 1117004865827602472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678058756990325784612) (lf 1144039658134208584) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309873) (lf 7453277321781414592534) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188989886728962064) (lf 3359091) (lf 1044949473497514064) (lf 1188989886728962064)) (node (lf 4228243495) (lf 981901273039798296) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 125351036928052) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 1103509463061299236) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422740499) (lf 9328558108) (lf 8781559999676346351658) (lf 3422740499)) (node (lf 7010591510958326464662) (lf 100060390408220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827015) (lf 9150449851752004452406) (lf 1827015) (lf 1827015)) (node (lf 206716307144808) (lf 1044923083876270092) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 2080595991) (lf 112159514787898) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171361) (lf 1144040757645852700) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202833862863) (lf 1144037459110920250) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326221) (lf 7674638249566820237332) (lf 3326221) (lf 3326221))) (node (node (lf 10847144912193109426215) (lf 94560953106456) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15503843527) (lf 16643981352) (lf 15503843527) (lf 15503843527)) (node (lf 57731273252903) (lf 123158993305676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 8191264178321450680342) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 882806692369694746) (lf 1138821)) (node (lf 10994466657705893576714) (lf 116553870114840) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 918828887084318764) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 126458065109076) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 936849888569327652) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 1117019159478976536) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750395977) (lf 1008918473160097844) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007715) (lf 134703731900490) (lf 1007715) (lf 1007715))) (node (node (lf 46732801187861) (lf 94567328481320) (lf 999906881764573252) (lf 46732801187861)) (node (lf 12886450348) (lf 918839882200645660) (lf 12886450348) (lf 12886450348)) (node (lf 52232909840411) (lf 8486529194683838267446) (lf 52232909840411) (lf 52232909840411)) (node (lf 1810621) (lf 7674755338759085572108) (lf 1810621) (lf 1810621))) (node (node (lf 123156108132496) (lf 954875280517398604) (lf 123156108132496) (lf 123156108132496)) (node (lf 14161584323) (lf 119852807651368) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 9371900858127027437632) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 8781559987581718446100) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3473749) (lf 936839992696242214) (lf 106501)) (node (lf 97318390292645) (lf 105557411708952) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 116559775957036) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500738633) (lf 139653010145376) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 9060024344) (lf 891813892429758502) (lf 1302667)) (node (lf 100067571941522) (lf 136347495235612) (lf 100067571941522) (lf 100067571941522)) (node (lf 5704933443) (lf 1117012562409111604) (lf 5704933443) (lf 5704933443)) (node (lf 1108019663920054450) (lf 6124985642184786214924) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1252030385236410391) (lf 1138728) (lf 8560199081786545356862) (lf 1252030385236410391)) (node (lf 96114251527134608588390430) (lf 981896874993221660) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6241869909) (lf 112155286896698) (lf 6241869909) (lf 6241869909)) (node (lf 17249067201) (lf 765699907515662356) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013854883) (lf 1008926172627337306) (lf 12013854883) (lf 12013854883)) (node (lf 97926090784102505085681668) (lf 475176) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 1008918473160097864) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 1044923084547358742) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3539297) (lf 909831589071503422) (lf 1368199)) (node (lf 8707655931444491223180) (lf 1116998268757737496) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 981884780365135924) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723248810) (lf 101165002874900) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5436219409) (lf 119852807421963) (lf 8781587019075087368230) (lf 5436219409)) (node (lf 105015777091751) (lf 4832264220) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308434414017740820) (lf 954863182198292534) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2040055) (lf 720660612170072076) (lf 2040055) (lf 2040055))) (node (node (lf 120407194820755) (lf 1138740) (lf 120407194820755) (lf 120407194820755)) (node (lf 21475369022) (lf 14630469660) (lf 21475369022) (lf 21475369022)) (node (lf 1826911) (lf 14227767354) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 7674584206371291693076) (lf 3383707) (lf 3383707))) (node (node (lf 125355869642914) (lf 3489890328) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1144030862041055272) (lf 1630279) (lf 1630279)) (node (lf 128108474425509) (lf 8043735291414593568844) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717)))) (node (node (node (lf 352267) (lf 3539315) (lf 7453232293481722200100) (lf 352267)) (node (lf 11879702695) (lf 14227767320) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 105557948629044) (lf 7449731143) (lf 7449731143)) (node (lf 1648386740299874350) (lf 1103492970520854566) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12013707411) (lf 9060286492) (lf 1044936280431722544) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1008906378532012060) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630359) (lf 1144014369366540342) (lf 1630359) (lf 1630359)) (node (lf 9445854497302812360888) (lf 8560027917512914272268) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375596055) (lf 1138746) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 94561490010152) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967070879) (lf 15435874362) (lf 14967070879) (lf 14967070879)) (node (lf 3260687) (lf 891813891221798932) (lf 3260687) (lf 3260687))) (node (node (lf 819750800901554310) (lf 112155286634520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528773) (lf 918828887084269612) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118798918) (lf 9371972922318135263308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 747685509408800794) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 891800697484918810) (lf 155653)) (node (lf 2751782949) (lf 94561490010136) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1144008871808237612) (lf 5436416069) (lf 5436416069)) (node (lf 128108608643239) (lf 8265123246295321624660) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1663115) (lf 3449251) (lf 8560054952304818077732) (lf 1663115)) (node (lf 16040452267) (lf 14630469656) (lf 16040452267) (lf 16040452267)) (node (lf 16040730831) (lf 1026926274868150324) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 1103509463463952426) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 116557561364508) (lf 8191246178216592326704) (lf 12013756563)) (node (lf 136352328261814) (lf 105557411708956) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716423) (lf 9150503894947532996662) (lf 16577716423) (lf 16577716423)) (node (lf 1007709) (lf 7453250294686092181516) (lf 1007709) (lf 1007709))) (node (node (lf 14966595743) (lf 1008911876090232843) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 981879282806915112) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9371954918371161129118) (lf 1026926274868215872) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3277077) (lf 7305766418486741418004) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3391821) (lf 7453367395972985421850) (lf 1204359)) (node (lf 783720904639398026) (lf 136347495333912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043708269824413548682) (lf 105564659515436) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8781695141208057757862) (lf 123159932829786) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 385041) (lf 3441023) (lf 7674755351953225105444) (lf 385041)) (node (lf 97318457409680) (lf 3489988636) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396644407632502259728) (lf 1144026463994478644) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 909831586588475454) (lf 679987) (lf 679987))) (node (node (lf 10000416900) (lf 9060286504) (lf 1044943977549987910) (lf 10000416900)) (node (lf 69823350956091) (lf 1035933474257109020) (lf 69823350956091) (lf 69823350956091)) (node (lf 104576584816600607743361050) (lf 136351656640566) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902529086) (lf 720658413683654676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1335331) (lf 1117004866834595916) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 981884780365135912) (lf 14161633475) (lf 14161633475)) (node (lf 15101206689) (lf 8412724209487914467392) (lf 15101206689) (lf 15101206689)) (node (lf 3391773) (lf 828747003898052630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 891809493980594224) (lf 2483134469)) (node (lf 103915460059277) (lf 123151745237016) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 125355869110316) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 136354877866086) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695879) (lf 100064886702104) (lf 1071957877524906022) (lf 1695879)) (node (lf 1499191) (lf 918828887084204060) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1117015860944044084) (lf 14295916691) (lf 14295916691)) (node (lf 2040053) (lf 7231790286609372577804) (lf 2040053) (lf 2040053))) (node (node (lf 1677910037) (lf 100064886702132) (lf 8191291226307494019142) (lf 1677910037)) (node (lf 140200686117023) (lf 1117004865827602460) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 139646433034298) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 891800697082265620) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 15033171979) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 589864) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859747) (lf 14630469704) (lf 1859747) (lf 1859747)) (node (lf 3260715) (lf 828753600967917590) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899151889) (lf 3539301) (lf 909835987118014534) (lf 4899151889)) (node (lf 3288719403) (lf 589848) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 1116992771199516724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693645) (lf 134703463268422) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027071633) (lf 1105944) (lf 936849888971980842) (lf 14027071633)) (node (lf 135802102669463) (lf 125351036878876) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804037) (lf 1116992771199549494) (lf 14832804037) (lf 14832804037)) (node (lf 2023655) (lf 792721504743063564) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 981884783653765174) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 1117015860944044060) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364451407) (lf 14630469690) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 7453232284685629177876) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 116553869918232) (lf 1368103) (lf 1368103)) (node (lf 1468216364308684866) (lf 1026943867054456872) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 9003074085041039229092) (lf 9371900864724097204300) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3522871) (lf 7305793441184017317910) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 6493992588950267789338) (lf 286731)) (node (lf 3288670245) (lf 1026915279751708696) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 7822239236948668891180) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 9371927890719907987540) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 7453277329477995986980) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 15033171992) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1144019866924613684) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 1103492971191943216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 15944596496403) (lf 123154631229468) (lf 8560199074089963962416) (lf 15944596496403)) (node (lf 34638576050203) (lf 119852807700508) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568218308758) (lf 9371900852629469298742) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105565) (lf 8560081960708442816524) (lf 2105565) (lf 2105565))) (node (node (lf 12819095703) (lf 116557292929096) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 11543085096) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348688) (lf 8043699256020504772672) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3277079) (lf 7674728321559367811092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3244369) (lf 8560199061995336056858) (lf 1335435)) (node (lf 24741897609229) (lf 100060390408216) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 8043699245025388494892) (lf 44535388921869) (lf 44535388921869)) (node (lf 1908841) (lf 136354072559706) (lf 1908841) (lf 1908841))) (node (node (lf 647215) (lf 9060024331) (lf 7453250308979743342630) (lf 647215)) (node (lf 3691421747) (lf 4832165916) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322190992) (lf 1035944469373550644) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007219) (lf 1103496271471706186) (lf 2007219) (lf 2007219))) (node (node (lf 116558232961156) (lf 116557292929064) (lf 1044949475108126800) (lf 116558232961156)) (node (lf 69823350956063) (lf 112155286896668) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253867210) (lf 918839882200645690) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140203773386943) (lf 7674521155976508391444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3422871587) (lf 1008922874092453972) (lf 3422871587) (lf 3422871587)) (node (lf 42336097181763) (lf 1116992771199516712) (lf 42336097181763) (lf 42336097181763)) (node (lf 1859683) (lf 125357211287616) (lf 1859683) (lf 1859683)) (node (lf 3195173) (lf 792721505414152214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 108864000491590) (lf 11074117765)) (node (lf 130304007577765) (lf 136347495383064) (lf 130304007577765) (lf 130304007577765)) (node (lf 112713566560397) (lf 136350985551916) (lf 112713566560397) (lf 112713566560397)) (node (lf 16644907238) (lf 666609718516678668) (lf 16644907238) (lf 16644907238))) (node (node (lf 7600842271574581133446) (lf 9060286488) (lf 7674737338654227218470) (lf 7600842271574581133446)) (node (lf 65425170161687) (lf 1026915279751708700) (lf 65425170161687) (lf 65425170161687)) (node (lf 14698569923) (lf 1144039658134208564) (lf 14698569923) (lf 14698569923)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 116557292929076) (lf 8781695128555888640080) (lf 50031738724379)) (node (lf 1144019871287656622) (lf 1026937269984591900) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305051) (lf 1026932871938015290) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 1044923084413141012) (lf 3252619) (lf 3252619))) (node (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182341) (lf 1008918473160097832) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162274341) (lf 15033172040) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 8560036930209727168534) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989885655154692) (lf 3309935) (lf 999910178688843850) (lf 1188989885655154692)) (node (lf 3154468903) (lf 13690830872) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 116553870164020) (lf 5436465223) (lf 5436465223)) (node (lf 1941709) (lf 134705744969832) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 9328459804) (lf 7674755355251759988778) (lf 1543675923)) (node (lf 105015642742935) (lf 139646432870428) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 8043645207327418089526) (lf 1827027) (lf 1827027)) (node (lf 1693419988264583272) (lf 891800696545394700) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10478164980977407000588) (lf 9060286522) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744817) (lf 1117018059967332380) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 1035951066443415610) (lf 15101321435) (lf 15101321435)) (node (lf 3244301) (lf 828759098391920660) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 229400) (lf 56628540203047) (lf 56628540203047)) (node (lf 1468229558850871362) (lf 1117018059967332392) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 1892455) (lf 9150566957436944203852) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 8191246163922941165590) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 828755800259641370) (lf 548899)) (node (lf 10920940892388331929636) (lf 105557411659800) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12175256455500754599946) (lf 100067101294636) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407143526567) (lf 9371954912317672259668) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552835717) (lf 3416479) (lf 882806693040783396) (lf 112711552835717)) (node (lf 11215841098488869093392) (lf 1117018059967332376) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 139646433034292) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 104465953628222) (lf 974947) (lf 974947))) (node (node (lf 29139004497941) (lf 229387) (lf 891820490707484740) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 475164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950549) (lf 123157516910646) (lf 16711950549) (lf 16711950549)) (node (lf 2007229) (lf 7453340366678639755276) (lf 2007229) (lf 2007229))) (node (node (lf 123708011454623) (lf 1105992) (lf 123708011454623) (lf 123708011454623)) (node (lf 97322144410151951708749891) (lf 3892740136) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101321425) (lf 8265096213702441074752) (lf 15101321425) (lf 15101321425)) (node (lf 3490073) (lf 8560181044298291658772) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3375445) (lf 101166211137574) (lf 1597603)) (node (lf 59926672416781) (lf 1035927976698888216) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132727140421) (lf 9371864818334892130348) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500755017) (lf 9371972933313251541088) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 9059926040) (lf 8560081975002093977638) (lf 1302673)) (node (lf 3959873587) (lf 123151745089564) (lf 3959873587) (lf 3959873587)) (node (lf 123159329734800) (lf 1008926169741606964) (lf 123159329734800) (lf 123159329734800)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795))) (node (node (lf 30238650343447) (lf 126453166161960) (lf 8560181067388035842110) (lf 30238650343447)) (node (lf 69823216705567) (lf 589852) (lf 69823216705567) (lf 69823216705567)) (node (lf 999919527894007962) (lf 12885426234) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1148553160883421374) (lf 7453178241490100633620) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12013838499) (lf 1144030862041055243) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 116553870164008) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504023779) (lf 139650862661696) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 909815095725998102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 127555698163816) (lf 13221798021)) (node (lf 130303739076749) (lf 981890277923356696) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 100060390408244) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040681643) (lf 1103509461450686476) (lf 16040681643) (lf 16040681643))) (node (node (lf 5435957261) (lf 116553869885451) (lf 8191264187117543702566) (lf 5435957261)) (node (lf 105015777091763) (lf 100059182432284) (lf 105015777091763) (lf 105015777091763)) (node (lf 51132995510293) (lf 1144050653250650164) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 119856096297012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 1144030862041055260) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305037) (lf 981901273039798330) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 7231862348601457147924) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565667) (lf 17046683659) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 1144026463994478632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 107598678076771388835266596) (lf 15435874376) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 7674638250666331865110) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3391859) (lf 6494001601647080685604) (lf 1138699)) (node (lf 7449468967) (lf 1008922871206674456) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 475188) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 1044925281758674980) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570224147) (lf 100064886702108) (lf 882806693846089776) (lf 5570224147)) (node (lf 9076653869361651925158) (lf 918834384642424860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2023647) (lf 9371810780636921724982) (lf 2023647) (lf 2023647)) (node (lf 136905775456441) (lf 6493992581253686394892) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 4228112411) (lf 116553870163979) (lf 4228112411) (lf 4228112411)) (node (lf 106115557105825) (lf 16643981340) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202833862815) (lf 15301640250) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162383) (lf 8560081965106489327636) (lf 3162383) (lf 3162383))) (node (node (lf 10847144912193109418018) (lf 3489988632) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1035941177349128326) (lf 17046683688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 56631493189671) (lf 9150593979034708475980) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 8560199059796312801302) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 891813891624452122) (lf 1204357)) (node (lf 10994520702001000833034) (lf 119852807651352) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13758980291) (lf 1026915279751823404) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 136353669906516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401546) (lf 3539325) (lf 1044936279626416164) (lf 918828891648401546)) (node (lf 106114751783085) (lf 16643981336) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 1026932871938015284) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007699) (lf 114361558327376) (lf 1007699) (lf 1007699))) (node (node (lf 46732801122309) (lf 9328558120) (lf 1044942878038360132) (lf 46732801122309)) (node (lf 1564735) (lf 954868679756480540) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 125356540198966) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153055660864929980) (lf 8191264172823892541452) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 123158188531870) (lf 981896878281670732) (lf 123158188531870) (lf 123158188531870)) (node (lf 15235326147) (lf 123151745187880) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 8265123235300205346880) (lf 15101305041) (lf 15101305041)) (node (lf 3244315) (lf 8191291198819703324692) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3490133) (lf 101166479573034) (lf 172037)) (node (lf 97318390292621) (lf 4832313368) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551661581) (lf 9371900847131911159852) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500738601) (lf 9372063005305799114848) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1433739) (lf 9328459800) (lf 909828290939273254) (lf 1433739)) (node (lf 1387172460461703204) (lf 139646432772124) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6107586627) (lf 1144034160575987764) (lf 6107586627) (lf 6107586627)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349))) (node (node (lf 1252030385236402194) (lf 136348502523944) (lf 8781560010671462629438) (lf 1252030385236402194)) (node (lf 96114251522628260181950494) (lf 1008918473160097820) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241869901) (lf 119852807815226) (lf 6241869901) (lf 6241869901)) (node (lf 17249018049) (lf 792721505279934484) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235080355) (lf 14630469643) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 136347495383080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 13690830920) (lf 1892579) (lf 1892579)) (node (lf 3457321) (lf 6493992586751244533782) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3391845) (lf 891820489096872004) (lf 1630343)) (node (lf 8707709976289488486540) (lf 1144019866924613656) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1008906378532012084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130857723052202) (lf 936830094205911060) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715085) (lf 119856096296984) (lf 828759099868315690) (lf 10805715085)) (node (lf 105015777091735) (lf 112155286732828) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726246480931749908) (lf 981884780365168694) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130743) (lf 828747003226963980) (lf 16712130743) (lf 16712130743))) (node (node (lf 86871821664394) (lf 139646432870411) (lf 86871821664394) (lf 86871821664394)) (node (lf 21475369008) (lf 1117012562409111580) (lf 21475369008) (lf 21475369008)) (node (lf 53332690034767) (lf 1117009263874179130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 8560027921910960783380) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 100059182235672) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 43435608825923) (lf 1008926169741606952) (lf 43435608825923) (lf 43435608825923)) (node (lf 125909316706469) (lf 8265096220299510841420) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506485) (lf 909828289865531414) (lf 3506485) (lf 3506485)))) (node (node (node (lf 614411) (lf 3252619) (lf 8560036937906308562980) (lf 614411)) (node (lf 12819243183) (lf 1117009263874179096) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 918839882200645684) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 1103509463195516966) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161191059) (lf 9328721948) (lf 7305766433879904206896) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 1035927976698888220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023575) (lf 8043699250522946633782) (lf 2023575) (lf 2023575)) (node (lf 1040507) (lf 828753600296828940) (lf 1040507) (lf 1040507))) (node (node (lf 6375858207) (lf 136347495383051) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 819749693805658152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699612367) (lf 16643981370) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 909828289731313684) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583015338118) (lf 119852807553048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 954857684640104492) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 126457528238156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 792721505682587674) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3457347) (lf 909815095994433562) (lf 286725)) (node (lf 3288670247) (lf 94561892663320) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 819749694074175532) (lf 7047028805) (lf 7047028805)) (node (lf 135805726957799) (lf 8412697198885266473044) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155085) (lf 3473785) (lf 828759099465662500) (lf 1155085)) (node (lf 12819226791) (lf 1117012562409111576) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 1035933474257109044) (lf 13893198023) (lf 13893198023)) (node (lf 17114718415) (lf 1103489672657010736) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161240211) (lf 119852807454731) (lf 8560181059691454447664) (lf 14161240211)) (node (lf 16644513974) (lf 4832313372) (lf 16644513974) (lf 16644513974)) (node (lf 14966907031) (lf 8265096208204882935862) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 8560054939110678544396) (lf 893021) (lf 893021))) (node (node (lf 10671579287) (lf 12885426187) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 1008900880973791272) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 12885491776) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 7453340371076686266388) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3490125) (lf 7453376403172240179226) (lf 1335431)) (node (lf 1417261) (lf 139646432870424) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9371810775139363586092) (lf 1679437) (lf 1679437)) (node (lf 9076843046387410583718) (lf 9150593986731289870426) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253963) (lf 3506559) (lf 8560226089090658467876) (lf 253963)) (node (lf 105564995960976) (lf 100059182333980) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573325) (lf 981901273039798324) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 1103509464806129726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116558232961156) (lf 9328721960) (lf 1071965575314260038) (lf 116558232961156)) (node (lf 35738356211743) (lf 12885426204) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350219) (lf 139650191573046) (lf 122610379350219) (lf 122610379350219)) (node (lf 14093884496544902398014) (lf 828744804740546580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2617548835) (lf 1144026464598868044) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1026920777309929512) (lf 15235375299) (lf 15235375299)) (node (lf 17248821409) (lf 123158187999296) (lf 17248821409) (lf 17248821409)) (node (lf 3440925) (lf 7453178242589612261398) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 909823892490108976) (lf 4630618117)) (node (lf 130303739125901) (lf 125351036928024) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 9150611975841031946284) (lf 121510062301387) (lf 121510062301387)) (node (lf 136355080093924) (lf 139653412798566) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433759) (lf 3892510731) (lf 7305766428382346068006) (lf 1433759)) (node (lf 34638307680295) (lf 954857684640038940) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794259) (lf 1144037459110920244) (lf 1794259) (lf 1794259)) (node (lf 2007269) (lf 7305577262904345001996) (lf 2007269) (lf 2007269))) (node (node (lf 153933305790484) (lf 9328607284) (lf 8560226107782356140102) (lf 153933305790484)) (node (lf 140200551833775) (lf 1144026463994478620) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 954875276826345530) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 909815095591780372) (lf 3195139) (lf 3195139))) (node (node (lf 29139809902627) (lf 1144037459110920203) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377247941) (lf 136347495497768) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 1117012562409111624) (lf 1876069) (lf 1876069)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4899282961) (lf 3457383) (lf 936857584882286662) (lf 4899282961)) (node (lf 3288719399) (lf 136347495497752) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898083468) (lf 1144014369366392884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315693613) (lf 111061412782154) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027202705) (lf 196619) (lf 7453340383171314171946) (lf 14027202705)) (node (lf 105015642841255) (lf 126450682724380) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803989) (lf 1144014369366425654) (lf 14832803989) (lf 14832803989)) (node (lf 16577781943) (lf 101165808320524) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237069845) (lf 1026920779927552054) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115691389089) (lf 1144037459110920220) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913153249393756454942) (lf 1117012562409111610) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326217) (lf 7674593213570546450452) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 119852807454744) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106405347394) (lf 15033172008) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 9003056068993060733092) (lf 8265123241897275113548) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7453223280784909303834) (lf 548875)) (node (lf 57727649128485) (lf 11543085080) (lf 57727649128485) (lf 57727649128485)) (node (lf 99739700883462732043010058) (lf 8043600165833586163756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288167) (lf 8486511196778003169364) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 1117015860944044056) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714439) (lf 116553870278708) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712428351662) (lf 909823890007081008) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29139004465171) (lf 125351036682251) (lf 8781695110963702595632) (lf 29139004465171)) (node (lf 32439015923739) (lf 123151745237020) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843413) (lf 119858981978166) (lf 1843413) (lf 1843413)) (node (lf 2105533) (lf 882806691430170636) (lf 2105533) (lf 2105533))) (node (node (lf 14966579351) (lf 119856096297032) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1116987273641295912) (lf 5033746499) (lf 5033746499)) (node (lf 193520556802128) (lf 8412634137495366893632) (lf 193520556802128) (lf 193520556802128)) (node (lf 3293463) (lf 7453376399873705295892) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3260753) (lf 891802896910827556) (lf 1597579)) (node (lf 59926403964965) (lf 918834384642424856) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 8265060173910305767468) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500755045) (lf 139652607492186) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105864873607178) (lf 100064618266635) (lf 828759099599880230) (lf 9961593105864873607178)) (node (lf 3959857203) (lf 112155286634524) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 14227767348) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023651) (lf 1103509466014089296) (lf 2023651) (lf 2023651))) (node (node (lf 14228299908) (lf 116557561364520) (lf 7453367415764194721854) (lf 14228299908)) (node (lf 34638576148527) (lf 116553870278684) (lf 34638576148527) (lf 34638576148527)) (node (lf 999920078253867162) (lf 954868679756480570) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1153061708850118878) (lf 720660612706942996) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6644097059) (lf 1026937272601968724) (lf 6644097059) (lf 6644097059)) (node (lf 46734143692867) (lf 1144014369366392872) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913040483) (lf 9150611986836148224064) (lf 6913040483) (lf 6913040483)) (node (lf 3227941) (lf 101165808402454) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 111063023747146) (lf 13221601413)) (node (lf 103915728511117) (lf 139646432919576) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301381) (lf 139649520484396) (lf 121510062301381) (lf 121510062301381)) (node (lf 16644907236) (lf 1103463281961631756) (lf 16644907236) (lf 16644907236))) (node (node (lf 1187857) (lf 9328721944) (lf 8191246172719034187814) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1035922479140667420) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 15435874356) (lf 14698569875) (lf 14698569875)) (node (lf 8121147495) (lf 8559955859918876213260) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673615379) (lf 116553870114827) (lf 32437673615379) (lf 32437673615379)) (node (lf 1144019871287656606) (lf 1035944469373550620) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832853205) (lf 13690830906) (lf 14832853205) (lf 14832853205)) (node (lf 3260675) (lf 6125057704176870785044) (lf 3260675) (lf 3260675))) (node (node (lf 55528894341157) (lf 15436177510) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 1026932871938015272) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 107598678076773038304280644) (lf 1144037459110920264) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 7453250300183650320406) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188989886728896516) (lf 3342703) (lf 1044946174962630730) (lf 1188989886728896516)) (node (lf 4228243499) (lf 1117004865827602456) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 119852807700532) (lf 6376005711) (lf 6376005711)) (node (lf 1941677) (lf 1103478676735262756) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 9060122652) (lf 8191264189316566958122) (lf 1812111379)) (node (lf 135802505322663) (lf 100059450884124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728711) (lf 8265006136212335362102) (lf 1728711) (lf 1728711)) (node (lf 1693419988264583272) (lf 909815095054909452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279072873654419468) (lf 9328721978) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197744801) (lf 1144039658134208540) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202833862875) (lf 15033172026) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260685) (lf 7305703368091958116372) (lf 3260685) (lf 3260685))) (node (node (lf 10846928735012546469922) (lf 136347495137304) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 13893165251) (lf 1144039658134208552) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616135) (lf 8412724216084984234060) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522875) (lf 8560181045397803286550) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 9518817198302440800260) (lf 3293511) (lf 7453250302382673575962) (lf 9518817198302440800260)) (node (lf 1400875) (lf 4832264216) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 9371765739143089799212) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008828350631) (lf 125358553464916) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774698310208405636) (lf 3441021) (lf 891813892295540772) (lf 774698310208405636)) (node (lf 11215908654132681342992) (lf 1144039658134208536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523156041) (lf 954875276826345524) (lf 44535523156041) (lf 44535523156041)) (node (lf 974931) (lf 104465953677374) (lf 974931) (lf 974931))) (node (node (lf 46731190542357) (lf 1138716) (lf 909834889216999492) (lf 46731190542357)) (node (lf 11585104749883086422042) (lf 136347495383068) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16644833492) (lf 9150593966940080570422) (lf 16644833492) (lf 16644833492)) (node (lf 1941725) (lf 7453367388276404027404) (lf 1941725) (lf 1941725))) (node (node (lf 123708011454609) (lf 589835) (lf 123708011454609) (lf 123708011454609)) (node (lf 13356277955) (lf 112155286732840) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 116561118134336) (lf 15101321377) (lf 15101321377)) (node (lf 3522841) (lf 7674755343157132083220) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3391829) (lf 891803996422455334) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 12214255640) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 8043735273822407524396) (lf 59928820162629) (lf 59928820162629)) (node (lf 66527500754985) (lf 9371981940512506298464) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1433745) (lf 1879244811) (lf 855785095410728998) (lf 1433745)) (node (lf 12282388643) (lf 125351036780572) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1026940568519524404) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 720657313635139596) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856673923090) (lf 1105960) (lf 7674755366246876266558) (lf 10256632915856673923090)) (node (lf 96111964126363120197550110) (lf 139646433034268) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810525) (lf 1116998268757737530) (lf 1810525) (lf 1810525)) (node (lf 17249067257) (lf 738678309751390228) (lf 17249067257) (lf 17249067257))) (node (node (lf 15235063971) (lf 1144030862913814612) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 119852807700520) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 9372062987713613070400) (lf 1876195) (lf 1876195)) (node (lf 3260711) (lf 936836693490270230) (lf 3260711) (lf 3260711)))) (node (node (node (lf 882795696851353733) (lf 3490145) (lf 130854233047150) (lf 882795696851353733)) (node (lf 6936768500368374268044) (lf 1008911876090232856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 918834384642424884) (lf 130306155323533) (lf 130306155323533)) (node (lf 15235375275) (lf 87970863341588) (lf 15235375275) (lf 15235375275))) (node (node (lf 401425) (lf 116557561364504) (lf 8560199068592405823526) (lf 401425)) (node (lf 101717107957927) (lf 3892740124) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262509879364) (lf 864791188308705334) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 17114800375) (lf 7453160222693544607756) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897477251082) (lf 123154631229492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 1008926169741606940) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1008922871206674490) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 7305649324896429572116) (lf 3514795) (lf 3514795))) (node (node (lf 125905692565637) (lf 2684583960) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1026937269984591912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076773038304034852) (lf 16643981384) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3391797) (lf 8560081966206000955414) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106507) (lf 3424627) (lf 828753601907441700) (lf 106507)) (node (lf 7449600047) (lf 1026937269984591896) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 136347495383092) (lf 7449731147) (lf 7449731147)) (node (lf 1957999) (lf 1103478676869480486) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 9328607260) (lf 891813893100847152) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 954863182198259740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826967) (lf 981884780365283382) (lf 1826967) (lf 1826967)) (node (lf 17249018041) (lf 828752500785184780) (lf 17249018041) (lf 17249018041))) (node (node (lf 6375596059) (lf 119852807700491) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 17046683676) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967070927) (lf 1117018059967332410) (lf 14967070927) (lf 14967070927)) (node (lf 3211535) (lf 855785094202769428) (lf 3211535) (lf 3211535))) (node (node (lf 127005875298467) (lf 3892641816) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 819749693805723692) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 9371954907919625748556) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 8560226081394077073430) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 909828290133966874) (lf 1335429)) (node (lf 10994520702000933650442) (lf 125351036878872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698520779) (lf 11543199788) (lf 14698520779) (lf 14698520779)) (node (lf 135805189808295) (lf 139652204838996) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 918828891447050372) (lf 3359103) (lf 7453340379872779288612) (lf 918828891447050372)) (node (lf 106114751766673) (lf 17046683672) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 1035940071326974004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007667) (lf 134705745166440) (lf 1007667) (lf 1007667))) (node (node (lf 83417800140907063963435012) (lf 100064618266664) (lf 909835988728627270) (lf 83417800140907063963435012)) (node (lf 35738356244535) (lf 981890277923356700) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608357357961290) (lf 9150611981338590085174) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2089087) (lf 8560199054298754662412) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079184) (lf 1008918476045942860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13624729795) (lf 426024) (lf 13624729795) (lf 13624729795)) (node (lf 15101304993) (lf 119859653066816) (lf 15101304993) (lf 15101304993)) (node (lf 3277083) (lf 8560226080294565445652) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3539285) (lf 891806195445710890) (lf 303109)) (node (lf 130304007577771) (lf 112155286781976) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 8412724198492798189612) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 57731139051561) (lf 126459138850916) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1695883) (lf 94567328481304) (lf 936849888703545382) (lf 1695883)) (node (lf 1387172460461703188) (lf 94561490010140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1745107) (lf 1026943867054456884) (lf 1745107) (lf 1745107)) (node (lf 958565) (lf 6493920523659648335884) (lf 958565) (lf 958565))) (node (node (lf 12282159251) (lf 94567328710700) (lf 7674737355146901635140) (lf 12282159251)) (node (lf 106115691372703) (lf 1026932871938015260) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241869853) (lf 125351037042746) (lf 6241869853) (lf 6241869853)) (node (lf 17248821441) (lf 101165808386068) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013887651) (lf 14630871130) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 139646432919592) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007363) (lf 1144026463994478664) (lf 15504007363) (lf 15504007363)) (node (lf 3162411) (lf 7305649325995941199894) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860869) (lf 3424613) (lf 909834887606386756) (lf 1677860869)) (node (lf 8707709974640019669132) (lf 116553870278680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1026920777309929524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 129757540335786) (lf 936830094608564244) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879456909) (lf 123154362794008) (lf 7453277332776530870314) (lf 11879456909)) (node (lf 135802505339063) (lf 116553870114844) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509764628) (lf 1008906378532044854) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17114783975) (lf 7453178237092054122508) (lf 17114783975) (lf 17114783975))) (node (node (lf 119857371897994) (lf 100064886734902) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691421881) (lf 1026943867054456860) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825498701915) (lf 1144030862041055290) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))) (node (node (lf 125355399856260) (lf 3892543512) (lf 125355399856260) (lf 125355399856260)) (node (lf 56629748359235) (lf 14630469672) (lf 56629748359235) (lf 56629748359235)) (node (lf 130307766132933) (lf 8412670172889455689804) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522869) (lf 936849887629803542) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155211) (lf 3375481) (lf 6494019616045590200356) (lf 1155211)) (node (lf 16040468655) (lf 1144030862041055256) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 954868679756480564) (lf 14027448523) (lf 14027448523)) (node (lf 13503584176538181550126) (lf 909820591069544490) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 112155286536203) (lf 7453340386469849055280) (lf 10403111059)) (node (lf 136902151184567) (lf 12214255644) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005383) (lf 8265060179407863906358) (lf 14967005383) (lf 14967005383)) (node (lf 1007707) (lf 7305658327697637818380) (lf 1007707) (lf 1007707))) (node (node (lf 10805829787) (lf 105562176553024) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 94561892663336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140202699612319) (lf 17046683706) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 1035927981061849222) (lf 125351036780568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436416071) (lf 1008900880973856812) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118569510) (lf 136353133035596) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440961) (lf 101165808435226) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3195205) (lf 936836693758705690) (lf 548869)) (node (lf 57727649128487) (lf 954857684640038936) (lf 57727649128487) (lf 57727649128487)) (node (lf 7047094345) (lf 7084369473998944649260) (lf 7047094345) (lf 7047094345)) (node (lf 131407277777095) (lf 119860995244116) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 42334217805837) (lf 3506553) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 16040452263) (lf 1144034160575987736) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 12885426228) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 1103490772168654896) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 119856096296988) (lf 7674755358550294872112) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 112155286781980) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577716375) (lf 8412670160794827784246) (lf 16577716375) (lf 16577716375)) (node (lf 1711434936395595868) (lf 828759097855049740) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12819095707) (lf 1144019866924613643) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1026915279751708712) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1144019866924679232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211543) (lf 8560145015501272629268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3178833) (lf 7674755346455666966554) (lf 1597575)) (node (lf 26941055131685) (lf 100059450884120) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 11543314476) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 125358956118106) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385055) (lf 3539327) (lf 8781695104366632828964) (lf 385055)) (node (lf 105564995944592) (lf 3892641820) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 1008922871206674484) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 1103509465208782916) (lf 2023669) (lf 2023669))) (node (node (lf 14228299922) (lf 112159246352424) (lf 936859785516154954) (lf 14228299922)) (node (lf 69823350956087) (lf 1116998268757737500) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 9372062982216054931510) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388959) (lf 7305586274501646270484) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2885984291) (lf 981901273039798283) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1035927976698888232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345375905) (lf 9150593972437638709312) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 738678309885607958) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 104465953980478) (lf 4630683653)) (node (lf 103915728511141) (lf 126450682773528) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 9371972904725949218860) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638249700) (lf 139654620758136) (lf 15638249700) (lf 15638249700))) (node (node (lf 1695903) (lf 9328607256) (lf 7453340380972290916390) (lf 1695903)) (node (lf 34638307581975) (lf 981879282806915100) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728707) (lf 15301640244) (lf 1728707) (lf 1728707)) (node (lf 2007253) (lf 7453151215494289850380) (lf 2007253) (lf 2007253))) (node (node (lf 1269787) (lf 105557411659787) (lf 8781587036667273412678) (lf 1269787)) (node (lf 140200551833759) (lf 981901273039798300) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820701) (lf 981896874993221690) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 936836693356052500) (lf 3219847) (lf 3219847))) (node (node (lf 29140078370853) (lf 15301640203) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 139646433034280) (lf 117111747289221) (lf 117111747289221)) (node (lf 59930162520133) (lf 1144034160575987784) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326251) (lf 7453232285785140805654) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899282969) (lf 3244399) (lf 1044943975939375174) (lf 4899282969)) (node (lf 4228259887) (lf 139646433034264) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 105557411708980) (lf 1695823) (lf 1695823)) (node (lf 7315497005) (lf 134703731703882) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845490254913676) (lf 136348502523928) (lf 7453367404769078444074) (lf 936845490254913676)) (node (lf 105015642841239) (lf 426012) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295802005) (lf 7527136373262611120182) (lf 14295802005) (lf 14295802005)) (node (lf 2023607) (lf 855771899526365196) (lf 2023607) (lf 2023607))) (node (node (lf 1279072873654468628) (lf 12214951990) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 141300197744825) (lf 1035953265466703900) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913288357932668928030) (lf 1144034160575987770) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178765) (lf 8560036929110215540756) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 125351036682264) (lf 56628540153895) (lf 56628540153895)) (node (lf 1468229558448218178) (lf 1035953265466703912) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 9003074083391570215076) (lf 8412697194487219961932) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391803) (lf 7453376400973216923670) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 828753601236353050) (lf 286739)) (node (lf 7046766629) (lf 100059182432280) (lf 7046766629) (lf 7046766629)) (node (lf 12175202411205714526218) (lf 8412535047308448284716) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608413863) (lf 123159530176596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95117487743109) (lf 3375485) (lf 8781442902787499622436) (lf 95117487743109)) (node (lf 35737416605737) (lf 1144037459110920216) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 123151745351732) (lf 16040845519) (lf 16040845519)) (node (lf 974965) (lf 1103496269726875696) (lf 974965) (lf 974965))) (node (node (lf 46732801122323) (lf 125353654517788) (lf 891817192172601406) (lf 46732801122323)) (node (lf 11585104751532957909034) (lf 125351036928028) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 2040021) (lf 9371927874227233570870) (lf 2040021) (lf 2040021)) (node (lf 2007277) (lf 909828289194442764) (lf 2007277) (lf 2007277))) (node (node (lf 14966841503) (lf 125353386082376) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 1144008871808172072) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212113) (lf 9150503900445091135552) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 7674737328758622568468) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3293521) (lf 909817295420342308) (lf 1335443)) (node (lf 59926403964941) (lf 954863182198259736) (lf 59926403964941) (lf 59926403964941)) (node (lf 42336231399437) (lf 8412634126500250615852) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731273498697) (lf 9372063002007264231514) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187979) (lf 9060286475) (lf 7305703377987562766374) (lf 1187979)) (node (lf 3557187619) (lf 116553870016540) (lf 3557187619) (lf 3557187619)) (node (lf 1008921229322190992) (lf 1117009263874179124) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023635) (lf 1103512766159634536) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 119856096297000) (lf 7453376422963449479230) (lf 1237015)) (node (lf 34638576148511) (lf 119852807815196) (lf 34638576148511) (lf 34638576148511)) (node (lf 999920078253801626) (lf 981890277923356730) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1153061708850118846) (lf 6125012668180596998164) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 11208532131) (lf 14227767307) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 105557411708968) (lf 46734412128323) (lf 46734412128323)) (node (lf 6913024067) (lf 126456722931776) (lf 6913024067) (lf 6913024067)) (node (lf 3162407) (lf 882793497961725974) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3342687) (lf 114361558630480) (lf 11074183301)) (node (lf 130304007577741) (lf 918839882200645656) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 100059450884148) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040878283) (lf 666609718919331852) (lf 16040878283) (lf 16040878283))) (node (node (lf 139277) (lf 112159246352408) (lf 8560181054193896308774) (lf 139277)) (node (lf 11437512784544503578646) (lf 11543085084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1744981) (lf 16643981364) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 116557561364532) (lf 50031738740763) (lf 50031738740763)) (node (lf 1144019871287591070) (lf 14227767324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832853197) (lf 1117004865827602490) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 6493992585651732906004) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 16643981323) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954875284410613892) (lf 13690830888) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076773038304280612) (lf 15301640264) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 7305703369191469744150) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1188989886728962052) (lf 3482023) (lf 1071967772726902858) (lf 1188989886728962052)) (node (lf 7449468971) (lf 1144026463994478616) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 123151745237044) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 1103492970386636836) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 3489890315) (lf 8560199070791429079082) (lf 1812127763)) (node (lf 135802505322647) (lf 864791188308672540) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728663) (lf 105565330604086) (lf 1728663) (lf 1728663)) (node (lf 206716307161204) (lf 936836692819181580) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1302559) (lf 112159246352442) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 15435874332) (lf 106115557171377) (lf 106115557171377)) (node (lf 17114603743) (lf 1117015860944044090) (lf 17114603743) (lf 17114603743)) (node (lf 3293453) (lf 7453277320681902964756) (lf 3293453) (lf 3293453))) (node (node (lf 10847144907794660253730) (lf 139646432673816) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503777987) (lf 15435874344) (lf 15503777987) (lf 15503777987)) (node (lf 61029942616103) (lf 8486511192379956658252) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 7674755344256643710998) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 7453277323980437848090) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 112155286732824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 864785690750566444) (lf 13893214411) (lf 13893214411)) (node (lf 135805726941383) (lf 9371972926716181774420) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918813498284261508) (lf 3473789) (lf 909828290805055524) (lf 918813498284261508)) (node (lf 11215908654132681310224) (lf 15435874328) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750412361) (lf 981896874993221684) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899))) (node (node (lf 46732801155093) (lf 139646432673803) (lf 936856486981271620) (lf 46732801155093)) (node (lf 12953559213) (lf 139646432919580) (lf 12953559213) (lf 12953559213)) (node (lf 1794139) (lf 9371954895824997842998) (lf 1794139) (lf 1794139)) (node (lf 1941693) (lf 7453376395475658784780) (lf 1941693) (lf 1941693))) (node (node (lf 105563922088080) (lf 1138760) (lf 105563922088080) (lf 105563922088080)) (node (lf 13624713411) (lf 116553870114856) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 9150539929242110165056) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162395) (lf 8191264177221939052564) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3424597) (lf 909818394931970086) (lf 1089541)) (node (lf 11068262641749675245580) (lf 1144014369366392856) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 8412670155297269645356) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731273269289) (lf 136354475212896) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1695889) (lf 9328361496) (lf 882806693175001126) (lf 1695889)) (node (lf 12282388627) (lf 327708) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 14630469684) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691))) (node (node (lf 1252017190694215698) (lf 327691) (lf 8191264200311683235902) (lf 1252017190694215698)) (node (lf 96114251527134608856825886) (lf 954875276826345500) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321755) (lf 1144019866924613690) (lf 6510321755) (lf 6510321755)) (node (lf 17249067233) (lf 747685509006147604) (lf 17249067233) (lf 17249067233))) (node (node (lf 11476983971) (lf 1008926169741606923) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 125351036928040) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 954875276826345544) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 999887088273571862) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3514795) (lf 891817190561988670) (lf 1237127)) (node (lf 8707709976289488486564) (lf 12885426200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 954863182198259764) (lf 121509793800333) (lf 121509793800333)) (node (lf 130857723248842) (lf 134702523645972) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 663569) (lf 119855827861528) (lf 8560226090190170095654) (lf 663569)) (node (lf 101717107957911) (lf 105557411659804) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308438262509879316) (lf 918834384642457654) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130791) (lf 7674521151578461880332) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 425995) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 1026940568519524380) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008927827197329612) (lf 1026937269984591930) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 7453223277486374420500) (lf 3547567) (lf 3547567))) (node (node (lf 94569074278532) (lf 94560953008152) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276964839556) (lf 14227767336) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108474425541) (lf 17046683720) (lf 128108474425541) (lf 128108474425541)) (node (lf 3424565) (lf 855785094336987158) (lf 3424565) (lf 3424565)))) (node (node (node (lf 221195) (lf 3473779) (lf 7305658340891777351716) (lf 221195)) (node (lf 11879702699) (lf 1035944469373550616) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 139646432919604) (lf 6375989319) (lf 6375989319)) (node (lf 1648378493358686254) (lf 134702523793446) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10403094675) (lf 105557411463179) (lf 909828291610361904) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 981884780365135900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023623) (lf 12214403126) (lf 2023623) (lf 2023623)) (node (lf 16712016057) (lf 7453223273088327909388) (lf 16712016057) (lf 16712016057))) (node (node (lf 4228112407) (lf 475147) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 1144050653250650140) (lf 141300197695665) (lf 141300197695665)) (node (lf 17114587355) (lf 1144039658134208570) (lf 17114587355) (lf 17114587355)) (node (lf 3244303) (lf 882806691967041556) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 105557411561496) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 94561892728876) (lf 57729259987013) (lf 57729259987013)) (node (lf 65427854647335) (lf 125358016593996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 738678310154043418) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 936849887898239002) (lf 1597573)) (node (lf 11745468587) (lf 126450682724376) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 1144008871808286764) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 9372062998708729348180) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 139275) (lf 3383707) (lf 7453367401470543560740) (lf 139275)) (node (lf 864788446912544912) (lf 1144050653250650136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 13690830900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811091) (lf 909831586185822270) (lf 811091) (lf 811091))) (node (node (lf 83418980732527781374738436) (lf 100059182333963) (lf 936857586492899398) (lf 83418980732527781374738436)) (node (lf 35738356244527) (lf 1008911876090232860) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825608357357961242) (lf 9371972910223507357750) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826438225983) (lf 8781559983183671934988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1008911880453079184) (lf 1026932874555457612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 136347495333928) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 9150566950839874437184) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293467) (lf 8560289130689348747284) (lf 3293467) (lf 3293467)))) (node (node (node (lf 565253) (lf 3359067) (lf 909820593955225642) (lf 565253)) (node (lf 103915460059301) (lf 116553870163992) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939107644646129676) (lf 123156845821996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66527500509225) (lf 136354743648356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302663) (lf 9060122648) (lf 999900283486847014) (lf 1302663)) (node (lf 11363716796102272647188) (lf 819749693805658140) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14698586323) (lf 1035951066443415604) (lf 14698586323) (lf 14698586323)) (node (lf 958549) (lf 828743704692031500) (lf 958549) (lf 958549))) (node (node (lf 12282224791) (lf 11543085067) (lf 8560181070686570725444) (lf 12282224791)) (node (lf 140200686117047) (lf 1035940071326973980) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510321749) (lf 589882) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758855778496) (lf 855771900063236116) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15235113123) (lf 1144034160575987723) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 12885426216) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1008922871206674504) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 7453223278585886048278) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899151877) (lf 3457381) (lf 936856485370658884) (lf 4899151877)) (node (lf 8707709976289488437388) (lf 123151745351704) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 1035927976698888244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857051963562) (lf 1103509462121775126) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14026940557) (lf 123151744958475) (lf 8560081977201117233194) (lf 14026940557)) (node (lf 101717107859607) (lf 119852807651356) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916741) (lf 1026920777309962294) (lf 14295916741) (lf 14295916741)) (node (lf 2089207) (lf 738678309214519308) (lf 2089207) (lf 2089207))) (node (node (lf 119857170497674) (lf 100064618414134) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691421873) (lf 1035951066443415580) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690034719) (lf 1008926169741606970) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 1026915284114751620) (lf 105557411463192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630151028807) (lf 1117012562409111592) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108474179749) (lf 8486457149184428113996) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1269899) (lf 3408249) (lf 828755800930730020) (lf 1269899)) (node (lf 11745452199) (lf 1026940568519524376) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 981890277923356724) (lf 14027448519) (lf 14027448519)) (node (lf 17114718439) (lf 1103492970789290026) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 116557292929052) (lf 7453376415266868084784) (lf 12013723795)) (node (lf 12886417590) (lf 1116992771199516700) (lf 12886417590) (lf 12886417590)) (node (lf 14967005335) (lf 8412634131997808754742) (lf 14967005335) (lf 14967005335)) (node (lf 1007675) (lf 7453232280287582666764) (lf 1007675) (lf 1007675))) (node (node (lf 10805829783) (lf 954868679756480523) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 918828887084204072) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114587343) (lf 1144050653250650170) (lf 17114587343) (lf 17114587343)) (node (lf 3195157) (lf 999900282278887444) (lf 3195157) (lf 3195157))) (node (node (lf 1035927981531652230) (lf 327704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028807) (lf 11543150636) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777123) (lf 139651667968076) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 855771900465889306) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p35573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8a969c2eb06a54b4602c827901954b3e201849ca59305cc03b92c8a59b02dc06482a2a5970b1c8f352c981de4b1e1639210a58b109424f52c385860d4a960c03901194afe0cf85850acd4af692087c0a5770ff41f252a981aa11dc2f892a88eef1ddc05652b9904e127a3bbc777256f490403652b5818e02cc94e477d8efa02b2959c71f0ad14ac638f833aa55f139c28a52ad818a0a8a955d24110554aa610883ff0e954a9e3a883e8a54b1dcc05652a3844a0a4a0f0c1e103dd4a86056877311161f2c14b529f8dee0c0a439c89310e61a92933d2670f6d4a762d184b0a537013c0915299840600f4034529786160cd294ad2410f9d4806900875aa43f00fc202806aa3cf487c42687b703da003c00291e6a43f1d8c3c6921ea41b48340f847f390d21fca949c0b325230314152528f844a0a7a946c37504920a9a8fbc015015a47dc3a2528b909a1f12942c17300ee4a12404c87b10114a260d8825aa3c303d48f048178fee205a943c36305494a1619a81510fea4a0e426879e96cf2d9c05652818096090493fc1b103ad47e618580ad23f2054293ed26106b5481e0d79206a4f7033c044806b24f349043b5527781de04d210bc30b042d474e02c91d2a4eb01e410b52598d764962939c8a10fcf224c3f3527190d21f0a937c6f7061149b607082a4a4d720c43fb8770a4d31f14933c84d0edd499606e8249053d498e03e80dd049248ba930c8810ff91d3e3a78830a4bf0924151525d84f207e2376c6ed0f771c1c43f88931121084e10987d910de1eea377c6bb096e14e437751d384f2474a92dc4b30b11496636586eca4af08648f587c09083224c42047f9a42e1f023f2c7f90fc9220644188808ef71dec0564835912620d28c8c6c1055a0af23dec7bd23220a42916c1a9245a477a92ac2ad0575494e3169162a4a30acc1988310a49f036c8ec489d913e22748e1524d8906032a925c48f0b05478602b818b23c1492605691f70f7d491e44587bca48b0d5414b524390f61eca920c87b0ebd48d61029234a47f227c3f2523d81c648ee2d1819ea473031c1a9521b8d820aec8e086ec8ed3486c3b452378f7e486e90d8292a46b00ec0345233911a1da28b3d1db05251d66352870722ce21c2392c7590e4948c635d8759238548be0258094a45b0864915c7b1242b22343df520da42a1eca5b3c77311161d9a566c23105251ebe5668ae5039a2d9a3a8c8170e9f02b43a8877c8e871ebc3db87430e9e1d6c40a920c90231ddc056474b815a1dcc3bb87430e961d6c408920da41a01b2914c87b1021489e3db884d102948960d481eea44717d4910c38d07d5487e03480030269487604482910ed2486e44687cca433020c23e80caa427484c056521790f61e2290ac87b0eed484e3bc9187026948460568777241f1d2c3c4813a8fa31d3c3e8520d800e0f92905c04b03ad476603e91d88f0b222c3c2520983962ffa903c28500b20b640fc520590d21e72901c171026948063a18785026d47fe44587ae8f3322343cc480d911620328fec0ad0eee47ee3a5881107c547e63cc91f7911a1dd23a3c7990e8e47d63ba80aca3e70da41a7415d80fe05728f8c35304f60e128f7c0b3053d47b6056877723d71d2c3c48136a3d303d40a0478b8f1621a43da51e7826a01a48f2c78511161d6a3bfc88d0efd478e3a787b6a3c30b6c0a041e18f6e02b43a7877a83b3076400e81e082c301fc0b051df835207b20b0c0fd02c1477614891db815a1f2c4458772a3b3012404a51d78166475605a8352a3a706bc0fc51d189ce04a28e7c6cb0e4647368ac86eaa39709ec8b8515b803e00cc0eb4759913a1d64447c88f0e0d1f8e03f8160869b1b2c8ad434b869a03141a547578eae1f8a8dcd1b90fc91d560dc81bb0d711bbe26b883b0dde1d5444351c98a8616228e3c6cd0c661baa8e2c14b02cd470e36587d6a35b46b43f251c190fe1f5644987d4a37f06d401a51bd8da21c923fcc7590ff20d623efc89f0fbd46ee41a889310a11f5e37d87248ea71f5c1ac87530ff946e644f87d2a36f0af48bfc70722fe1f5a8dac6bb0ddd21d643a86a4a3671e9441bc883106d20fe41f889f0f4146c636a872e8f271d543c951af913e20fa8d6c89f10f946ae3d291a991061f5a8d3c281044546962aa866f078a116a8d1c66b0a9e107422d51a18b0e12ce440888310a512a625480b70965467e39a86f8a33b006c01883cea33706c411f8222a333141427e8106a32f03e4091459f873a167a8cac0f50245464e091802f03b9464644587caa31f1ce48c6c3170e35462e05b80c703314626409918790d21e2a8c2c3f30c17180430586b8a30702f40618034a3031c1c42e917f910622520dac1b3036a1ae28bec6f70a2945ee24780caa2f3154c23041a18aa611920cdc1a10166066a8bbc59922eb12042585173854a03140ce517181c2169e1ba82a48b3f020c24284228b2f169c2cf871a8b1f165c2c7871aa2df060c0cb81990e7a164438d516981060e5c8b4516d88fe45ae02d839507e545a6221847d0845459e44f888ea2cb06dc11151638d761bb42e7887f10b7224c42d51618aa61c6a8afc61b2299457629b851ea2b71bb4391915990fa455e44f889ca2ab1aec31f86f0a2a71aec8a8c6cf0ddd130e26084c30069453e37f82b3063a0c3a8a6c1b704fe0802375c6bb0dd5) (ReplayFast.packedGroup 6 0x4c7614a931d2636411298ec295263a4054992903ea653170401a532788a212b2992c17f01b642ac992835521c2067c2888306a64b05fc02b814101ea3da401d801b01b608140b9807704ce035403e84f909ea43a48768477015a47743b98225111602643ad806d07fa0fe4875845121cd4c7e3af887b0f9e0a5a98ec295263a40dc98f9004a64703d45d1531f835201e4133805702e60c2c10e87bf111a1dd498f8f4501ea05040c680d5015a41ac990c47709f2418a98fc26700f206a4185821d0f7e22343ba87c110f61ecc3af874902e603b406a8205007602b4912801500da119c2f5838707ba0fcc831531da6360a5291ac0d524694c6e0bf80570282006c976531988aa165a98bc1a900f21f043df887b111a1d243af87b30eea00540369225015a0f742f5846707e6409297fc0db00fa025c04a819722c219cc18b8256a5db036c03e8097012a06640cb86730e7a154c18b871b0d5219728b0c0db00fa025c04a8199032e19cc128873d22c14a5e02b817f028149de03b80e901ea05440b18f6ea4af03a407a8cdb245f3bb40b18f44a3b308643df888d0f9a4a5c1484cdb80f205cc1858cdb02a145be339845a8f3b05cc1639276852b0a543ce90c721fa40848728fe104ca081403b81a901aa05c48ec814320b23e1406d916ea3b303bc0b881a900ee09949178f8520b2036c8ec822524ad4a0e2ef83d0a45f03bc0b8922d81aa480491a516fa3b20e0c112913704321efc44687750f9a4bfc148931922691ede03b916e8f3b0a543db90b1215640447e38079061605cc077879d02ae40dc03c826701b6482c916838321a548b63df888d0fde1dd498d520b80f201f410e821b034e089491790788f3b0c2c03c82670f3a21a43e1821d0436068c0d38225241641e23c4c0ef02e60354185807904ce1e240ab90f121a640dc06d8382a1e3484409d85630f1a1fd419d478980f21e6c3ce887b10d21e243e192770436050c1129037249e3d8a3dbc29504e21edc1638fa51fa23f3403b817301aa0c2c0d4821d0f7e1f14446884d0eea1fbc3cf80ad08ce43c428b922d1fe23ecc0b980db03064a0c94bc355032d4a0e0c18271066e1c74976522d81aa02b423392ff1fde037c94e8fb2a1e301dc0ab80e901da3ca45d1c04902451ede13887b7202e40547d280d5040a01e40d4817723be479c80287b3028621ec79987c1249e089410c47b784e201dc0b987b7061606a410e87c10f7e21ec44687b30fde477c94b8ceb06aa0bfa3dbc17304e201f486e8fcd040a035481f91e701b643840a18f690092493c04b867307061edc878819b0b3a168c22d84e702590e0e0c1859503310a569418383174648b485890ab20223bfc1338079061603540b9822904361efc44687750f9a1fbc81b931b21a60a541aa9316852b099c14a531b81aa099c05692ff0ac6434419b931986aa4c3e2d1819aa45b0b1c9878fa497474a0c9169283070601dc0b98ba3216242ac7e38eff04ce0c2c07782292626086a5d1c17300ee09c45d190dd1fa20c2c0d480ef043a4c4e90787c0974709c403b8ba3061606a410e87c110f61ecc10291de974709c47e6820501aa40fc87090f12626060c2ca8ba3033d4c4e06a90e1207e43b498993190b4a1cc436a8302a63343b413892c908ce11b4875931581c612c2989c0d504e240fc98985a321d611b496450f181de09c40b9807706aa0dc498a90f121d94c56077827102e64c54138856325914c4e13892c90ac6156c68b531189ca04b2941d0c721fa40848728f1304ca01dc0d4820501aa08a491b821887074c4c1c1922da022405c76e901504e2081403a822924590e0e989928300ee05cc988817300ee09c41c190dd1fa20c2c0d480ef22df055c66dd27104390e0e138817300ee0e0c1aa820501aa4c2466d80ef23ce40fc0a183710f6e43c6878916f0e3a4c5619c920f0fe145be2ca818322de4c52878c4670916123c90690e90bea43c28b7ce7f04e21c548b78ba381c643ac27892c908d643a23dbcf69174614cc26684bf024d0e0e1c1820519b603bc3db903f262f16540cd53158b0648ae26285308f6f09c40b9807706161eda66dc27100ee3f3476a830b23be08a4915821a87070e0c66d8d0ca6274c4c80882c71f494c4e03b8173261e4c4685890ab1f8e3bfc133830b01de08a40ab821b24e349c43ce530f80ee09c41638fd11f9a3b5410280d5061606a4114923704394c3607184aca50740748889307250642ea3fac84d0fe94c261388173252e4c248ef528384e205cc03b90e11fb633ac18580ef0f6f477c0ab92830f6d4c2e385871906f94c263d9887b0fe133ae10290f699b714cc29786af0e161cc21c1ccdb0a5e0e0a66dc7150cba1acc299838399b633ac1918d0e86f70e0c386837aa60f42ec982c2c71fb520863fb88208f2f222c3cb530381ba0a92980c1af03b91de6056877910d2212c2b25249a492087297fc0d908da02b297ec77901594bee072847f01954be607292f78902032a97acb6701194bce576832716054bc613e82a48f0721a43c152ef87fa127a976c5950b054bae03c9210a5d320343ad52e7884a12b2972c38d0825483690680aca5c709ac8ef52e1901e2076446881ca5bf020413b80caa5bb02b43b9888b0eb601b400281e0a5b703840cc52d986ea065a953c5f5254d4b5e03592d5800e)) (q (ReplayFast.packedGroup 6 0x3d494d47cd843606a4132875f015a0b0c3e68edd045208643e0820524f7490c97147cd835209943e687c1248608140f647cd843a086418582291e251d7e10d80ad0ebe411416190dd035243f41369017061608743e0924303da080c845804b0f9a05fc97647cd82e64374185826d035208743e0921724163f423afc21b015a1d7c80a87cd207d49de1128878a443037c04a47cd84ca081406a87cd02fe43940b980771cfe0b0c5d18f6901da48840d290811cfe012c0bf9160a4e31bdc325525d82fe0354928806d0ec61f4492a819f06aa477c14852558b2a168c876846d21d549461ef921ca46312c498c84aca44339fc0bf8ba31ed200ec06a820504ca07b43d891e30ec61dec036874507b6487627c90e89747012497f47cda1ca05cc1618fcd23ce050c7b48ba3056e1b9c17d475f843602b43af9059040a1f323f7c21d242a1fba3e6c1a904ca0b0c97187b1242a087418590048edf1b9c179475f835201e413282c30f9a408410280d525c61ec48f19243242a1d8c10c8225249e3e14076803b246a1d1403681431fc21dbc3af88108edf0f6c3b747cd8586081406d81a904ca4b8c3d89215043a08641858225044e403402580948f134c4c10e42f981da336a178c2f10d620be210dc0ad0586404486390ab21620c2c13681730f123bfc938822901a2086c3e09215242e1f349058fc701ea4a6c83c820b0525482e077813a8f13431c85590b1015a0b0c81b90110f123f1c0bf81730616036c136819724160d543e187f3066943c60bd90f08eeb098c3ba520380ea48728e7c07525e91c9637d8724a30b016c8c251bd81b24bba8d3c2652551336e1368cda842f01e410b519381ae4b3a8b9c07b25c9457623d92b2913f09c4964489b88e6488244cc6fb2461225e03a927a869b1bec1a64895809e464a449c0e122e5223602d92fa911711ac95d488380ea4b0243dc6ff24a121e602781d690eb1bec8e7486f8df646f2436c04f0259148637e85208a3b1bf428e45d18d7a17422e9c6bd0ba5054603b8150811b01d4046421980f208620a9c07702a5055e03b8156811301d4044440f80f6103a0aac07702a9103603d840c882301ec208408b80ea022a15fc6c1057d0af636082bc85831b0416044d98d7e136226ec6bf09b9136e35f84da89af1afc26b42bb8d820aea10ec0790439104e03d84128e431bec390430f8dfe0c3a291c6fd0a45147e37e851e90d71bf48ae43158dfe0c52189c6ff06250c4637f83108de31aec37844d58d7e1352391c6fb0e45086e03c821a8bab1af42ea45cd8d7a17322e7c6bd0b9d21a6441887490bb220c42e4857912621e2411c89310451e8e44987a28e9321ec3a447ad90f61eb23c0c87b0f01206e44592a48e83222c3a048039116206a400c80310011fb640187ec8fbb200c3ee47a990061ea23cac8030f29215642b8854908b215c422483b90ae20ea412c85710491e9e42b87a6872721bc1c9486590de219240cc86f1031217e437885e8e9b227c3a647f78fee21b2427c7f7109d20c63fb883090171fdc405484d909a21aa425c86910951d164468744900f223440347ab911a1eaa383c89b0e0d224644c870690f322443834877912e1c1a438c8950e0d1a9643c86a4900b21dc352474d90e21a921c9c805072500563a680148e931d2400a47458e8a00523a0c7410029467e185817304da0cd28cdc0ef2405465e02c925ca2ef1b0492a51658102469a8afc6c3233d453602791968f8b02048cd47bf81c645da211c0830845027603e809c813301f404c45e38d8a178a3dec05922bd07e602c81f88403016410041fd80b207f20fdc05903f507fe02c81fe8447020411147b3810245921f9c05b07e5050602b8140812f01f404b409580fa025204dc07d0135178636285e08bd31b142f445e58d8a17922f3c6c50bcd13a636384e88df31b0c37c415b80fe056a0afc07f02bd0a5602c914c82171cdc38d40ad852a02b4863810b20b11dd63de82188edf13e4897410ba64a3e1481090fd21ca042c3afc17509ea44da085c03b040a035407681a900ee099427c84f5225e0c9489b40ad852a4c74056901721624374784807702e609c418581a9043a1f14426879f24ee4a5c82240ad8216401481b903f02e601dc1338057061606a492b821d02821f043df87c50166031c0c6887b111a21343af87750ede0354056820501aa01dc3d98039045201b49608425092a12b483447b39e3611dc3b9c4f91e2d042e08590152156081406a817300ee39fc9928f6902fe099c02b8141005e006c08080ff0f66069484090e109f213ec27a90e90d7243b4954847721de02b437b85d90ee60c1c0ed888b06aa08943e58290a3bf08940eb47b3840a03540b98077007603b413384f909ea43a4876832588ee02b40f087730eea222c446875b0e8a01b41ee801482174c940bf826700ae01e49958f3320223b7401d81a901aa081411482190f821efc3e2887b111a21343af87b30f9a1dbc91a91df052202240858325028200c498b532ba64a05fc133805702e60c2c938814104ce01e418581a9043a1efc44687750f8221ec3d9874902e600c40748cdb01aa0814056922508ce17ac9958163007600541f083f31e2d4cae2f584671d8e00e400a83e107e63e32938c0791dfe3d8c11480ed02c6086c9388150a64b05fc8f4c05723d1) (q (ReplayFast.packedGroup 6 0x60403b817102863da491e8f0300720d94875925510361d6c0368403080e0ff487390ef21d201441ca84e722fa0f3c1e9866f22f1495692a819aa62708141b280d1262621b47e65313807201a43ad878525751d7e808875f21550276056809d262e4112972c03303b900568c38014a463036c0cb522d88fe12aa8ecc0db24612e8e2ef82538dee193204ec0ad013a42ac73f82531ed240fc0c08ba284a740fc80a80ed04363f340b881432459086e1b280db0302086c0cf425184a6094438d50fd81be114c04b409da1fa081404e436786ce1c6a04ed1d901b60272950c395079d48760ef803307a1479640d877d0eb6205c8f2409d813a40128ecd0fd040a47628f2d2d500d94766056809d2626401287ec75f20213c7e40d92b89e370a243464e678b2612c2732c84d0cf11f3697283488ee71d7c102809c864b00940eb409d8ebe06a406a809d064a399c7764325813a1d7c0568325016a038c06a81a90f9a1dcc7338f0e8ee71dcc06a81a904c60d948f08e67030201e478c8ed502e20d3c1a482c325c6478c3bd846d08de399478d477383521dcc78f8f0e8ee7060406a81a904c60d9474c875b1e3e3b1c78c803b028601b476a83fd0ee53c7e06a8e67845249723e6c0d50352098c3e68e669e3b01a401c8f0e8f9b060406a826306ca3a643ad806900e21f3401c91e11daa3c6444a840705864a7c78e4e99835247fc734c1ed05860d223e6c0d5246a01a401c8ec6864b02743af80ad064a1f32733cf0f045200e48f24325830203540d48263064a3c3c0c081a900f20d948f0819f1daa16140b885a30b2a3c6478d846d0ef64bf48f1884b03da0b0c2b3871d069539963958f1e8f9b02b40c0809d0ebe06a41928ec70f9a0b0c97191e30ec648d4787814305b63b523e6c75f035202b40c08325013a4b04787432581aa098c03c822923b1027606a875f0352098c03c80ad0f9a02741928f45209a47847328fb3016a02cc06f817101de41a473391e11f6605c4131807906a60d241aa8e99254139963e6807904c61d7c0d480d5013a0c947328f449ccf0b0c95292e29ccb012406a81a904c6025411290fc864b03b401d81431f6613e427a906320d605d4192409d8f9a1d7c0568e65013a41323bac38920c502768f08fb3112a0b0c98c902f1cce02d405980d5013a089492887749ccf399c025809d012e04b412982510aaa487438d4e658f9a4c64817804b1cd2399406a875f0352098c03c80ad1e8a03b491a803b0eb61d748ff92470e821dfc0f69225043208742d782c30da60894186811d0292025440d80b50166037c1a992b3a0d23a66237846d20de1cac83547cd8ebe02b498b818101aa3a6495987cd212d4bbe0b891f508da16547cb411d823a4bbc08f531981aa098c1139202a62f036c989c18125ff0d940cb52fb8d860c0a97ac5a50e354bbe8bb84b90e9a1f4a976c72b069d49ee93d87c0a5cb0a24396421b85b6086a967c2c305fd4b261c483e4a5830d9417f409988aa026295ec6df0e594aee0b880ef026d096624680ca84ab096438b8254a56706a4131822721f949de335871aa4d31cac1448350a4bb098c87e4895a5c61e2c8cd475f8ebe40da379c5df07a50b7644a914d0246176407d86b905ba1bcc182525186aa0d223bac26300f20a443ba87cf000a490403452378bbe46961ca83d2813b01240968123012a027401780df234a077a90ec36706061cd41a55203834e00f48f2c219257a01a28efc66d04b543560449269043121b616d82fe8ebf02b43af886d042242ec86a919586ca49ba436ceff01a208a4131807910da3d8c0b1804101121dac3b3924100d2050c7e384f509f2434c864817508ee206a436c86d21754586071819890db3bfc8b0907906ca21b28b0c0d10452098c0d390fda46e0862740c7071cfb20041ac475f815a1d7c1059079030239e43e6c04b22c11d7e3af80ad0f9a42ea675c39b07321ae2566c17510351f3616181811cf20b6c5d18fc71ec603540a1803b00d247948cd475fa17602b41b280db0302067c10dc34906960a24090c7370dbe15bc39640ad815a086c3af8121202e437478490fd03520be47b7826d06160b0c0b9821d0f861fcc19a83550f82490c0f68ceb0406422c18487698db6013c8a6919505f50be60b182f8824304843e6903e835b034402182312405048610d8205015a086c3e690150ebe3c0c8ef90e5024243820d5c0e30955048601c80d102e601dc13281210f62478c91987630ef601b423381ab21024acc0458425092a4c3487541ab81a247fc3e582651599048616b82e3007203440b980771cfe099416181ed03e2068c00781ad0356069484092b302423da407a804f025212f435c876923ea48cc93b80888ed300e402b8769044a077c2db8035015e49723b4c03901a21da2090c03901a201dc73e8e8104ca48748fa881124661dfc3cc92410112022c0a8815300da08cc29d8871235220dc8bb8121096e0ec426a521d8072034473e8e8124a21d6c3ae879724661dfc0a881530112022c119853b10e2223c8d49177024212dc3a685f724394946928806ca567058c94d8f68a3bf43947e6820505860344132817301de479c0a18f6925520694840804f0346477c959835510d91da63b4808890db066c286886ca56703441618291241e1f3a954c1ed254b1ed48c3813aa537) (ReplayFast.packedGroup 6 0xa82199c0e501c202dc13d906d20d24acc237846b20de418c303868c861b0c3474f83329e2b1d6c236881a86670ccc8264e9f861a0ccc13d826b06d206043b9ce990eb63c72199c1a904d61dcc10c822504f60d8c997829f01663a641a4875b058601a444a80391da90c3618683329d1b498c84b4333866641321edc0570316032a199c3330eb609ac0d492470432089406e827b06c60a7a199c0dd04f64a64981836324be425a186c36904f64c0a171d0b1212d04be8ca826b0352027409790211e2e0f6c0b7817b02ee40148148fa501c23a343ad9247043a0864190832f0666089480e830d06ea0a7c5148a5b04fa0b8c3974e8d81c23b7401c929900d201ac8068209205640741ba917b17450f6e097809d232a3c5c1ed90049747409c2018ba3204527de43c802f02450f6e81089f7203a080c8068edd007209ac0d480e106ea3a341ed806b0eb6491c74f82189d1b0dd43b443dba03a038476e80391e663c5413581a900f20b1c07581350f0e1e348c3874523c64bf41c383db03e6119c746902493ef3b7401c826b03521dcc034821d0eb647fc971831d203a40141ba89f69e2f408406e8f17200a3fcc101900d251a40727f9d0a10eb64a647f950a184d606a48ff924725c60cbc10e4f17a0423c5c84ec2031fe7498c8064f17a03a09ac9658fa501ba3984135807924c640349019299044a1d6c04d881b061a3c5c813845508a60a9c1b7c36f0e353c5e235846d204a14148144f1589723e920a6c6df0e6e15bc398412fa32a027409780dd01c2053482c48058072100c21b806b02a349e4045414da62609ac0d4830b043a1f043e18773242e4814101879d02a104be8ca812f040609ac0d4809d029a201484e91111e2641641ba8ea31f0a1da6184876905fd3a8e0b190d51d3f08941534805813a46540978203029a09ac0d4830b043a1f043e19217240a1e74402815182a23ecc94d902e82a348bc0a880ed1e8920168ca826b03520c2c10e87c1242e1e743e187f3013a04bc101814d0d4a442c3cb817f032d1e5e1048ff324de3f6a352c3e1097212ee98b8f0e897305fc96c43e19daa0be4794414d829a0ebe931909c861b0ddc153414d84d606a4185821d0f82485c3ce814d061a0e4e931902e861b05fc93192d9212d05369318fbe825f465413581a900f20274984812f07c205cc9898e9f1d4612ec789803900d21d6c3ae91ff248e48cc3bf92e3244a087410c82c30da60c340a4814d04564c940458741213a3e1421283870b5e047c26784b9075e2014896839300a60f542f885df227112ee0b98ea31d3e4c4c13581a900f24ccc9278f8501da00ec034875b0eba47fc92387410efe4b8c912821d0b5e1b4c1868149023e12e43528757059d0f8604e9195261209ac0d4807907c21dcc10e86ff06160c3474f8f13007201a43ad875d23fe206c919877f25c6489416186d309763e14992905889771e5c25d477384d601e43e092152482490c8fa806900e24894233803f00720f7c2f58f1522d63c5a1f0c09d232a4c243b9826b26660f8482c509f8cd619721f0c07d00ae09ac0d4807902fe493c7c280ed007601a43ad91ff10361d04912846707c2032c897827d2276141423d91368ee709ac0d48079061608743e0921524c6490492191f5253201a4038922508ce00fc1ef85eb213e45ac85044bb81da058c3a081530116047c2d783e109760ebc3b9531785f23dea984c26b03524c247f0830b043a1f04920929900d23efc01c9336a61309ac98b91e7058e444416182ff06aa4cd47f09309260a0dd47d95337a4c63b5299ac26b23ce0b1c888837520b14cce112824924064272995d32b23e94cc62da85e0a65f062c13d836305b60d22996c1711f6539a613581a900f220449218e68a33706041b4827b04d606a41a482c323361e1c995c29f242a089410c531d86ea407298cc27d05454c5e0b981711fc14c4e0b99058a57f09ec936525d81c2441a92ac181032d47661378810a32b027481b80e121760dd40cb80c522e145ee2cc819ca2170d541ba919f05864c9498351098e721cba883c27b21ff0da4152504581ba411287bc18f069143762aa871aa1630da413d926482a30c2c0b98150a08b0a9415380c9049a476280bc36304f60a927e8c27b031e4be27b7c68d1e3716ec32e4f0987120f8a08ec66d04b9027604e811d21ed3a362f583f2823b027408e90e09d1733ac1e940ad891e02b2744c2ef05ce1ae23b9c39310091d7e144917a85bb16d432e411d813a1dcc80e40ad8e563c6a04ec0ad013a1d7c858904521ba405c03b8f0906ca033c01c811d1ede47847e8817101de0b740c081a904d6066c0cb85a30b2a02d405b910722123a64236875b1022078403687490bd60f741c383f321fd0b7674582030412422c885804f05b904760678365030201dc135811d02863f4416d84f509f2442487f817508ee4bf4425834b06921c7405a92be823b3a34744811d0412465488551a78bb21ae286ac039019e435208ec16301da00e406781a900ee09ac034875b0eba47fc92387410efe4b8c9128219043a1b4c2d7822b061a0472876c2ad061d43a68f08ec68ebf1d7c04e90e9202a3b740d4822901a2081492e50e98ebe099404e80ad00ee1dcc781903f01a20d94102931324aa3f3416d84f509f243b48748175234e4a7c877525586ca)))) (q (q (ReplayFast.packedGroup 6 0xcdc73c871d08ce03949898f971cc2158c0aa8f6f0cda19ac04d922e9d330d541f0931320b20c2c04c8769043a06343e187f3066e1e7473cc0ed0f6e158c835479d8f3a3e523b4c35500ae0c2c04c821d08ce1f0c3f9919f05860504014801b24ae0374065829b01290f867d981431e89092604f809d04920f84813931d1d310f8698e83e1257e40821f0d31d1cf203840628183205211b41f0817f1f490f8613581a900f205dc9954249813a01bc04f83e10ed2092474cc0e125223a623b4c26b03520da43b44249813a01bc04f83e101c2441c75180e104d606a403c8e79018a05bc0bf81831daa44d412491369dab09ac0d4830b013208743e09217174603bc163813a9d4709ac0d4876986ea1da48884e6f81c2493c024824f012e04b42aa86c71d3d0f8607083e10fde05fc7378ea186d2065a737c3e10fde05fc0709111032e12ee0d48e6f09750f861c983e09d33038491d4e8d9f0a3e5c7c6817308ee0262730cf851f323e5c0b9847b01310f86070910707c11fbe7308fda87c30f840d4911109760f8488880e11cde498c3f74e7981c2065a737c1a904d60c2c10e87c30fe605cc1aa833505864c6c9824e6182863dea1f0c0e106ea49541f0479d88da3e5a1f0c37501c209ac0d4879d07c23e147518f1287c30dd4070830b043a485473084b907c1398603c81431f2a4bbc0cd479d86ea03843ce92650fde3e140a184b91fc11fbe13581a9061605cc04c821d0f82490c3f7819702fe060c5d1cfef08da3fc23f7c143058e3d5c10192e28f3b038406281968ed30c2c3f7910a849311b4995409f813e40da097c3a1073e1ae204fce7900de027409780d7019e434477f809f1ec6493c024824f0491027e07081432176027c7e3412f825e42ea352c81707c504be04e812f21a20e4e1ba930e825f02740379011025e3d8c8e5837501c2431c1c9876920f10e4e0b981a7013211b40cb818321a504be0708143217612e47e340a380f209b48fc409980f209b4185924880df02748ca812f019a028c03780d7019e40fc8758f03202a0264931908081330e4c10181a521ca02647e690e1013f05fc1ba923a81330b1c3ce878b03d901be09780a1014603348ca809d01ae033c04f8e61200a409c76e806f1e6601249278099049343f412685971d3e066a037d09d00fa00ec124827b06d206044468e99204a1d6c03783f9204611441d7c5a30951092681082491f4a12e480e4249858e03ac971878b0269027e09780cf01ae028c0669195013a027c7768f1904920ebc7898f0f23c2466c76a43af83520c2c10e87c1242e490c3ce8ed5264a0b0c971820325363bda124c2491e260e4e1b4827b0ebd09260d4830b043a1f0490b879d0d49027e09780d7019a465404e809f04920ebc8838ba28493080c1c9924f0492425c73790a306ea41121d7c09f025e035c8ca80a3013a0ebc82c830b13e90ebe0d4924f044a093c12682190f82485c92192e305864c941d78e8d260e4442746c37503364bec2cb43afa26a1e747f7409f825e027404f80d7075e2e8e8348797a09a0f7613d83630ebd0ebe066910685c733ac1e7409f825e035c8ca81a9013e028c04e82e320b23d14834830b01da00ec10e87c12482490c3a49263070e40bc101806f244a0f742f587f920c50b8e8ca812f0146033404e82e304063a341d781a9061608743e092170f3a498c25c8fbe85c704bc06b809f014603348ca809d0f2e0b8c7bd80ed00762e8c8884e9f86f20dcc38d4ba383520c2c10e87c12482490c3a4806f244a0e1c1ee85eb0ff24472171c0cd09720b8a44ac1a906164c6c10e82c324f50b8e06680a301ae1e5c04f82e301da00ec44a83751d42411244ac1a9061608743e09241242e490c3a4806f0f3a48941c383dd0bd63f9c3fcc47f07e50b8e7c282e31e511e5e0d49135061608743e092170f3a3fbc25c91268133093c04c47738ff20872186d27b04390b8e1638894825f027409782e3061a4382199c4e707a50c361b192bf207d0b8e09790e1025e43948ca809d0666080c104908121de0c34171903f06ea0c248a682ff0db60bea186d08124c63c0c80a8f6901da058c3b9879d06191dce01c8787230e48cc3bf87610112022c08f806b044a0ec40ec85df21cd0cce80a90e502e609c4965830d9f9a0b8e81f80e1097104be8ca809d035209ac097827b05c60c3476e80390666080c104900d205640741b1875f174601ac3ad92471d3d1d7e07282a4866700e4034875b203a06a413592470432089413d836323de3a62186c2e304f60c34101900d203a0d8c932430d85c6407406e827b06c64994806827b04d64a3c90142e384f60b8c82680e121fd0b8e1b1830d02e20b8c997879685c70c340ba816f04f609ac1718333265a3bb4835803900d21d6c8ff92e3244a0b0c1a9872b20de17d4282906286670b8c199830d02de09ec13583690ee50b8e199830d1e3a0b8c06e807d02ea02a40b7827b04d64cb4835805707b61d7c7e8848b20de41a483185f507fa1d0c9124f1d82de09ec13592990eb63c7474c4333861a05c40b7827b04d60d8c74c875b253201a401c803b066643a476a433386c609ec9328fbf043640ba186c26b03520c3410483331fe603848264ff384f60a9478ec36920990cce199836304f601e43bd8f17a5163a7e74f821886670ccc80b4e9f844a) (ReplayFast.packedGroup 6 0xaf496cc7dd10794b3e25f8530a57f006401581d6a5671ce439852ab854a09522ffc5ff0d714aa60a589bc8deb0c5c03e8019010200ac8c786f504b94a6e43b885f0b994a462d986b8a51f006401581dca51b1d5c375499f813a267a93dc08300fe49be26285770a65499637f88569fff18ec49c4ee79ffe3cfc0b18ee6a4c71d5c16752038fba480a92fc07f1ff91d5e3ab888892cb020c040866512c9495e2588460a4ab0ab48db48998ab20cc444c52498aba147a923c08300fe48aa91dc029017205024b2c09d12c93c7678e88709fe73fcc26a522f8e320e12911c6bb0dd621fc42d88570d32173a901c8890dd547e613f81b703f547be13c919aa3c306f40df86b8a39701e4131877aa33706bc0fd519588e20e341f592e108251d060d28740a31303841ba829ea2f711d4911513b8bea0fa289cc07b08e6206a89bc211218144d6138817b102144be10181a5039d44b60c3815aa2230384885c1810195441e8b4852d09c6166c28a50ff81c243f60c180caa1df11fc25650eb84ee08e4874c1b10445439e82590f5221e060413d8369069143961ba836521f54386319862d1b9d227644e887ca1ab10ac2138ec2a18f431c18350d38f76454a863c181218d434632f866b0845431e288819ea163123439650ab81c6036c76447978f2e0fa2308c4f107421cb430883f2a1470d9496750a1807210ac045509d809e04a284bc61b04014206955849ea0f32154448506f81ae11a48f6506d81020a04065506b8b3e41a63358658a0bb0a140fc505981d603bc75950458bbe077281fc053006940de39b872c834f098c0d3822704310f5e24283d6a05f061c140834887ef14fc2c3885110a620d444084dd09ae0fdc34a86ea854f14341e742a1854e02d4150502ba3521ff2814cccf204f2e7431d8cc6a04b16b42e748a590aa2292811c73b0e35408636586ee825b03dc0ad4127825a006c093501d85061f1280ac0df095d0f5e1ce83f2879b0f3400f83d6a0230134225900d872e0f3a7f9c83b11213fc62ae85370b113fbe41a885b0b9a1a7c26a4fe7897e13a27f0c32306253efe2a786cb0b6a10742958fbf0cad3f6e1e284e89f9b1b9c2854fc78dce0bd27dfc6750ab21c821ccc6b30bc617840298399079d3ece1e285e69f4b10740aa4f998fd246a48c84f978ab214b27c2c8370fd13dbe2da86569ed3153c20e852a9ec71e9c4484f578aba1482799c07700f6398425b8f2990863c7641b84d69e331b2c8da4f1785020d3a789c88109ae1a548da4f039dee0af277fc5b90b6e00d273fc5431cfd3bde34b91b49ddb12fc2954edd898a14b2730c5391cc13b56930835882d704640b54eab86360d62751d23f0f413a86383869123693a6615683149d1b1eec8da4e7f80ee01d40b44e79910246d2730c4b70a45336e40a922923c6204400581ee974701ec23a881a913701f406d80ca912b006c0eb48798a9e14c2436c04d012d203e185833a8fdf013c0ee47c381c645ea3dbd233101d1e761f28797a5d201b23bac18301c64bda3b4c89b231204ea3a4c7850ecd1bd636281dc897700fc06a8211080a01b225cc5bb0cad0f8607e9296872715d4186c4c50a550b760c280fd02b5086e3398462831b05dc163813482ab13142a5856b0a55027e0698045086e023204ec66905b901be0ad815d020a14aa02ec09d00de0174855903f21c20dd40aa8209013d05560708155202a06340b880ef061a086c8e590e4843709c410d430d86ea39fc0d181a52102013c43c83092622092c12386f50e35086e16392a8831b03847b4814302ab12e47e6409fa4de43ba02ec06f013a027c0aa80cd00c2035c02e80cf031a41a4776904d200a09ac0d4821b061a4c8c7d9430d861a0f7482c430d84d606a418582c70619086e80283e11e8a086c9979058843703b403c830b19b6087408987c124c61eb43a4902f039e089404a804d09f21dd482e418d831a0e4c80e839304360924787433782fe09361b4819e849339bc9278049049e09340cd812d0d8e165a10dc3930fde05fc10d9111097648ea10dc17f1d41063678c91271d560dd40c68fef02863e54927824f049a066c2ce92f4831b409c135821b112a44d20aac249200a092404f806f013a05543cb809d00de027c124879d02aa06340c893130352416483593210131063619b931301ca09ac0d4905920d602643b4847b03190cde9899059061609ac0d48079066e3eca3cec249013a01bc04f815501ca158e2408e6685f3170c994418da5e241ba0aac2f902aa06342b191e12099158e996827b04d606a403c8563209a1dec1b18f16831b13d417c932d031a06a413580790ef64a2c10c822504f641341b182a08c2f184430b86b885f34c4c17c84f520b206a42b1809885f34c4c13581a900f24164185809905f22e8c19bc0ef058e1edc878906a85f306a482c931301320636834846b09e2418a0aac26b03520f848268155031a4cbc0d482f9018a1d7a17cd31320b2026423380e507c2015c19b82f91dda13d403e906b019611ec13e906e866f0f8427a84f91d1906360d4826b02aa41341f0886d07c24c4c82c8099066e06342b1d06908da41aa19bc46707c2015c19b82f920d23bb4237807d01ba41bc13e80ca866f0f8427a879c82ab41341f0835506c64c4c82c8e99061602643b4821d018a06343e192050fe6)) (q (ReplayFast.packedGroup 6 0x434e8c183f2a03b12341f950138b76197a806c60f23353e8e14292d29e03112c76dc397084538a6076816302a536be370872e96df09a4068881094eb1d540fc49cd8a32055a4e5c17b04ea4ac24e0c171241526f60bc877a874b131c1d286b8935b09ac0f9494b82ee04ea20ac54f082a0e4a3e3c2190f8e23fe3fb867691a30f2c02785e6908b3b54378442d8d9a0484216867f1af110b636689b516de053409082890d9a26d44e686cf11a20d1c4e586850196252c71488ff063615bc39b86970d2a1a4435d814b06221fa43f587ed106e211438385230cc2102c4de850d1c3210b44d68dfa937b1b3434a85510aa638642168dfa936b19fc09049ad894e16a444d9178885b10b426a494b829a0c6c2b786970a963b740a383110fce1fec2b781210d9a1b3c4da89ad129526d6755814c91ff053418d856f0d9a1b3c34b85350a1a26d476e814706221f9c3fd835911fd26e633f8960936b26d429c853d169d26d6703854716b126b64b188d091ff04840a688ff067e252e33f8dae91ff0484468c67f1a4122fe45f88d113ce045c5a548d18226046453a48bf943a2b8c08a8ca8916722cc4688119117d23b64a588ed022e23fa4a5c1150226252a4d5c05903f600ac06549a990fe216c2e6499f907e05a24cec6dd0e59266e25e89998dce1ae24aac66312a9263639e918c92cf1a8415f49658d2a1a5c97a49638dc20cfc9594961898a14ac1eb850a92ab0ecc31c85cc928716d404e901d0cad250620e84629243178c2f080532019243e29b855d0a39242e19383588427020c0408f1a80bb242c4bc805d11aa084c48749158d82267a46dd0b707f242e2109c31712ce24e44e681e70426236c32388f2842701f4040867104b609744ac828b0386084c8bb490f81060204487809d0c89243e48580bb005607e446a8967127227340f390c092172354315890b121e23cc49c89cd0c6a2742487c90b1272273431a86d913a1242e48786d71215243e31588d511e6242e4e889390c7e265a481c6d711e71cec37c48eb8ab2162a117c6bb0a863a3202ec979045e144402e48db817a02ec04180810d5a1b5c36a90d280bb01744e8489984623c02117c05d045e27423acc1c90ba908be48a88d5017202bc11781992552497a11ac02b03f108be39d88d5017602e4057924724f61c641a9819906fd08b683c858880bb259c91d88d51282017448a898d0d7602ec03e8081005601fc29e814b05661bfc8098edb1f4608bc38387ed06220b1c0fc900e80bb250411689150d761bfc041808100ba26ac2a3809d1382199438387dd121e255202ec94111aa08d448a808300fa020403f805d013a146c4d689990cca021c2a48edb029626a44a1852f113226d202ec94111aa08d448a85470a36017433089a10d76151c37f87070f52235403e807f010e3b6c0a588db02d90176041808100fe1974359853100b9146e0418081013a01f401680190cd64bda11ac941045a235447585530a9614d438a82b30d9e1aec37f805d0106020411a8903120e12dc32e85ab0eb1017615986ff0d9e1aec05d808300fa0204015807f0cba16ac2dd820100ba23cc33380870eb23b6c28d89bc91e724844cc8759096e266a475c5350e2a0acc36786bb0dfe020c04089ab11d6153c4dc84b7013a19744e085ab0cca1d62475c8d51216267404389ab010601f40168019010202744e083d5076e3c32461c83b09a908b64a088c311e623ac116490f839a45da11ac083010208d2475c8eb0d761bfc0418081120e14dc8a8887f10ae08d6332809d121d08b646a88f30d9e1aec37f807d0102240c29f88f1236a21fc3ea885722ee08d41168f0091872354461896512c223ac4b1814b0b0a02e4057807f260925964b28940a1a71a3432f49658d76150c37f89650cca434a4b2c083010202744e448c38a86250435d86ff260e230c36791b510fe215c33289c8925319d439148c392ca24a408a88c2a60f020c040809ca60b06647fe52fb90fe1f548c852f787a6118a967c2bd22ff1f7444491b49e5f01f4040825b04aa19c49474f2d90be1f62789c2ab02260af24a9c2ab0579236e46088eb11b6044c4a9434d8d760cc41a6499fa2fe45da46ac8d50609263647589bc92bb21fc4a7c7d522ed250e041807f0ada14ba494c53f0d762244438883b1e25248604180810cca267a46ac50f11a923ae041807f0a9a4b3a46ac0290032048c46088eb12ba23cc4a18961055a0af42a387db0f4e20ec46a84d70a8e02ec01581f9010601fc25a84b712c621e449448d591e6151c05c80af010606640b3814b02aa258a460c921129e230408c88d4929f0454089894e924322dc4788117120523ae041892111d6151c29c853f120e055448549218052006409180bb005607e491d80b9015e24842888198924325b449648eb924223aa4b6cf371e460b1c1028f3f06c63cea475c8eb11f722dc03388fa924326344b689209e4312dc26b496d918e019c4b6498d8052006409180bb005607e4057923b017201fc97b8f210a2206644c6814b1e592636497806713193c86159807f1182236c15e814b0fa63c84797923f058e0c4297bd2470052006409180b9015e152c2a78199056602ec01581f925ee0af43ed883b1253020c03e84dd1e6e3ad47a286f7085e3d2c1048928a5ef246c79b86f704123d2a97ac4d725df) (q (ReplayFast.packedGroup 6 0x1bdc7918f270b46033c01c807502f211dc02c864d0bbe3cec79580671e6e4d2c79a4f2b80b2000c7a6820b11713c9e7988f709e4703cc1bb41e980ae3cac2d18f2281e31d3c1fb898b08ee235c8bf805900ae0ffc79386f724f63cac7b28e5d1cb605e47a48ec908ae112c22c8f95071a0ddc7b8807b00bf099410280d507fe000c408805f245203c41f5800f03d248427a4d17f24f61bdc2128f311ee203cc7a4837791da0dbe1bb836e9e93138c8be4f31819e00e402c8f65002e009410282652696473c7ac82250bbe076a793c0c3016246823a7c3fd131512863a784a09317235c1fb805b13163d247c78f270b0a4c847a14f2780b6101c7c98f6d0dee015c793817908da035c02c8f611ef63cc440892430c9a177c7aa8203034a07b47a182c3058e0c0c1b28f829ef7145c02d8f6d00ae3c9c0bc846d01ae1de4058805b002e01d403d8ec51f1a112c04b4f6d80b2016c7b0826504e23db47c1836311d93cc6061805b00ea01ec7628f011f19262e93d8f4900b6168c7a148d791ae4d7498e48d7a6b6009c00b935d079e110c1fb80c301623dec25885a3267205544c588d70a323cc29aed35d26b54d7e2d1927aa6bb030c058850d09614d6e9ad8f491ef94d6e1fe805b1e923de29acc6b70d62142a9abc6eb23820af2001c0d5040a099440d91ed0eb6000c034535586ea1d7a912c1a903c141de1359224a0bf030c058905e9dfb4d4c06a805b00b241dc77e803d0462220c93c8068a6a70a2c1029334a59705dc9655351913a49629a7c553079d4d361189166a69709940d28231239e02341ef876b2693490c0f75347a406254a9a2c67f0e5d45fe01380170d8e1b141e9505f889e12b2790c0c101620a8a46ec5391e410fde46e8e6707ed3e7e8bf91909f37413c1fe904a9f23416c1fe905e9e93139c98e4e678a1a4c72498c6970579239e43f87d512a5237647383f787ee2372473c8e700b63e442ca8f4291cf030c05883fd07fe239c7ce8e671f3d239e1fb88e724f60fe41fe8f491f15237646e806712613d267a492a91eb13d2602c8f65040624c2473c3fd11ce3e6c2d18f4891cf164c2ca8f4687ef16141fb45f7902648a48c38811001204da2f9c5b30bc504c6326864b0b66179a079c0c10162193433882a281e309948fa877b24761d148f185f70be603c407981ed0e9a04c443e86eb11cd4d0e06180bf016212c40cc905e87ef0fdc313c023002e048a1fbc8e3018602c41fb862707fe46862588f9c924f1f54160462791c6030c058805b124d188e31386ad0c450fde47180c30162016c1fb892789623e3a1fbc8e307f249ec7c583f7124e22bc326493b817e02c40cf492780b23d9431588af078a177c7ac82031276249c378854123410fde1fc927b1f1601647b288af0de63d6410183f6a227444c20283f92245444e88983ff22354bde88f92af87f2445a379c027002e1bca495d2f525ed0fde49d83f712554aa62ef92a8a007400c0b18eea91c7100c1fe88af00b6238c99092af20b5238e47183fd017e02c40cc934180b6015c7d881431e854cf64d486f0a61f22ac40d4fdb897a15547ed52fb8d961c82953c41d0cad49a63a883eaa3870d940cf50558646470a81cc38d0819262e05f80230fc525f643f896b8faa0aea49ac1cb22ed248e97d86f0923b073433285d4915f40e448e89230dee22bc06080b100b601641fe90b9126a0a9495848af9196248c37b891d017e02c402c8057033e4ce408488af05e20c6c4b5897d1292257e3a99190915f02fc48e80b1033e248c37b903900b6016402b88af12be412c8198fad20a211ac16380d70266411c934905504e64a9a491c91d2072238c28780bf0162067c99e8023002e04a405f80b1033e262c4a4930f12454cfe29f85888f3b004c002879ca61f045c987533d80b6101c99dc3fd20cd457e36a915e8eb319943ac51f788063f8a48ec8e3123a1bdc28791f6a673015c99451f78046005c094805726424ca2098c133026247da95bc3fd0806444a3dbc7b701152476479891c92db19c48c748f38db60bf4479491d8e7640e44b6899107fa016c02c8057080e019c867891d1fd9264636c86f892db25b44af498f8ce21c6a4b6c05900ae008c00b86d90a1e23cc4c58923129204a408b898f1ece08447ae837512d9263e4a48923002e00940f38991256e263c0ee81cb04123d6a99bc11709b907ae94c875b03d6206a99ac05b00b241dc10590aea6673cb415d532da52a0a4a995c14311c540e602b88e30a1e4c8481c931d26533cf40a18faca073030c0589321096240e2952d2a503e540e637b9038a63b008c00b8128a073016c838906520724c72992c54f24ed4c8e0a18fdca64302fc0588198a63b0ffc491531b802e0094337867303bd4c5e3ea82bc9f0f0af4429d1a910a5247617e891d11721bdc011801702860b1c28781291e960d947c3531380b601641ff8209219523b606080b1054922ce47688b2a61f01647a582091e6d4c267b982091eb94c1696c9190a073016481c820920e14bde02c90ad041641d297ac2050406421296bc01307d54b4e10288b8a56f016c02c92b38b661892958c05b040a43d2954c017004a077293dc0c3016212c292fc76110260ff496b52478ca6195430f523b84ca07823a1c74303dd482e0d2918d84e607ba8c1c49d256e20aa8a8c809103d) (ReplayFast.packedGroup 6 0x1d062aa84e8849b093437846f3a656017a2d0c539096e1352126c87f0a7212dc126459b8e4245648da4495a0f216321eec5290fc50eb62cd85a086ef0b0c81740f38186030405886f70ebe03cc258864d0546166c362898c849b20d426a411f80be042408f9339004a015c1fe935f2645063606180b1264d047e08f80651171047e01283ff07fa016c02c811f031a4bdc85e912b25324aa484c418d80be047c01283f9018603040588059031a3a5c85b9299246a424c87982a30ebe092c258859b1319063602f803b023e01a40c6824d255224aa126d05f22fe030c06080b10ebe12b425882a3089a26320c6c02507fe4d7c829411f804a0ffc1fe80c30162016c3ad8803023e444c895818d0b4612ac2128443225211c41c6840e823f1d7408f824d075a017c01283fd00ae3f74075877f246600ec05f80270046005c24a83cf06ee133c7888e5d07b9125605f8023084a112c788808b02c60f760ad901e875b017c01283fd00ae3f740758059217a1d743ad803b004e005c893807b071a1d04733909921c61bcc2ef84e307a23c8c98d8460849b4d7c0c6c18d004a0ff482741ad81d604da0c6c0c3016212c402b85931f5a017c3ad878501d6414409ac179026d047e01283fd07f2445c08f85a32091047e01283f907fa49ec88b4025818602c402d811f031a009495b8134804b016c0c6811f018602c40129123080e04d694e911e804b017c02b805b031a3f640a180592172047c00b802526be447c06b81350eb64a648229094826b063402f805700b63f640a180eb023e4d7c88f80d7035a1654890817908da0eb418d8785026a0b0c873805b00b242e41028265261d06b60c6805b00be047c02b8fd902864d7c88f80d700b242e40d6912102f211b412690f51eaa099491a930f0eb509360c6805f00ae016c7ec814301d6047c9af911f01ae06b4890817908da0eb405f80b104990eb602b805b1fb2016485c82f1221e09c416388ad242506b602d818d023e4d7c88f855911c506361d6917f00be047c192805b00ae4d7c1ee86f725523d240c6814300c63fa47e78fbd092a3f7c0d687451da506b602b805b00b2050c7e2803b016201d411881ad02260e0c8978feb0f5a11b489a41ad834a09940d6845706aa1dac92181ed05860c0a3a2c0bf0162005c0cb8199012a025c2ce84591319125605f80b125fd115e1188088831b017c08f832500b60eb49af83dd25523d2437b803b00ae115c06b80690eb61e1424a92d31f9e03ac0c690e521f624ec3a285950586440c0bc8134892b016c9af83dd25521bdc192803b00b2015c7e290af01d6015c02d80591f8a035c4548f4900d21d6c3c28781218a099c0bb881b092a11a44678efd089643223c0c05700b601647e283650e8a24ec1618595026a05e4866474586ca0c0a22bc11f00b64d7c192805921964b4c88043dd864a016c02c83dd028603ac454845706ca24ec2ca8745080e432c8809143246a05e490047458286016c02c90cf228a44148a4826501ae48d40bc8f1488af0f7402d805908ae433c8a291052266099406b82052595115e02d8059080e4c4c86591012262099406a92ca87bb016c02b8fe9080e3fb21d6c11f00be4d7c995805b00ae47dc7f443ab8756100c2029144875744f4203913e864b0dd4476411f80be016c82583ad2086047c19283778162005c04b43259e42093c02d8e6306ee114c22b88b0823f016c02b8fb101d6016481a8109268200ec01380171dd601d40678f2b07ba1dac044808b044a1094192902d253206943ae87450efe0eac08f905b099e0f3a1eecf2b00b63bac06780571f6203ac02c903502124d0401d92410f02485c0349299023e0634104902d099e415c83386f307ba22c682d840320c90eb602f805b017e008c1d68f2700be016c084934100b240d491a87630fa2099410280d50162005c9518094875b016c02b8fb101d604249a08059206a48d43ad875d0f561dfc91980d50076047c2678f5920ca3d8482d83b1075a022c7338eeb207a4a04816874100f622c422390629ec3016c0138017079e1094228808b1dd53d6602c805b206a08140608027002e00942498403080e3e4483386f307a640b42e281a503a20894113822320793d5602d8059256242e27a4d35300b64cd410190889e6303ac8f54325802e0c92795c0bf00b6008c793c15b200516862d0871a9e4702c400b82410129399e03c81a90e8939760208163023d1d3e01380170aa24d3a1fbc6b309d103c628a8555097a13a202fc05f080a1d3c1fb85591cba399c2d1805b1e86412c07890669ccf49ec72ec05f080a100c3a783f70ab2016c88f8f8f01e2451272dc6e30a15262e118808c80bf1d3c02f805b0c4e3e2246bc5b30bc11d3e46b83fd07f2017c3a788d707f2017c2d18f411cce235e1fe83f900be4d0a3a7ce671f1503c6078927089c31594427878e81e3016c02b86e30a16138498e405f818602c401380171316017c1e784e701e20ff41ff8f9d054e12aa078c017004e017c46b86f7079e137c1fb855900b6015c28586e70609017e011801723a2262c3a780f100be0ffc7ce85a31e9507a640e840e80bf235c37b83f713161d3c07881e902f2154c23b917f00b23c8c7938f2b08a2112c7b28e5d1cb63dc47ca807b071a017a795cec90b463ad2793d17f08ee10942a981e902f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4db636087a50f5246a4383869d057940967969024a6d7150c0b35369839a072c5c253678226415a4b3d1a912cd16fe37285bf0d714d960e681cb17194d8e9b18e250a7a2d8a9b1c5370a862d6a659d36315c214f465953638a6e150c56f4fbf8d763efa9b0c6bb1d19161e24c8586a6bf14dc558535d963a14dc58f46ed8d761bb27dfd18110e21a5c7df535ba36a070c81e5353838e2f8a9a7c2ab20bd37ce6f98b430a822d8a6f9c5490a8637ca9a0d3410a82150c59e534b8a82150c58c53438a922aca9a0cded0a922d726fad3411bea15245b253418a82150c5a25339a67232642a48ae0a67315042a18adaa66b153425f8053009e13a2995c6c110ad4c9e0e692909c07380c29b853d1691380e7018543168d230e332885690c3230c430530f8a8e4c3a991c5390a8a379a990c5390a8a325a98ec84d10294c6e08b84d6a5a71f749695313876a1352987c5390a7e2d5297fc05307a54bde1db8feea5a71a5c15d52cb822e41e2958c0db01294aa62a39200a53304545125291838e2f52941d2ef09b94a0636d82fd05e549f629f8af8a4a716b4366925298bf1b3462f527b83962e02539c11314e5499e37d86cb2301497e37392909fe71afc7f9517da2fa454a92ac6d50e59468636691a0a46b0734412c2ab057510fe0438891104a10fa900c11920f147de8f58ddb166e15045a44ddb8a8615246ed51eb8a8a14fc2a38b3aa3a3012c04b51cd9b12152458d51bd864e3a02431c86110c61f7441d91bd057d47161458256a0f3259483c5057864e415a8dec6a309b546c60a38edca34318b4375518d8fb61f7441d87070d36136a8c1c6e10e613e3e7c784daa3031b04746517fa302173a8bec2ab12f945762d991498dc61ae28a1c47d096144fe36b862897cf18fc3198be6a27b40f48da513ba3821bc2899c639192144c631c8b32a25f031c1a851298dbe1ae2889c7e91cf31b2c73c5111862e3f72887c6bb0d7a3322884c31d1f913e9e39a8fa6a20b0c9c7e45103826217a2880c187069d43ee08482bca1eb0aac15f50f3822e0af2377c6cb0ddd439e93e91b48ddf045c37750e58da20c9c39150e38e721cb2868c6e30c51433e08c90c4a19b1b0492a50c9864649648d690eca18f20ec43050c5a322470492c50af8dba18a284bc14b15c505860c28160a0f346d47d0c87f0faa20d47d050638d46135a82fc97d0de1415e3a989529263215c438887f235224c437550458c8216cc82248d78c82235a822c6d70c3d410e08c811713dd40f6493887ea06b132435c502d8232045c4ef50238d6604f4083501f827a3fd626481069fdb036478f4feb86b649843754fdf803e07727eec6c320453f6625986f09fa73a648dc9176913b22748da4fcf864635d273ece7d1079239e47391529f933b548a94fc587923e060ea85e69eff3dd47c0871f1efd3f063f48fbfa3520af27dec6bb0d7e32ba7dcc17d01953ede3568fa29f6b1bec42b887f24b1252600b89489f6309dc1524faf90fe1baa7d6c6e30c953eae08c8faa91f3005c47c4fab89ba3ea696c82c09f4f1b543984fa38b6625827d0c4d71f1f1a8c15e4f8d8df61b2c7464f8b8f761bc27c4c6cb0d9e31927c1c0d72305184627b86109ef7014c9414f718cd63efa051c173014502660b9809880bf18b402f4f6f81ae497a5b7c07516dd3db606c82968ed305e43b4480f84da203a7b2c46f23791eae24987aa866f038419b4e5d81da39724c5c0431315250e38b8942939b05d44e649418a9e25024cdc6c713353d8623c913a9eb303948774f5784f644427aac5371ead20160698804842f09b410b4f4988e245ca799c17b22b9225e01c88968f03014c3c0440d88d2103222bc18908ad0f760c483dc823f037408f4f2b84fa45c228dc5530a35062e0c58fa29e4f0a1c84b4f23864e21ba790c5391e651f0e0c187c29107033c4414e978e723a5a78ac6691edd3bf639a91b08f6709fc3d94eeb8bea1d0a76bc07700f23a62769c64109e2187a768c1af03f13a5e19f8dae9ccf09e40ff4e63805e006c0ee4acb8dbe44224d6c1af03f924ee211809c925716d433485e291c7434432c48cf81aa1d0a45cc6b705ed1e761b290c68e871e743a1418f891e063c3958582916306a44d648ad8aee3b72454c7370e611eb629c85470a8a2ce23d5c3fd07551e0611c85df0eff06c40ed474f897e14b23a2c18902591bce29e91c48bbb16fc01a45a58d964734390440d8716109c20644598c0e407222bc4870a52160a192c66b0b82106c32b41d183a20c9455e81cb15950c960e381c915c507465508ab5039a2a8a0e7c6e30c3d063613c81fa823f08ec026809481e706644c681968187198c2e6405f8d9a16b44d486ea804b17d48c640178de6009400b80c3016212c41fe8057017e02c40cc8fb4802f1bcc08f802500be005c2c985a301e6015c05f80231f6e05d40ad8fa081e70ffc1fc803b0b26168c02b80591f5e3ea47dc8fb7031a03cc23b8ed11f5601d4067820504ca47d440d92330f561d6c03492a91f4e069411884570226073a013c76b0f5a074200bc0250de61d1402b811f00be00ec1fe83ff1fea3ed437b805700b23f243a7917f004e005c95485a51f82080c0d283251fa60354132877f0bba0f44321842508b217ac76b81ef24ce262a3bfc0bf01621c6c1b881968e8b015c1fc83fd1fc9) (ReplayFast.packedGroup 6 0x476c7b654b580620f429f9c03300624fca8eec07904c6089c8ee54b384c60a5aa58c80b0ee152be2d986410bc552b60db827f03f1523e006801303c14c7698e867685a319a4a474015802a0b42a55c41d10f152a62a5856d0a59529e14381fea94b151c9b0496b8a9a22b22eec96b0d2617724b5c96b0dd54cb606a932d00d9528e234849ea943014c0ef549f8a8608b2911c6bd24461a4c348917e85a30b341688177026d52762438422909315940a987991091526e33a88749f6b1aec2a48fb4a7cf014ca105015888e405287cd3e721f1233e13288ce9d3f06640cb85531d3d52660be815aa3e706048f94919810201f412a8918a92f183c8b5549582f206b2a49c471071a0f8a0dfc223037e195a1eec0fd07b90db61b683610e3552460bc813aa91f16d432c547da8fa1fea3a7c54d0e9d4e669cc8588a91b0c6c9cc548b81aa01b2a44c53f20f1521e156937aa90b46ac0b35483863a51e2a40c54110ad51fe2058656a8fb1f9ca3c547b8232254aa3cc2ad062151de8d68310a8eb0acc1665473828e21ea8a0c3f92281496e92d91c6a8e313142bb850aa8df151c26e543f8faa1bfc156874d10ae14d487d530f8c36501a7b7c46b1edd3db61348f6c901f05cc4074ddb8a8e376a701d30f1c053f163398fc49f6719bc7d9498b81a2262a4a0c66b128150e62a59438a44f19c4a1f510f8df641fa769c6c1221d117e36b8ed288bb117c38a845c83e317d48bd922703e151b6201803f00d5230e35e88c2a8d70a7414d80caa8d314ec438468b8dba1a2c397546782324642a32c6f328c746ac8c854619daa1baaa2fc2ad28bb044c967545b8a7a12dc08a91b389ae46cc379545984fa43faa2bc3430682032a815d02b283151562ae886ea8a719643d98628a8a301f40418462a89f01fc0418530a89b0f5c3fc845aa89704f417b5449a812504aa23c2ad06461d4aa22c6af0d62041aa21c5b707861782a20c6b50d5a0bd230cc6190d71289e1918a269b6f36dc29f85451b7150fe2dc81d30bc550f610190b4a8774ebc2c153a98dce4ea2a1cc56b1db94c869908ca50a763252a1bc2ad2865436e37f8c76a0ff1bf437f8d66a06b0f0c26084e899af50ac66b493d8dc640d244cd0db113241fa45ec8bd1232019c49e542181065082a1ac32706463012a19c32306212ec65d88545176550c629f858ca85f0c24179542d863a3192a15d409133313144cc542984ee09f432c542784ee088a9d7c0b3275d50462da85e32822509602985e0a76b1ad40d993b4a847061407e8140912b00bc44a5421872e00d2a0fc6bb1f690e8e1d184228ea71d4c15d4fbd8d823ef2942c26d2509507614281faa50b0c2c942541b89160fcaa0cc32306b1500e2108f14a4c71b2c9318f18a7eb1b94a0486b8a7df4fbca0144958a82125297ad3f525ea41d2a0bc1c722ed505627584f30369504e3739034a82316d432e927f0bc5502615a9408817f016406080bea81f0b5c35c540d89f613bc35c53f584164fd2a05c4830955502615b8034a80f0a1c0fd47238d961c8a2cdc6cb0b3550162a09400a80734d41988cf0a80312642c650f9a1f2081486053ff8dce132415b86b8a7fb15642d253fb9aba45dc65853f986460c3a9fbc31d14994fd697a90aca7e70ae4675412980a204a29f8cd2d066233a29f7c3270646338a9f6c13f1f994fae07c80fb0d714fa605b80c7033d4f9e108820921594f9626383a6a7c7257492c4191827e064204cc1a9013102fe02b80bf069e0bc29f0cc9f093232429efc63b17153f9637186209fc73f941fe8fe2a7bb1b2c3678d24a7b718b46665371839a4dc29ecc30905e14f5e31c863b17854f563658e2ca7a718ec5df527b839a49ea999c3b30c7a1d62252c4a7094a032a942c0ed2509177699985ce8b7b1b8c35c85bd0bb94f461df84e8a43b014c90e489d8d9622729e4c6bd0cca4f229e7c0d9093d073e35a81cea79b4bdc43f44918d1212429e5c57f0e594f260e68e8ca78f03641349166a74f4e9c3e953c5876e0ed46dd50f3855643ca831c11710e246dc41b9062a78707244f953c183962e2a9dfc50f1b294ef61ac902ba0560af29ddc1e70bf5096602d8258991b143c64653b9850e29d29dbc2ab27454ed62f0805303ad1c8e8da91590e453b4e2d98ed2a7670a0c56553b18dba1cba9d7c0c7095d4eb626391289327005c4c94f8d8d763e329d5c4b522914ea626386b8a74f46bc28f53a5893237029d1c11725df4bbc46e4495893212529d0c3a90b414e7e24988eaa73b045c46e45e58b6617929cdc51f273315643985397896e21aa92fc01d00660f3a6dfc6c524bd36de6db85411b7d3a3675087dd05761a7434b8e8ca49312dc92453838d824e0a9cacbe50c7e372a9c9c5a1196d4e4615586cf0599384671284b71c21495e03e8083015e02f492b48cb802e232a9c7c53f09b94e36243848924a93eb67d686b8a7172e7431f8c90a71318d46664f8b8d763e2a9c3c4bd225141be03d906ea36f1b048db538586361cc2750c8891d414e0e378888120be1a74438538188c64dfe06f84b0a6fb1c24397537b8d964b3a87dc4b50d4643ea9bcc1c705754dde0848fdaa1f743ec2745375838e20928c0c6cf23014dce9b6816ca4ab1cd492a4fbf9f7e1a4434e92cea6e349644b5d16310fe1a844b553338d2e4cca9b7d03d0de1)) (q (ReplayFast.packedGroup 6 0x30ca7e7c4bd2a1930967e78dac982f13dc27686b8980f41cc6038c1706623092839d435182a0c7460f450389fa140c3aa4a37944e4fdc52d4a27944e28da815c44906dd404e6cb8b270232322253ecef314f9402e28486b8940f50247e349d793ae281c56281171579281e089811517f5275e50389d70232280a7ffd4d91e793e567ff8f95085e3b227ffc437084e3b1a7fdc6c526013fde2138fbb03d220a27ddc42729453d760e589d49e3f09b478f4f39a3f247bc12e4f2986123f1a514d1ed0bee00441f149e993d22d3408b8ae4944f289c5144ef3a0864a645754ee3a76a076276fc4b71e52147247ad30911ea08147b34d0b8206056a4e8d07320f527266858d5d063a366249cc3d300665282497c01d00660f4a496c5470a92377a48dc4bd229123ee08c9506833b19bc0ce48f1896e045426b48bda2a646b48a748bb82263efa0cec555078a5142010d30700422722092c2ad274500867ff89d1004200b401480190056434c28780190052049447d80af11e21b5c05d807d010200ac31588c1033a22ec37c87090e1a0a94a9c88bc917723ec05780bb054a23ec17f88f1003200a409288c1033a0084041807d010200ac03f88bd03ae07748a8922b09da36fc15482d5117623d610482111eb922f603e808104aa22f447a9536833b02e4057819d01023ce247dc62b11e6235448148bb923622ec49693a3125d23d611582291e9d23c628889d0918f0cfc0a644418106020480943e5810e11021d5c5431d0108d6156902a80e718ac1ff83aa804302ec05789d12a76231c01082a51e5d008649c80212a7602bc05d829f041e0844041807d00e60064040802b00fe075c11a90852116402c8448ef320fa07ec16f82d908e20e341ff80cf0bd63eec84383e502e209b43a848c79272083c10880210db654ec05d80af00320204015807f0c561c3437c88c711e20a7c0eb8235201641f416c830b210d23c610880b9015e01f4014801900fe048c0cb88f5048e23ec4788f3b1dc6058c7fd48fb842223ec00c8029024601f403f900307fe23340898f3a91eb02e40578197003200a4091820f00fa01fc47a88f1128b3b7c7fb81631e6923d610788fb003200a4091807d00fe400c1ff88cd02263cd2463c717041e084405c80af00520064a9e8945118e048c0cb88f502263cec1238f34aa7b02ec0158235042607ea010c0212a760bfa11ac0bb015e0064015829f03ae41ca010c021017202f405780bb046a54ec31580bb015e0a9487c8938aa7718ac47988d512060172839c2090422083c8394ee182c63b82a9cc25b03ad400e8018f42aa6f01f40408ebb1d6e089c75e5535a47e51e2a7ec6dd0b7653f2a99c4c50a6554c60198031057154be33785e087ef15541e283f71f6554b6a968b0d0a7e2c22a96c5430a8e355243cc031099621e48ed852a9b27364c2a18b1aaa571c14a7cc63b29f14d769ae853d0a722c229aecb0b0a8e354a6afd35d1abe150c585535d8a7a14dc5864d9ba6ba150c29e8d9aaa5315042a48b0c9f0319c41e58f80aa4f097406e80968b7316e40e98fb2a57b15dc95e410d8562043415e55258a86215aa91c32328fa5062a90d5211d593aa61fe84031d5146965078a2f0232276a754d1a51d5154861fe8ea895772db40e58abaa6d32e6c65e81c917f94b9602992e507a54d4e9b493531879547e35082baaa3b1b14361864ca5d34ba4a49551b888e037c23e84ac8f771eec8d054ff8cca53fa8d2cea700a64692a8cc09104bd545e228886c8f6f034ca49842b0f6d5456919808aa8db035ca36551383624f9a1eac02d07a951863679460a34b1b1436391a4aa232d4408b8ae887ab1c4436286c70e1e0064041846107a93db606c8f6caa1f1b9417d550da03a142a7f2c64d1fc9542e33685bb0cb154260e593e2a7771b4c9dd51c58b7619fc32c4357863a453c1ab82152389541e2a391b6aa0b0a1453a550390f254063a2852aa9ff07342ee4fef9fde3ebaa7dc6b90c521d54a7d54fd8cfe187aa7dc28505ca07e2a7cc1cb0bb953de338915aa9eb19fc74b54f38ce2178a22fc45f24a95126a248034a8b3123ca2c54f18dbe160439854ef86621b3c31a90b30eae4962a3ac6dd0cfe1882859c1e728e941ee83d82050406423283dd07b041642ca157c2af05791fbe0d787eea97b52f41058290a6e31b2c3329370a9db12fca5554eb8d8e153438d54e9a4aa3f4477e54e78aba4bea8a8c7150e32096a60dc38b081e45441dd4bf798362fdc0e58b7ca9cb0cc4159830ea9b3536477254e38cde17a207dc0f701f614b2775c4791dd553861ba92f0a9bf033c03654dd8e72515c39854db8766030a800c6bf0a8e215a774d00102c63ba2a6cc1631ff95346a6994d0a9af058c80454d1a9a22fc25cfcbeb173e07345c654d5838e072466454d3a9a653545f44c0fa9ae31740e38c0ea9af072c0e48bf4a9ab18b45f754d38c6a18ec71e54d19c7e18c472154cf8c7a38fa013c0430462009c4c54235846a032aa5ec03d297953360ff81fb05c21d52a65c53b16b1054e9f5812281df03bc0a954c9a3c2088aa63c18700dd53167ce83fd1f25530e2ef94a0a52b47848b24291a52a0a42a60c6e90c9952fe30186b8a97b082c03454bb807201aaa5cc0b3018e12b2a5ac15b003652d2a5bc2b30621476e0c4815aa37346e41884f6d84d2) (q (ReplayFast.packedGroup 6 0x7ce07e8eb30c323ae4011802900ca3b3c0f980cd01ae032c764847f090211f47628ecb1d8e14648bd93551e6507ce76780fd1d6605cc30c8eb900ee47cc7258e4f2aea18743bd881123c648a427c8ec50bea3d841f5801307220e3c0f081f305920b1475f874d10fa0ffc03386eb1d9a1bdc54c55758dc6040407f8e4d0b761ae230ec0ff01fa11ec23c8ecb23323b1230cd5370c31185630a861d0d7155ce72686131d9e11e42f580770dc61ae43018ecd07fe434c3a55571a1563ad2a09c02f03f547ce8f9957120b20adc726827504da3b3c75d8651282555c68f982610c3300bc0fc46138c2618628f9ceb904ca3af4032802904c247cc1388ec10046032c1358ebb04e63b3c0178e4d22ca194414e93ff069147ce75c82651d7a09c476082612ae247cc75a557184e61a14767556b8e52194435c548b8e5a1ab432b4307a4aa0c1a980c6531d754b760bd90d305b63b0295ac5ef04e608240f787b910621fdc980527188de09d4408419f9d8205ec7658eb501c23b040bb8eb102e63acc07e8eb500ca0dd40cf856b0fc54936102948aa31309f492650d58bd60fa2137c26f04313ce62f590d51d7209e473382a505460c5c79c86710c8a0bf475f50d58bea3b3c795cebf1e563ad22fbc5f707c504768f188b080cb019495a8ec92ad63b140638403080e3b0c766916b0c0e0472032d2b51d92019423691888cf713c4762406580ca3ad22d3d2711d7d019695a8ec901ae169c0328eb902de05f40c08eb31d8201dc13892dd040a3afc33d8ebd1e563b3a2d3c5eb2ad63b1495a8ec900ca3ae40b780c70b4e0fcc1eb8387072a3b1c761807b21aa00fc4088777101208241dd8ebf1d9a171412945a780ca169c75c521380f201ec9098ebaaadf00fc761556baad655c2ab6c3f51e1155ae75a92b51d9211ac0328eb902fa06047598ec101ae227aaa1d29d1d69541e75f9171a2e23ad295ad2b51d69169e13885a6a9c313e4758530f888612b22d3c5a71d81484e3298ec6a31355b476545a783023ad2032c5a700c94166a518ec08a0706e430781fa80cb019408ec67b1d9d019675880c500ca07e41618eb51d7e05f40c181811d6641647658ec1023a5242032c1af036e3aec03280b31d6a05f40c08eb31d823afc18594e104ab3aec75b8ebd04aa089c5be411d8f0e1e3c90a8817023a068c0d781b71d6e3aec10b8225044e462475e411d83f64c3c2f586091d8a3b3423b83ff07d101960328eb1018a19ec7678ebf023a0b7c7684065818a55bc16180650cf6019c7678eb5023a05f40c181af23364164765930f0bd63b14a4884772ad501960b780c500ca466c0fd91f903fe3adc08e8ebb0586082caa18ecf00f209bc75e8eb12a0e1d7c7648eb50a06035c0be90592425019603295719d62169e0bf8eb480cb169c76686091d9e183c762847900ca55be05980c503f206bc75b820b1d7a0a94a83cebf04163af409cc3751d6901967628ecf0bd605bc16181390f1e205c1f483eb00ca0034008921304ea09bca838ec08b4f02cc06282111d7e3af42d38eb4aadb060c75a411d9d6e083c1058ecd023a3af2ab5c78f102e0fa29aac84b102519ee75a93f7018a05fc0be81811d623acc760867b1d7e3ae444f80d501ae3af49aa8ec8901f13e4762467b9d6a3afc05980c50cf60354ab5467b83023b0413a81831d961c7c23d817d1d6601dc0b780c525fa1df43f987f70cf617ac0ff91f90586203c75d556b8b4e3af208ec0b3018a182498c82a523f20c5c08e5569801a3aec1f585eb23f1559ea5680791d7508e611c82a2aacb0b0c0fc530184e60824233848b08fe121433d8ecb1d923b1c20380d726021584251556381ae1ddaab0d54d1d79557e010955f1d825584a83d5071d75557e13382752abd5586131826f2abf3af476780e509064b42aaec4690716103aaadc4052ab30fcc1ca8ec2aaaf3b3c23780d90bd6098427c8eb102ee4a9475c827f1d76472c426867b0e3e23fa952c177058e002440892112486003c0f940098012002c9525555850a514475c555380f206a4102923aaaa3098413c827b1d723b040d482c703e61e2c4e0554f9d9e032405a846f08f211ec7648ec51d960fbc2dd88e30ad612c2175ceb105d63b02149c263044e0a4aaa6c0e11d69140e726846b08da3b142818ecaa97b0504758525184c6089c92894bc87c305e40ba8eb11d660f8475a554b901a528c3de82951d8a17ac30483e907fe3b32aa4cebf240e3adaaa3c3fd0b263b22aa2c07904da2042aa1c2031d7e0b7c75c503f99d640faaa0cebd0416036413491f90526089c75d553fa1560ff4105803d2a7506ee1b18ebe837339340dd81b9182d54f61ba8ebeaa77035c036553981b2128a433d4511d7206bc06c88672452213423c950d0bd647e48cd8ebb050a472c76081771d6207f4a9bc2df1d7d54361fe847907d11f1e13787c6aa0f52b4a51c2d91d7d489603c9224a94340bc759545181b209cc102943587fa3baa9fbc47908f63b1447fc4f11d95081e2f7820704ca4c7400581ef11fe1ee298ec26503c2459c0d181a9044a459475d53099d621414765530180f611a496e43fb84d217b41fd846b263a0fa294cc84d0ced454691483e8a1a73ad494b908b81fa42267598175210f13d4765507d8bea0e2423c83eaa0f73e64a3c45ff8c0a17fa839c6650cc6) (ReplayFast.packedGroup 6 0x185e7e880e51d824b441638eb88c1b132416180251d6200bc06480b704023ae41638ec11d7e1e7475a44c9804a3ac48f980e90992119c245848508fe3b2c7638ec902f201ec06b9210899313247648eb521564a72264c8ff01ae00c41f985eb0992009475891f301d239340bc846d242201dc0048eb31d72040c30a45ffa92e3b32283c50700d91426102924d0a0f00140f6441382f223fa12ac78b1161085eaa680ca820300a403281011d7a085c75c825507235534968438b84f20cd6017956484ab040475e82171d7209e40128eb102ee01e48f9802f08ce122c24692fd0ef63b2c76787f3109a272c38f82c30cfa17ac1004217804a3ac416381a902ee47cc074878882030094758817700f247cc07482171d8e040475c82c7241e1fc4408833508d211cc1aa8eb51d921f0c765410182023acc0828103004a3ac40bb802f1c9a185412a80c908ce122c246820123963b2c76782c30fea272a12ace4d02023acc08181050c2a0e2a10bc1011d66041408180311c9a121410b8eb90c2a0fca10bc0251d6205dc8f980e903520b1c90787c10fe249d419a828f25c61ed48c3894a820303a40128eb102ee085c0ab91f30a2e040475c82c703521dcc4e0410180f247cc0128eb102ee08540a3825525fa461c8e5884d005e0404767839107bf17ac33b4391804a3ac40bb82efa3e603a4017921105b70b0c0fe4101850e186c0804255804a00bc12a8f2705930adc7fa42559d9e11ec23a8ecb1d8e41ac35a9198842f00947588177042a01e48f980310f36481490b92fd08ce026475c821707e60a1caa7421788ce00947588023005200bc03280cb0202186c767846f2ae1040610082c3138102663cf87f525161e6c92181a9058e085c0f6828f233d00968f980e91c9a03f407f81011d6601dc04c908b004a3b3c13e828905063af47608ebb01aa0c2c12a8ec50a0a3b2c1c88ec7139a11cc3a342558132009476782871d720b241418ebb035247cc00d827d1d7a08140f785f11d9a03f475982891d820c2c06a80ff211601dc08080e9005e393412a82db02ae1e7c902928b25fa085c23b82251d96076c28391a685b702640128ecf050e3ae413e8ebd040a0a0c75d82c9035247cc0f780d5211603f475980770a2e0b6c3ae91f508e211ac1ef8ec71d9249348b4956e85b702640128ecf051203f41418eb31d823aec185828705b50b2604c80251d9e0a1c75c80fd1d660a2476082831d760c2c0d491f30a110096845809901fa3acc03b810101fe47cc72682c91d7a09dc13c8ebb1d720bbc3d880250bd641dc75f82091d9a104c3058ec48827019423c91f501ae0e3e7648eb500c30dd491e402585de1ec404c82c91d7a09e475c80fd1d6609ec76082771d760c2c0d4908b00ee47cc30e91f5071e3b142fa802500c2291a1c7c09901920e2e01883f285df03f4759809905923af413d8ec104ee3aec185827905b73ae40d491f3071d0b2608080ff005e39341648eb905b63b1430a813d03f90b6e1648eb901aa00bc07f810105b63afc07e8eb301fe04048f9802f05be55cc0fe42db9c9a08447668ebf05be07f430694be8593081406a84f51d9611ec84580fd1d6601dc8f9881124521dec8f184f91d8a17d40f9d2d70049026640780991d9e0b24014802300ca07cc06586191d7247cc75a80cd286a42aa04cc2ef03e61a34726806501fe040404c8ec105b63b1c17785eb0c2e0e2c76242db8c9e0b6c35c438b859200a4011806503e6032c06680991d82186475c80fd1d6647cc238908700ee05d4961920c85df00a4011806503e6032c06680991d8203f47598077020203fc8f98e4d0e3a1ca439586b91d9605d43278ec708e6146497e884b0ad10b2604c8ec10c320b2475c42db8e520bbc1a942c9840a3afc9978ebc83e707cc04c8ec100ca035c76480d51d7a3ad41b4923c83e7026476081f31d7e0b6c86941f388ce02dc04c8ec10c323ae407e8eb300ee47cc3bd88110efa478c914882103e63b3c164848508fa3b1476485f51116004c01282051d7a06ec15242c981fa3acc03b91f308ce186475c877d104207cc7638ecf08ce01dc8f9877d10421dec4268f1505921464765848b1d8a17d433b42c988ce00c400d841308220e2c21283d11d8507ce233848d091e12247628ecb05923b1a04cc0fd1d6601dc8f9817303e60b1404c8467091a123c244877d1d8a3b2c7638821059314648b9409983e603f475986191d72040407f8e4d013217ac2ff8ecd041219441648eba8ca347cc0d4830b20ee14263d8838fa42a0872164c651229102660f982c9058a03f475986191d7203fc080838f1c9a141c35c865101310b260f982c501fa3acc03b91f302e6186475c80ff02020e3c3be8821059248140748e4d1d962a647638519139a0c2c75d86510d72104c1c685091d892a6675986530133026475d438f9c9a0e3c765847708e63b1476383918c9e402a1c7ce4d0a0a3b141c884711d8d0b260f982c501fa3acc0b98077020203fc8f9803125fa0e3c76582c908d6141476242c9806203fc08081f301fa3acc0b9807723e6186475c82c525fa00a4011806508ce0e3c76587b51c9a3b2497c8ebd040a0b2476284711d8e0e442f5907726010e46346864f0e4e1ae2164ce4d05910e3e72684771d8a0b2630b901c858b008c0148065019a035c06584831d91)))) (q (q (ReplayFast.packedGroup 6 0x18475f413b837207ea08ec66d04bd0406406949281331f8c759402581ca4622011ce4d02023b1404c8eb302060414011847908ee11c42358ecf1d963b1c764864f0d721c9c2c984568047008c014806502ae3b2c08e813b1d9e123c06595711d6a040476281fd1d720ff4014802302763b3c0ab8ecb28b23af410b88cf0bd6009475891f3023a063490991e502ee02b4760421782763b3c0fe8eb902ae3b2c01180291d6a51641028ebc82773ad408e81571d9604ec75e80251d6207f475c818d23e6040476285f5058904ee0808ec503fa3ae40ab8ecb023a008c0148eb50eea5144764411d83fa3ae40808ec5004a3ac48f98217023a095476785f5254a3b0413d82811d7a3aec102955520ee3b243dc881722f641f476391691d85047606481fd1d72055c76581011d8a009475880e90142035c06a8ec91d7a185c13e827702763b3c75d878d0bea047212ac1fd1d72009475891f301d20a241418ec11d7605dc16392ea842f07f475c81571d96026475980251d6247cc07485291d8e01ec10b82551d9e0a247608177258d095604c8eb302ae3b2c2948ec70a2e07f475c81011d8a17d48ca42178192055c76580251d6203a405080d701aa3b2475e861702761e1c40e82da83fb09542f580251d6207f413c8ebd01aa47cc13f8ebb00f20a147608177102248a404c8eb3020a040c0808ec51c9a0fa437183ff042d0b6e04c8eb302023b1428b85291e923b1a12ac1fd04f23af406a80251d620a14760817704fe3aec03c82ee83fb07f40808ec5004a3ac4074802f07fa504c2f583e91026461c0fc82c31296416210bc6b90c063b320fec1571d96008c0148ec90eea3ad20c6c0230052019406680d7019612047644157805e055c75c81fd050a55940ab8eb903fa0a140128eb102f2040476280991d66041408191f301d200bc72694910f1e205c0c6921100f201ec0068ebb1d8e0fac2f582010caa0bb435c418d805e06320fec1571d7200bc0fe821701aa3af413c818d831a17ac0fd42179d82085c0808ec501d2009475881fd29221e3c40b921702ae3ae40bc80991d66040c8f9802f242255140068ebb07d609fc2f58fc70401085e0808ec501d2009475881fd29221e3c40b921702ae3ae40bc91f3042e4844aa29568842f026475981051c9a035475e8279299a17ac0c641fd82ae3ae416180250202156404c8eb3020a00bc72d81fc82af00947588157058e0b6c760415782ae3af40808ec5042e3b3c2fa8255004a3ac40bc91f301d20634004921085b7055c75e81011d8a085c76785f504aa156403282c31d7e0d8c183835084ab009475880e904ee09ec75d8ec1058e0954a4842c5a54a3b0475f836324d9085e0ab8ebd004a3ac40bc91f301d2019413e82c524264844161833483e717d4102813882af03540128eb102f2040476291f3040a04e42fa85f11d9e3b3490980251d6247cc0bc8ebf01d2484416182c71d6a3b041b2929e8273336ca4783ea813302640f98ecf004600a4032827d058a085c0f98ecf004a3ac40b8807702023b148f984670912120c3be8ec71d92205c1c683fd07c5026675e80251d6204e475c81571d7e0b1c76082c3013201941a482c986ca3ad20abcebd013204047628023005201942648ebd01aa104a04cc0d503e63b3c09c8eb9004a3ac40b881011d8a47cc074806505120a0c7608ebb058e0c2c04c841302ae11dc23585171d963b243438593249507ce09c8eb9004a3ac40b881011d8a47cc2fa847903e60b2475e80d505b60b1c30e8ec0859307cc0808ec502723ae42fa80251d6209dcaa88eba83e7040476281391d7217d40128eb100ca0b240f980d5031a3af419ac2c71d821ca475f41f382023b1423c81391d7217d40128eb102e201dc8f9877b0efa478c40b83351d7a08140f94335804a3ac409c8eb905b63afc1638ec10592019439442db8202183476242c982023b1423c81391d7217d40128eb102e201dc8f980e9058648440c6c1011d8a009475880e9004600a403280cd01ae032c764848108fa3b2c3b48ec6827300bc09c82c901aa063475e42c9828e04e4164802f05b6104a164c1011d8a009401784791d9e0a1c1648200827300bc09c8285294607e209cc025028e5114017833501ae03547648ebd232e09e43af82b702720bd219acec1066a3b343018609071604047628ecf0c1b11e4209c0251d6201dc0b880e923e648421c5c1011d8a3b3c23c80251d6205c403b91f301d200c401782c307163af406a81f9295a47d40648ebb0f320c2c0ab851711c50cd60a381011d8a0094011802900ca18ac2098287066a1326233846b2ae2032a19ac0250202051c3158413050e0b14758817100ee47cc97e9187066a2702209d445039e187c3598106820300947588413004a3ac426481011d723afc1638ec10c3218342f582c323e6019430e86511d7a1ca61b183488ca347cc06a86190c1a17ac10292251d76009475884c9058e3b04161931d0ca201dc1aa94a08ca3035498e829700164d243e7461d84f60a0475e8ebb01aa081491241018c32183426482c3004a3ac4017860f232e52b40fc8ecd1d7a3aec14280d504223b040bb810123960c743e894b28c33132416180251d6200bc03293f71d7e3ad47678f271d720b1c760828906ca0d2230bc0251d62008c01480650c2d1836018860d07e5) (ReplayFast.packedGroup 6 0x11c423b8ec71d96015c764848102760fe4aa380588277015c7648061005a3ae4132820501aa3bac060c1b91d9d02b6030802d1d72099406a80ad1d9e11e40f940ad80ae06e476440599d86110c255405787b201840168eb904ca081406a806528a20b141fe846b1d9e1d0c2f580591d76020414180cb00ae3ac405688ab23c902b60bb80ad1d8101660168eb900c20814132846b01aa0ff43a185eb28a23b3c1ec82c500b23b0414480c1015a3ac41ed807f211102b60bc80ad1d9503060168eb900f211ac1fe806104ca081406a91e480b300b475c81a900f211ac1fe806104ca081406a91e508d60ff4030802d1d720994102803703da1ee48ff875b249a001c352403782ee086a016c06101aa00b4130828704fe3b3c75d80371d9211bc0608ec507fa016475b886707be018401682871d9e00dc76480c11d8a0fec10b40c1806e3b2401682871d9e032406094970c1e3b0c1eb813b1d8d030603080371d923b3410884071785016601e820b00da1d8c3e88292806f00b40649542805b016403080d500ca00dc76492191d8e01ec0168ec5018211c41c6820b03723adc75f8ecf2336481c76882df04d217ac7608eb102ee49a2016c0371d920164032847f019600b40108ecd0c1e1fe2060c0371d92016403280c11d96120406584810962551c49240c1806e3b24030802300ca06e476780c104d203545d187cb02af019475a8269248a48f2060c2eb02f252f201bc0371d9a101c0308211178500de03085031d8a11ac06085eb0c123b3c1348157006e082c75b88670ced00de06a8101006e001c01f803d11163b0c75b88150bbe06bc3e892a303b5055e3ad880d2a1903062818ec500c20a2c032919b1d6e00f410581010ec61f44aa081fb036e26aa030cebd00c23b340dd80c11d7209e428140c182ae3b2475e81bb00b6019413780c108de11a47678ec704fa020c06540c1833e09bc0f08ebb04d601e475f81571d92035c75e81bb00b603040328811248622c416182391d9e09f497888d5019509ce76082c7297908e675e80c103c23aec13581571d92035c0cf80791022490c458877b25161df43fb81a9047209ec33e821d06623b020cfcebf1d7a405c0cf426f83c23aec0d4826b1d7e055c76480d71d7a06ec0648467091612347658ecf04724b740bc8eb0847301e43bd928b04dd07860f08203060d07860ab8ec901ae3af40dd805b0182019475f829b25be08e4233848b090a123475b8ecb1d8e3b3c0d2807b241609cc8f1833903c10a6e75f81571d92035c75e81bb00b603040308ecd00ca3aec03c826b20ee490c8f182ed0536032c233848b0ef63b2c19cd2dd137a3ac214dc083053624ca176cebb00f2035c13e827b1d9e3b040cf927085371804303865e847308e475e415782ae3af212cc673131906ee0dd815782ae550a10dc2c321a63ac20ddcec51d9211ac1fe80d702ae03040dd821b1d760a9475f827b1d82067c8a895448437019447692de837754f475a41578192541a080c3fd2a7503060808eb90bd603049788ecf0bea3b141eb81bb1d923d648b6847f0542055c10d41bb80c23b3406092f11d9e040475c85f51d8a17ac1eb8ec702763b0c8b580c9054904ee2498475007e100c7ca8c1b0b8a191a060c1011d7217ac0308ecd01824c641518ecf019217d4762916b1d86191c1f983d7070e3b1c09d8ec91eb2055c3378462827711d406b84031fed0306030829b1d9a03040308ecd0bd6192c0808eb904b23b2403283d70276122c0dd848d1d9d06ee7658ec708d201ec06b83550cea09cc92a81bb1d821c7c0bd877b0fea0ce40f38bf28277016c09d80ca84b317ac03281b91d9e17d4762847f111a04ee01683f2820317ac0308ecd0276030679c8ec480c3008406085eb06a2096475c82ed23de018475b803d02763b142f683ff1d9e01b4244875b02023b1a09dc27902750966060802100ca17bc2f88ecf1d8a09f412c40c19d7e0e441c580c1250d0e2e02c8eb90412016c762806100ca3b04138838b08d60e3c75f43918722082475c8ebf04f245c21c8cf2b1d9e0084315806507c20fac75c862307224b7c0658ebb00c209ec03c90771d82490c27893f7226a3b2a1f5c3e11e560084315806525a2119c1f88ec5039e104c764847d0902557c7638ecb0992474c75b806107d5132603d83ff05d601843a5441387fe00840118e4d01ae0fac75b91d3035e1b9481f8ec305de00fc40b87652a750f8601083e11d720bb413c91ef1d6e01841f5813b1d8910063aa81fa87d70ffc01e84670f2d0f867958ecf00ca09cc1c892df1d76018483b91ff0eb60f84762847907150f86aad806d007e55621c8c27308ce01841c58ec5256a06a475d90eb034a3ada1c5c3ff0e850d46104820f1d7247bc75b4335872a0e747618ec708023eea183cebd1d6e08e613b823884df0a8c112826e85df11ac1fa92c8858b3b1475c826501ae119ca288ecf0912123c7638ecb00f60e341fe91fd004601940bc8eb12926205440b91e30eca0b1428341b79d9e1224763848f1d960ff41c6807b01ae119c0db8ebb04c647f41f082eb82f205ec17542ed80ca0e4216dc15b1d650b161618140850316d42f34255828213bc27d940e842f169c76641fda25a3aca0dcceb501c6120c94e418d872a11620abc4ad0aa612c2030ceb501aa3af406b8ec900ca)) (q (ReplayFast.packedGroup 6 0x37c8d1403788da05ec40d402d8512442a011c1272651003e5138a37064e0cc451c400b8016437c115908c801708c411490828013153c2324007809a5082002c68d09121972001c4170cd612e2000ceb5000200b40708ebd04ce3b041318ebb04d23b3c1328eb90156000caa5875a800700b40708ebd00063b1400082671d82099475c953f2a91000e00082671d82098c75d82691d9e099475c94a30f790006016800100063b1475a90ab08da23fa001c02d08d655c2000c0011d72003c75f8eb505b24b02000c00f1d7e0b2403280011d6e069401680cd016a003c01b80050eb647fc0f682c30006016475e92511d7607bc0038eb100c240bc0f581711d65000e0008eb7034a00dc002875b23fe07b475f800f005a03340998eb510360d94001400580023adc0d2803d006e003c0038eb1005a033405b8ebf1d6a42ac070814f02023af47618ec5033e45ac2f5923b21460022000c037005a02c40118eb52156002c3ad814f1d8600043dc91e3102e001403c807b1d76544c7634005805a001c7588eb5215603344de8ecb09e23b141fe92d50201000601b802d00023ad4855800b0eb6053c7618053000a209c0708ebd001e3afc1b280cd03de07b42f582c302664a7c02b8ecd1d8a081c19a901d1d9d00160a78ec3005a02c405780230346001401a8101072a3b12005c00f000e3ac475f8eb506ca00dc01680cd004647fc001881b02e207f2001c07900ee002c75d8eb306ee07b2000c037005a033402c8ebd01320d5498f8037005a033403480710002000a04cc0591d7a00dc00780071d6200b405a806500c2000c0bc8ecb1d6a42ac0cf8ec528a24bb47674071805a001c7588eb5215605e476580cd00e20ff433d400380b23af400380031d6101860038eb1005a033403c8077014a3aec759837723cd00de01682052ac1003e0169561006e003c105820501823adc0d78eb8801f00b406680071d623b040bb80611022490c90b80991d720b1c09c800f1295026601b8099007a3adc0d7802d016a07e204cc037000e3ac47608177005a0334030881b0eb602b476180b51d6a42ac76880991d6d018601b8ec1000e3ac401680b50162008c03c807b00163aec76380611d6e06c49f38ec3018202b43ad91ff02723b4475c4139858e07b2060c02d016a08140fc8eb8815b00b40a7957080c300dc0038eb11d82082c0308eb9058e247a030d567006f3b0401b80611d710266105802d019a02dc036953f0131018603080771d66008c032815a80c3001c7588177005a033405a881b10221d6c91480ad00b2018475e8ec3029e12ec1058ecd1d6e40348cd8ec50bd60bba056d571005901860038eb102ee00b4066881b0eb602dc05880af0046393424980591d7a039c75f82d505c2018475b803d041654fc3bb80999d8a101c2ff4061835e40fa02cd54d005900de01680071d623b04066802300ca227c16d4007805a55344078ebd00b23ae41328205000e1d6c40691ff006e018406081ef00260f9a030c0070eb6203401b8ebd00b23ae4132802d040a47fc0118ec901ce11ac1f1801303da0b0c94b4037800e1d6c02c8eb907fa3b2406084f5006e3b2a003c02300ca050475e80591d720b0c8438265040a00b423b8eb521560ff40808509000e1a943dc4057805a033409c80c11d920ff402b405980460194a9b814080af47940008100806f11dc406802d07d20ff4ab8402d805a00dc7628057015900b604c8ec900b200dc762805b00c200b475c8265040a0354011806502ae3aec0db8ec3007e100c0a787770eb601ec00591ff1d8e07b424282c320da09ca0dbc0371d8a0e540ab8ebb0102026476480371d8a016c0308065036e0fcc83680cb1d820a0caab41b780c203540168eb904ca00dc76284851d8e08142458ecb22721f2c14b835502ae3aec03281b71d8206e438e8f16837301840168eb904ca035402c80371d8a1214763807b0efa1fdc24686791d9d06de030802d1d72099406a8059006e3b142428ec700f61df4427820509163b2c89c87cb091a3b3c14b83550e3e159c75a858527d1055e04c8ec900b200dc7628061005a3ae4132820501aa019403c81a9244a472c40885eb25162134920814f1d860e5480e83f31d9e03247b6821d0cf20d541918e691d81053e01f84032a7502660dc80371d8a11fc02d8061005a3ae410280d500ca055c0dd906d1d7602642f5916d1d8600fc0a7881f2482490c034813325c5053e01b8ec508fe02642f583f3070e06dc763805925ce103a04cc1b71d8e00dc762847f00ca016c0ab81bb20da3aec0168eb9035201640308265040a008c83b87b1242a207410e84ad084a104428b814f0131055e030802d1d72099406a81b71d8e3b3c5d187cb040a055a0ddcec102ee05ec98441b7806e3b141eb85eb005a00dc7628061036e3b0402c8eb904ca035495294e0836f00dc762847f00b2016c030802d1d720354032906d1d760f5c2f59553033f13e4056c4f11d6205e4765405988ce0164765846d2a863b2202cc0370cf5015e407803780b2008c032819f058652f4056819f006e3b04030802d1d72081413280571d92030406a874300ca05e47658eb51d7e551c8e141338586008c03281332979067e02b8ec900c203540168eb904ca081406081b91d9e1d0c1fc8ec303e23b1c09dc47d261d03062fa80c080b3) (q (ReplayFast.packedGroup 6 0xc5c38c87130f8e14441f08c87192233042da8925280a1d0466843e1862e161c2ff87050f8e1c3436c87190e2622e446786f90c8225842bb88751b2a0f847074875862e049c21284a910ea238c08c8069086a3df2471c2ad16ea27ac19181392779233e21286f711c521d66ca8d85119e2c921f0c705274a16d42c6892510b20f8470e47c78db213143898c731ab22c4c69f85b502320ec435c82a9250517fe2c38425062e1c64389870d0bfe386c6ca8d590b6a238c492862b0de20fc470e45ff8bfe1c143e38d7b24022c4a3e3c5ff0f8e37544678b728f8f17fc2c38425062e08940e2c2ad0e321c4c38692a90b6a238c55b8b25124a18ac3258b7520be17ac19190c9038a227443a847b0f8d250e327852a8bff17fc6674933990e3344494c323113924962628577115a1b7c3989129123f061c68545ff8b0e109418b87190e261c34471862b0de221fc43e88870fce455c42a85fe923722e44b045ff898a192c2ff82a9123619fc95e491b990e31cc668891b236250ca48dc7050ab215ac2c488ff98de320482a8cc491e352e40ad48eda87215aca4c85a891c716d438b85e31242250a46acb69198e38549008e3e8b0f198c2c38b691ae6331c70a8dcf119f0ec403448b989ea0b7476e48ab9156385a458c8b9199522ae9548b6c8b0f0c5c38c870d0b0d214e0a38f968b0f198c2868587198e229c5b68dd1152a044c6bb91911c66214ca0248a78aee4af44b586df05ba26e22c3c50f0a1a198c45386cb1156161c2ac8edd028e22c463888b987f6320a458c6630e0a3c6443f88870fce21544589437280234f2458c6630e0a50046c148ab9ad22d7465e945f1511229e5b58a93114e044c66445878cc61c1444e8f19110e215445585870646360a455c6630e0a34f42c38d68914f35d46d68c2512be3322452c6b500b60f44a1081b3037a178c22c8658913f44c45b4478ba96e0c3c95d878b20ed22362bf90b085cb0b94397488ba59e31da16dc2db0a6121e6081815e8c2f16ec30b46898cc61a2243bc53911e121ce29f931290cf14e476f485d8d8e246a20cc41910f1213e31d9508909b11bc9e7416b8a8e05aa0b4c54302d120861029136902b11c481c480f884e55721b5c40706d5188e072862283e7154c0f947f788d655b23f9c55527a11fc62dd94748fc7033ca5d47cf8072537a3e6c47d20290bb639b82ec8f97153477647c38cd24cc21eac07d07a91ef606f95168f731bec8de47b58d823a323d8c46f278d1e7e35d8ea08f3b1afc8c6479786824eca3c7c539249116fe15a85be873f0e541cf84e88f1b11fc98644e189c206b23c4c0db10d91dce02791be836306c48b2476f81a24d321b5c03d041e54ea1afc35f06d61c6a3b4c6af11711d7e95b911e850b0a140ff474b8a820edc7f747479fb247223a1c6bb10e21bb442e869312a91d061f088588e5722948e442e18e720b82394c6d321651c9e36b9045256617cc1438ed08e3f1bb437586991351042e2a9810a8d4b16cc7d946898a8a4bda0cfc6bf033d19f6362898e8cf7061c0ae4679823251ba33bc1190a8e059a32ac65500bd134e269805e8cab0ea48d0887f287e21f2328ce2d02962dd2311c4830961187e08194988c3b1dbc0a046199b320464594457d8c32032c2be94dc8c3315ec34290e28c2f19fc25c865f0cda1eca306c0ff0571180e33395248c03197432b82830d190cce02883328bff19348ae864a8ba354c409745cf855a0afa17ac2f505ee0a1420045a78aba4722170c2e10e61164e3aa94068acf1b3c37642818cd20a02284c1cb08cd141e565865903b70c6c0ed45038dfe0acc43944fb8aee13262628f68897711ac24f44678d8221dc383885f0fba119a255ca4129da28f223cc665039a216c3ea8467aa3e173a21fc5ab0d2624a432c441380b2104635994aa87f73c641f8c3e111110fae19183df11390f9e45383e1900250621efc5591dba051ca9143db92ba3c621c8c53f0d82418a1c7d3c51b820ecc6f0438b9f0a51e21bbc5410b0d0d46089811716350ce68bb82c10226045c584433581c23a7a183c6c51f8a50aa02bc5b500b219bc14089410096090402b42ef8c12529a176c6dd0ae21a2439642eb8c5a1b3490d42e18e720dfc1be94590e5d0b6e0ad815f031214aa16cc08504522262164c28521ed0b1e4f482c5858a045408c8a1e858b29dc0898caa8137036c04d429b8a8e3eaa14bc7cd0e6101b6036875b23fe4b8c14b8d43064e34a214bc31d0662361a149c47d084509fe43886990b9909ce336911084df540491542659ec61bca12cc0f702fa1f8a11cc0db0092025a10ec6290c4a19d431585a484374fbc69342178cba09742448f00840f18e45f341fd8cd64a9a0f9c6a704b107c6019822305060c920dcc1cb03720b020f7c6ff26c107b61db80c283d70f1c3a041e18d32458a0edc215061d06ee34a86910a8e3c720dccf2d0ba1055e0ab93d4836f044c8db41a58d223e2a0cfc547022a3c720abc42d1c45053e018801f024504e609c8115022e2b9a09ccb4f022632b2099c0c1168e044c65240c1822a045c56f40b18c1e0f5a056c083090e43f2005c00b1e163be41138f0481572dcc0898cce814b37a43318e268133501c32c409581ca45d2038c2ab28b901a62a38119260a1372032c667087d018633885e680b3107484f4057812a) (ReplayFast.packedGroup 6 0x131418b8717024e066c10d80310b6e106416d81c51241086e02d856b0ab222bc38c821b098a513c38982710b6a50aa138c1d50b6a0c5c02d856b033601b40938559115e1c6445c821b052a1314a278717060e178c0e2c6f7265229aa02dc21b0dce131438c944f0e2e3b7429582dd1f9a016c1ce85e9038a25846df86d1295d07162f48271098a1c64295821b1dba0b747e6839d00b61b9c0368295289e0c5c112862701620bec35a83071bfa327c6f081c51a99189e26287190a563b7416e8fcd073a016ca2787170c4e36fc2f986d183aa5022313c4c50e3214ac76e82dd07ae3f3230ad113286d17a638c826d00da0a5418b85e88bff1c4c30a82fa8bd31314295841d0b0e37e46a58d8d117e08d464d4587871e327c6f08d4d00d22d02138c21b0e323b7416e86e70e26061c68589990b762582136c4c50e321c4c3868577257a250c492421b862e1c64386821b0aee09b4456421b80da1c1418b82710bd2161c2ff831d06462c044e4811920f2086c288812703360bfc79e45ff862e01b41388587055a17a438284c50e320d643fd87ff0faa1f9c42a82bd28f2051ca1c852d0ab216242ff811916ca055457c45ff9c26055468245878bd20c5c03682710696189c63283230bfe2b4c62b81270b0e283a2ffcad318ae144409383030bfe283a313c5e9062e01b4138831d1f9217a418b806d04e20c741a581270da214445118ae90c4e32ba368c317033617a418b806d04e20c741a587c68bd30c5c0368271069617a46458c5115ae31f419886d1191214440938a130b0f066c2c346d1862e17a46288c8b00da09c433bc6d106621c6444e91b50ab221fc76e87e728e5189e18185ff822a3dd22f4c31700da09c438284c50e3217fc2f48aef240233a22ffc31700da09c415687050bfe33c45778ce90a22046467686270ab23e1c2c44627862e0a542648ce68bff0c5c03682710c4e19dc2888db527de17fa33bc7190c4e3b740a3806d062e09c41a5819b10a63664594904328c619da429c31706621f1e17f90468c4f01b4093831704e20d2c2b5819b05fe189c19890468eab04644ef4627833636648218f3c8bff0c5c036901319e20ab438c8edd028e3f04a5b45e98d9e46d47cf887f10fa18643f39157066221ec429886e84e31c6445c82711a6e33543688d2d18ce2c0c08c82ab024e28e4a2e89531a6a1f6c2888d291a62066c1f38f3d07c31bdc7a5427186961c1413883e118ee2b546358c4f064e049c0cd8a110b0f045479f43e18696049c0cd826f07c20c0c37b858719ca35c46a189531e960f9c3ed458784de3cfc1938ce087cf1c1442a84070b190f860cd8f3c84e30d2c288830304e2313c66c8ce3059709bc83c427184e231dc8828c7484e3049c155826f1e4a3dd41658327111635fa137c26f1612045c4ee426f8232044c51f41c19ab22c4c08c8c7282ab0f9c79140bf8ab246c2036c50f00da105438c84c50e261c340aa80bf0aee25ac49282dd0c223f3205fc31702aa080405f87130e3201b420c81c10dce1314a27827104de07ac45c80352812281c17b810703ee4402137c719098a0f8413744ab8c2a0bda1f0c41d00d909c60aa82010e261c6403686e7098a22e44b082f50af2342ca554201862e0c220aac31706020c5c386827100da1c6420e84c52a0614c40aa82dd03364ca410042718aee25ac136c6df0e62061c14b42018696003c82341c18dce131415a875511720bda036c70d0402143c0368295098a0c5c38c88a70a1a066c13684e90212070413883e11b7a328c31c90610b964dba1f0c19b1e3221fc3ea83e123220fec63d43e198d234e416086390b964182138cd8d1a960fec6fc426d862e01b438c850d03360a54386850f1172229c2738309047f4ca450b8a6914de29b451e884f13f10806036850f0c9907066508d4f1b1e08d470040fb84e209b4854406d862e0a5403683c50e1a1c6428788a707860f2c262944f0a2e1c4c28684e7033603ec2ac857909e616d435c82a91a16070410089a5168a328ca15811306063cf2100c201134632845a18d8f28564d9c68142018d9622741008c7b28ba2c62100c323064e25bc66b41c1949e29bc255892914d903ee38c88b91f6e1c6476e87cb117201b41e283c307961314389871701f6142c35c8103114903ee38c850d00da139c45c850f052a1314a2786b10dc61b9c4c980fb005e0c5c181819b078a1c5c100864b0bc6091c99490f913f103ee1e183cb006a0704913406d898a1c64274806d0d5a13cc07d406d8e32143c26284e90a1a22e4036823f0e263e040a9423f8b66192a036c14f062e066c26287190e261c3438b85e90bc20944123823f229a1ab42d9830912c20bd4a0d8577069626b487c90491dca410481d904b208e40cc02283f901a201b214ac587052a1f0c2c383e107961c5c14a94430e1a1c6428788a7062e1c4c273850d1172066c2ff83090dce1314a2780bf285650242d982f4852b1c3438c858707c2143c45384c5289e0c5c38982950a1a13a481a88b90796175c0cd85ff28560c2405f45ff86960c0c8239329001d0a5638c858707c2143c21284c5289e0c5c389850d09ce189c0a7819b0bfe0c0c25482948bff16d47c0942a852b412421a904e81f73e0407d812284030a54100828705a107062eb85df04420704a5382d087c3161c38685ff0e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19dc577854303dd06de100831700b60a5403686e702aa1b8c3648271036e3692138c201062e016c14a806d0dce05543718cbf18de316ca778b9a836f09c40db8b0c84e309c466e9367148509c60f7823502ca548a100c31700b60a5403686e702aa1b8c13682011ae236a471a8d17063a3734319946084030c5c1368201165209c46454201862e016c14a826d00da1b9c0aa8201047e09c42ba8b1684e301b4373831704da016c14a86c902aa08042a181ef19ca0aaca2e8a36847f50b463b42018d760d2c11f8aeb0402322a11fc23f165234dc67985430dfe460211fc6bb069608047e48b0084030eac1818e9482ab09b40aa8b771c76334c6da8d7f1a4e150c360820082ab05546618b631b4e34549b38a8c82ab4fbc37d826d06961c6411f827102aa2c9c69a8543055a46dc0898a5882ab1bec1d5815507be2c52138cae90756322211fc3031d2508b6633887b18a106de5af8af929de2aca058c11314f901b60588719098a01b4296855924560a54136805b036e1aec11f822d198a31dc2a18740845b08b454788bb083a37d2116c6bb0a8608b445d86ff149908fe35d8b65162e2cd437f8495083a2d12100c6ff063a3a020dbc55904da1e7a058c719098a01b42968295062e016c05881b7047d055658a815515fd06de37d8719098a14b42ac829500b60804262852d0ab20c8c138922b036e10746f942718d1e1b043eb8cc30e562ba20dbc6fb0e4a1a5c1168cc316c606dc546423f8df615646d38b2704e232220e2c1c51a6902c611f80b100da0c5c02d83ea845f1bec11743eb8e3248ac7c6841d269508fe18b8da5016302c466080b10e321314036852d0ab2016c1fd86bb0df6527c56a40b18e3201b491580b1047e150c2a083eb083a2c1a2cdc3091ff908fe38c84c500da14b42ac89291ad902c602d926680db16ac11f80b10ab2016c37d81470e8a14a403686cb26c101b6365831704da016c38c871700da150c2a488530b3634c4156945d14a9214e18b826d11fe39e4451459b898a214ca968d4909d23f6c1d4889d0b36017c33a84b91ad501b60368ae1161a2c7c429d05524e650da036c4c50a82214c58c806d09d23f6c1d48b210b36017c33a84b91645214e42988a587f62b52429c541098a0faca968b0709d23f6c1d48b0f0b36017c33a84b9162116ae11f8713098a02c42bc8d0b0d7216ac2948745062e09b402d871910a637d44528b650a7e2d4c2748fdb166a0ea45b68639267922966fa84c50a2e150c2a38cc51c2613a47ed84f103362a3c1d48e330226017c7a191951e89214e11f826d00b6229463b8853162d229602d823f0d7609b437f885710a202c42ac88a5198a472457548a58dfe08fc35d80b10ab209b402d822d151e22ec5b2423f8162156414a826d00b608fc3cfcb771c76334c6bf85430d821d0637f822c847f02c42ac8147052a0c5c02d86fb040208fc6d38b271912150c156879e847f548c6618ae90e824722100cd6f162a09c463a41c5a0264644644415996ee334c6bf8e1f0dfe0712058c159098a1c6429582dd0a161c4c11f82010161223e6a48543160d214e45d8a4c84030a54100479f8df61b04447923f0f3e2c9ca1b8b148f3f1b0437d888f247e46dc0898a59286e292a313c6ff1f1502ae0558a9a8bd315042a48b60847f0a540ac8713098a0b74285871912c216ec60b8d0b030e189c7b4861f0552051c18b826d00b64f6416a861b2a16085411f8df51c8e1e7c3f6831518ee35dca7c8bbc847f3b4c16e81470bd2042411f932915363c647c6887f2a521f9c18a45e98df617a43658f8d259e4ce22f4cdf310ae46dc3fd8c8910a631d2264c749011912ae38984aa81630e7424282dd0162461448f82f082b3131438c82dd0a160c5c38985e9018a02cc0ac84c912c216ec60b82b9003a47840da8097255522766b48da30c2a38ca445d1ad22a521d618e94b68f8f3e342a18ad507f62b5a3cec5431f1517a626287190a560b7428587131a1617a435c46bfa266333a2f4c5bb07ad15d6191831d16010a56288826d052a016c18b857518e60c5c02d82950aea143c35f879d1aba1b0438c850f2a5a016c37d889110aa1c1c3d48d5504de17a23cec7190a1e15d435f952d098a1e7408c952d11f61a8c3608f1c8f3b04649b686fb0d3a35446b882bd26d61f6c3ce816d028e215421b88eb0a591afe58b8b0d16121bec1c889dc8bd3472405f936a8aeb1bfc2878575267217a456e86bf0ff61f1a2f4c6ff0bd232b437f90010ff6214ea0c8cd08bd331ec6408c7d18f2400442894008aeb143c15686c10dfe214c47d8ddb0bd215d2429c6c10dfe214c59b8b49092a2cb2429c2ad0d821bfc8f58707236e200408b90432832277a3e3caeb28322b5a35fc6bf10ae4004368c53f15c117a638388010b0f161c5a994191635161e0898a7d283229422bac2ad236e01b42ba823516a515d62a182351c25067e0898547033e1a8c8db44199e96084479d42958a22143c20a86d9098a1c4c7b494ab0af2342c0ad86b9003616d474589412346024425842718d82527a0e2c54702324332036cd930a8e14fc58f405b852a071402d85750ad601b42628270852b071403682950b0e37da183c6470df109c638c8419083a0b6c00d83d323464dfc4a0421b9156332a0e2c05b0ad601b428a87191172016c2b5806d052a) (ReplayFast.packedGroup 6 0x3e6c57842c7858a23e411f82ad001e042402d87190e2627944ed89e10716279c1f589e307f60b1c2d989d522aa18fc43f905f106a070c2d083a900c10fee31991c720be21fc0e1883527420a021f5c6e7116e12f4274903507d50e2e4f086391eba417a162c297047e0894089838b15220424007823f052e150c08c8113044a016c1c584ab11960c5c031819b0dd21c64389870d07f60b142d983090a2a12f481a885d1f0221e47fe8fff029601f49fa8a30858b042447082c5092e28ca1fdc3fb021218cc8e3925b108a221c444855906362154400940509b23f6c51791830b0d1366516918314dd12ae46587190e2623345308a5d1456125e81a84bd09d21b9c1f5c3cb07bf50242da86b88717298c2a182ad0c721bc482f884510fe221c44481cb063e0c843d18855100239fc2c6835b092e126c8b3429780c62a2c031811316c108fe6398a4902262c4a007c31707160eac02d80631abe0b0c386800f161a454c4438fc9220a215418d8b170b121b7ca788296801f0c5c1c583ab0586018c386800f18de454c7e49105110e0c6c1ef823e801f0c5c1c583ab0586018c38681131486454c7e488870636003c1efc85529e21b7c8e482978ab20a5a1d5cb0318ce044c51c438b862e4424135cb25190e044c52b41a984d606a410c43518912108a195c35924c24962194c14b01810b2e35a9022856335343318d72852b052c9d3919084e33354a3d8c6684df313c576811919b109b60299236845f36846458d990c3207120ddd2f3026715d40998b2882ab4674094413386622bba060c13314e2046450d40b18a7a052c08981ee80db3bcc0e2406380b61444286806d0162018c57380c116b606dc5a881c5162903061fd935d05962c22031c0b100da1444286805b00c6030450883fb14450306060815518ea06ec6364155a8b60fec65c40c1995e0fec63540638182044c11a815526ce4d74194832b00c6356c4b98d530d9646d49bd90e710fe21f444386a305621e8c42091570f2605b40a280d121e2484497d84750a39018e195832926ce044c11a907912ca25ec6a08d6511ba20cc41e91570f2a1f740a2810d00c643c4908872108ea219a0aac113045e08041ac8d650ff620d446e40c1818206dc08c826f0c2a052c53840c1818229eca438a3e8183151c83c8a8514962374156814b106648fca1940b180da1434288805b062e1c643868717018205540588547023241e413686df0ade1cc418d8271150a292c46e814b071509c608c854720f2016c1388dc500ce2f7a138c1191cfa2372136ca9f1afe516c71740b184da0c6c0a680b11aba5194705426d94f208be08982011ab65194704420186b21fec3fe87d511023c0a0aaccad0a8e055445981b71de6045446086df0ade1cb43988a1b14222854144831b029608bc1008347141e222ca5b422f896e135441d8887238e19fc163420187520ec450b84a50b5248c4232415582aa31dc5088c6d0dbe15bc3988877063639f20aac58504021b7c2b787310636055465c945b1445080665d945b144905560aa81571daa46d20aac8dd029620cc41d923f110e3bdc18840c195ce1444286805b01822d4c5848b5102aa04e44f14155885a3e7a060c58502aa2d6c4f28b0b02ae03047cf41558a7205541658b1482ab07140aa81b6838b4c1446e41558a7241e408b89ea80db1434288805b062e01b40aa8b1d16362c9c56b89df0a724b2a0aac50d0e1a07140aa92a91b2229446cc8d2d02261b7c2b78731055a052c8c8831b23710716286851118fe322c63e8c89142631e436f856f0e5a21dc41d8887238e19fc64241558a1a14443868d9f1b2e06dc6da8d3511ba1b7c2b78731029620cc18d953480db0c5c036815518fe31f46448a1303770454810415580da05546cf8d971a6a516c52c415580da1c74365815514a6294451c81598a7212dc08c91b282ab044c0ac8f9f0e0a41e4696406d963a2c6c5938ad70dde277a02dc31700b60a54136806d0a1a05540dd8b29164e2c0c56b89df055a0d449bd41bb8a1a09b40acc1590376151c5288c7d1a5a365c089948683771bec7de887123523e340e241599b32056452d8c8b0a8e22ea0aac06d0a1a50e40a3826d00b605540dd8271045e080453e861504dd08be08a8113045e32c2138c27107be09bc08b861516a506ee0aa806d052a14347de943905ba09b402d81bb07560f7e4528aea875709b40369439028e055402d82dd052a1c642868fbd037615ac3898fbf07562d4c2a28fa516890eae78c937b0c2a21fc35182a905562c24582883509b22bb41da86e713323e8c587427193de276430a89dc8403289450c85471f1906ee2868201045e31dc65886ff03765292117c6fb07f61b2ca528c6a84031c64286856b098a3efc2a38e1d1e320fec82b937b1112336415488010dce3f341ac8961063617fa0f7d4852321055614a871900da1434a1c82dd0ad60c5c136805b098a05640aa86e71f9a258418481ee836f06dca888115022632ba0f7c12705ba12ac685861f030e0bc430d8f7f265206da0aac12706960c0c9f78f7502aa06de53d89ed0232288a0aacf7505ba050c7eb406d862e0a5402d806d0d921b8c3738155040206dc0f7822f07f62bb45888327108a18cc58241ef836e080418b805b052a01b437381550d921f1c37d81ef19aa2c0c2a1918083df)) (q (ReplayFast.packedGroup 6 0x52c0368c610486066c7fe86f72011076e4f9945b0a1e2e5a036c31d0fca21d2013c05b062e367400b806300b632dc0138e2302261c34371854300da019c6e140c180ce01b65da9191046a1f541908be0804f0c5c031805b002e32dc0cd871713f6009c53f8641295e143c123812701821062013ca41055a072c8bb87530fa60c74191923f1462076c543401780b62d640318b61001e2dcc38b870d062e2c9457386e3002e143c5a74017899e005c4288835273a168446e89e107520ed446b88be802f005c41a939d13d5005e29b933f0aba0c840368b16801f005c1068265004e003c491863f062e2efa163c6cf26ad0abe901919082af1b7c1ca888d07e5005e1328027055a003c031805b0e1a1c5c8c887d3235e48fc00b82af058e43149ab86950d921b340ab853d02960c4474c851f0a460c6c10a855908161cc478d8e34858f1c3402d800f04ca009c1068017055e018c31f8be4855f46443ea87fb0fba22243ed88550f4e3c649b583591f3e472418d86c90ab21cc4328401784ca003c01391910fba2224106806300b6005c701915520f22aba00bc265001e009c8c887dd111208340318017058e1bc200bc4bd04ca003c01391910fba22243ea820d002e0c7c02d870d22aa3c647cf86f1238e1b24157839b06422dc21cdc0210c56227c3898717288617cc2d981d527ea2a92157c53716b108361328027001e016c386820d055e0c7c1cd91910faa1fec5978af10a6e0d6437391910fb6215418d832327322cd21cdd1910faa1fec3ed88550f4e1c342a1835928321bcc18d8cf51b8e1b9c9cc431fa3221f744449152855f0c5c6c2420d80c60c5c6c08265004e0ab4007805b041a0abc0a58157259d0abe0318b30841b018c157820d16610abe031805b1c450836132800f004e46443e9923f055a0c4418d94371d3246bc10680630e1a14f410a8dcd0dbe1cc42ac852108160272106c0631b92018c18b8da504ca009c007806300b646443ed87dd0f4e22248d0820d16be1bcc710420d84ca003c01391910fa648fc031805b16c208340a58e22841b0ab4a4194371a26076c71c42018d7624c2013c063004e35b2021c14502ce05b42c680d7007a270421c84c8804f0c5c699805b00c60994007870d004e2c2c6af82010636010c96782bd0d921b2c3ed831f162d010e34b82ab236a2bb444386e710aa16247f885590e622c5a013c05b00c6357c132800f004e0d6c87387fb0d2e4c5a013c20106361c340218027227a0b0436486cb0fb621548e485590e6235f2013cfbf0402099c2e4820d004e46d434b82bd0fb61e9c42a816702da39fc8e4858d02e611b43b7402790fe221c3d187d510aa05b4157858d0872009a021c20104ce3efc11286f126de21fc44387a310aa059c0b691c90b1a05cc02180d108da10e48e7438b8e6221542ac91c884cb31cc0318cc115ce018c02d8cb3001e32dc37f86bb02961bcc13287a50f421ea444091af247e21648da86f12392163434a8697080e035c2af855b0a460c4418a807b08523c7a165c67f09710a5e0c094f0801f003c031826b8dd21452121c15f020a00c41cd423f8d4217e2007c06300b609ac659823f001e042437483170e320a5c1218c5b18a6316462e8c5107be18e463286df0715090e38c805b00c604241358949097a13a438b8243077e0b2c1cdc6e710f205740b080c703124fb40c385ff07e50b2e25e81eb09d20efc92b940906060b2c4cd4303a81200d42e1899a84871b9c38c831700b6018c3748109001e08fc1358297033612f42748cb30dfe0c0c12183d1003601340af839b07f6325c64d8c990c720f7c1c58ca287f7066c65986ff0d76125c65a8cbd092a126484b8ed90862401c8b4900487371ba418b8ad906125362121c317047e1bfc13580630dd2016c65987190212003c14b8243060731e463d84971905090e38c831700b6018c3748109001e08fc13582970dfe1aec1218ad915c22b8c56d86630929090e38b81090e3212f4274839707361974121805b0062057c1ca87130dce33ac18b80630dd2003c11f826b052e066c18183fb1161125e31c86630e850fee373810929b20b4c16b8ee70a160c8c2ac8cc5192618e43a343038e2e0e5c1cd865d0486195c018815f0cfe190ca6894d71de10a5e4a484bd09d240d47ed83cb06064c1c14b43038336316c6298c5918aa0c0c569849902963ff482793af02b90a5e25e9409133636fc77f82cb02ba031c0c483f327d909ae18b829704d50fae36686350dd50cae191832a864321443fd832106b1076e386867f1b5e076ca8543df8aba24a21c5c6f1110e21543868845064352342c4431f90aa4e62163c63f15650b16a3e8358852f08fc02d8225052e0b141638b590a6e0c7c44f8844863f0c7c44f86f0863f0c8418f887f110e22243ea87e710aa20048bb8ed70b1a16241ef835a858f0b1c14b82c5047e0424031805b044a0e2c36691b521ce21fc44487d50fce20048bb8ed706b20c7c19083eb1c0614dc2a08fdb16710fae36691b5110e21542c6858907bf0364236820b22cd0e2e47c800f02121ba4031805b0e321c4c28a84bd09d240d41e583df0b660e2c42e890728122bda1efcafb12221b9c1ef438b8e3212f427483cb206a23e418b80630336016c38985b306122174994887909ea13e47fe90510a324134041910727ea) (q (ReplayFast.packedGroup 6 0x264c181477393261dca117c993045d15f64c9857c85c3264c17040ad932602b22dec9930b79001e4c980069157264c9f3402593260092016c9930059229e4c993f4914b264c77f48a39326537244fc99329d122764c9946a9137264ca2b489193265162445c993285512964c984a490f3264ca044877932643fa435c9931ead21a64c9889a8eeb264c3ba40cb9326032a01ac9930069130e4c984c290cf17049d648618cca309a42cc56d1ed120f636f891a8723044c4af4125824a13ec1c847ab86361d4a1c8c83d0e8a37046dd87ab0a22372c53183911921214e339918e907b049427d883c882721d48a78147042a104a41ecdc11b9e1d1441e8db71b7637541c787ab0d2b3fcc34a9360907b1d146dd8dd5085a1eac2a29360906715dc4b146198ce64442061c545076e1864349869510c2030a40ac6891f5d1ff618d947889fb13f4a6447e58b76514a3f0c2150cb1171e33582ca824b370469f8dc31922049453145038a06171c2d047d7a9fa1fc42cf86168f8f0c5c1c2465f8b7619fc32f47ab8cc6373a3d2c3cb11a213a23cfc54f083a531c29747958c9624823c9c6b905f3264c17c47918ada40da3c7c56f0eaf19fc4ce47558a9a229a3a9c5771f4d1d2e36f8577257a22e44dc47458dfe34fa3a1c66d0e351d062dd867f0cb21c244ce472b8cde0682392c0e11f611c8696c90f487130e241dc432d822e3e7a166c2051f95079615981e5065a0b32386c5490dd91bbe1fc90648d2f15347f3468f8ad6258233bc6fd28d10b1e15582c68c6319cc12f462f814201aa30fc73727611866331874a8c2b139c09445ff8cfe42ba2fcc7ab228245122fbc6cd0d9e2e9a0e7c6b50d621adc31293b9039d17a632b865d0506532222fc67f08bd172646e81c31f5116c618e90b30eae0faa2d7c42b110516ae9a993688b373bbc0b18f468b0f01fc7dc45758a4e3a722afc46f1ed9149e293855ba7ae373c31f8be88a4f3754a678bf08a43089c77a43538692438c1a9400d945200342fb451f8d720e8e2938487074513661478c4a88d311a4215849d24d60232266c4c309d1132e9d4944889931ae425cc4cd099600d2255cdab27a636c224bc46f0945125684e81290bcd10c602581dc885315049a14419815635ec6d88ccf046a391a1fdd4671c290f86273812687bf19b42e182210cb10eae2f48b410a8637c21cdc077159906ee05980c7096104ce0dd8133162d0ce68d1939f1ed10c7e36390dc858b454c8ac90e484e307240e58c0284cb04e44f581191441091e2378fec845f1cbca2c873083df16ec60b41c580f2098c408411b81ca12c2087c81525c2524a060c6650cc630c2031c1cb126a18c4812405b89123b6a021c62f0b5a536a013c6e10ada22a200bc64b12550056007801716e6003c00b801514962eec0338d40802b005c007805b1c56009c00a80b10296018c007805b002e0c5c38682c52a460c6c54f94f102ba066c2cd4017862e016c0318017004e143c08780c102360894701804314f2056402181190336049c79e811913ea291c51d863707c1010e37e81130162066c0938f3d05fe0b0c6ac8391273a20f441a87950f521f7442880430671046e013850f0182071408d806713d5071655389d5024a2aba08dc9eb169e4e8c1568b048183016c5ac850f00b6381c087801500b6018c00b8027062e0464386850f1c061b640cd81271e7a046c37b8f4b01822a0431b89fa8237046469d9467046a1f541908dc6821f016c031850f1c06009c711850f1ada2d840a5815914e607ba00ac063062e369400a805b062e367200ac00f002a0c5c6d84015862e4efc112831700b6018c0078017004e00546cd810f02962c92087c3ab11ba20f441a879510a228e49db810e802b366c38682470f221f8442880150586043e37e86c1021e20f441d87a90fba2244816919105822c0c0218a38821f4e743aa88dc802b12dc37e86c104e20ab40e293a30232046c087822f16462bbc47b93970da6210c554886903ce16c42d78014845f133c2ae822f0dbe0992138cb03075609c4188d2d911b909962ae8559099e071411781190e622c8c577831b0da642cc5544247896e133c3f388351082237428f878f20260eac2ac822f0db24e14a3c4027804e143c02d8ae718e632dc6568243a8b62882106c6fd0dfe31b20a2cc7f15ae052c633410582be05740b081050062031c1f9850a804f003c6674017801e009c00b8cce821b1f9c42083110d4621aa036c18902b9005e18b800f004e36c402d8027001e005c6b280631ade043403681451afe08343ed88551fe10516013800f002e043402d80631ade01b49b1870d028a083615e82a903b716ec42e41458dc61f541904017801e016c0138e2b002e01b4a32410d80da018c007805b004e4d8c00b86e31af61c348c887d30fb646bc91f87a7021a052c715410da8f250dc9b5831b1c763894708939a80db005c089800f1536009e0138017021a01b4a32806d002e044c08c850f14f104360368017004e018c18b8d33021a143c0e0410d9ada143c6ac853d1e42237441e883510021e543d487dd10a229241ac835b028a05b408689532392099c06890f080db31cc013801700da2854a2d8c8c80db0c5c02d8063002e009c03681db00c60c5c38b8cc70c8252bc2878247024e066c5108139083101b664381db0c7a) (ReplayFast.packedGroup 6 0x14ec59d4a85956614f45ed4a81824a324a259d4050966455252cca5904fd276e4ed8af30a762bda50fca1f1a1109fe43f888110b609fa281c8350a0529fe37f85668b731a7c26d44cd821229621fbc3f7078a16e40ea84cc94fb44246394a7b995a237465b4a77810201f412e4a73aa32032a3c5c2ab0f1529c62a4853b163929be2a086ec94d32b6c29d8ade94c313d43984a5d95ce14f465b4a5b863a518252cc3a90d2d295636e895f0d71294e2a48566826319bc09894e294a3072c4124a4d8b662172525c9c31cfe244a523c2651e79290e8008c7c91531abc4544a41a8721452132c265027229e2459c581116528fe333854507621a524f0c5410acd25764ae8b388c23223430842e98d620ba224bc0d9092d16c636685b083c31a440f0495f8d622782446c6df11191fce39b895e898313043f94a3b89ca049a3ddc6c10f75085e10b865884ff1af413f40658a92019251cc53f0dd9091e1348246909305d442447278c821c9a0f0c70103c101c6367807085b30a2c16c4a37880e3aa248ac6ff122928ce3349410946314f464b4a2f87de4f924f0c6b713c252a23b7c0750edd28b6258845c9137302c8008abe8aff2b2c2bf889a93b335e43168d7293ab27642a489d49457042434b4a0f941e14fc2a38b5e941f38342a18b4c92bb14dc59d492d941e24b44ae4a2994522b742a28ada9453151c2a48c94944f2ad42a48bcc86a712042418352944b28945a785431c1d289629f854716c1288e15589f2943f4aa457e4a1b8556338250cc6cf0d9a34620e7c6ab039d285e79b8ee11ff1284e9918ddd0a7638124facd570a8a352a4a5c9f5129528463678c5e9297252c5a54a0f925a2d320a2c1450459281e6198541188126a64d485430a9233f24fdc9fb16a615145a249fb8a8e15246f149f9a39a151c2a28b189287250c682854315e910a62148bcb0a862ab24fac5470a8a2cf24d4caf30a822be24d2c9a90a8e2692391c54b0e4527ce2a3811925051ef63de825e8e471ab439146bf8dd21afa4f4cdbb0a922cca4f3c673063d27964f294cb168127962a4853d1bd127862b689e093c710b49ee46518ca235f24f0c91f1151277e2d9832c93bb101c1ff911e93b7152429e8cfa8af312f42a6852b0a6224942bc8d0a93b32d5c29d8b3c93ab14f46f349cd9ad215046a549c18d8a19bc085469593821a524e5c1c3001e45f467b49c18d3613524dcc54b05b5250e2a3927c92371ba431c86be8e471acc2b689430f211b46168809d0d0a108a0fdd1f903f518d65eb86351c31179644e8195062e0e022dfc6d115ba150c65344ffa7122e721edc1b509fe0bea007c00f27150d9e96589fe801f23ac1ed86e10ab61b1401085b327fe003c25e85bf06ce0f0c48d43678b6618ac2f285e129ee0d9a196c3c52a5d003e1ed855b13721c8c08b948920f24e542a288c7085a0cb40078d4c93732f5c31f8dc08e4727fc31f8a62801f1b14337810b001e0c62186c577061917ce6398cd10e46321a2edc67113190f6e2ed850d07b618d42f98e191c8a1b2c31a8ccd152e0cb46bc45f38ab619a41ed863f1922156c31585b307b618fc6e08a631bae045c365935b0bc50f6e47585f303860f6a4d4cbc90a922aba4d2c545155917ce2ad862b0be619bc330938b179e2fcc5eb854524cd268e31587c2912b18ac49545db912a23aa1edcb9d17e60f6c5dc42798bb6132a0fdc1fb04f2095a4cfc6cd1c8923ae4758bc30c6a374a475c63f0c662fba44ac8950ab609ac362862b0b6653cc0ea80210ce2510c25e88a6912b156c2d986e50d8a00844cf889522b609ac25e836700a6229a1b3c6c5004218ac2f0871511d50d761ae8366933f156c2d980210c561794135899d8786217415a891b8b660f2c48d49938d8a16d49ff4099a3f202624c7c3cb12f721e44cd496f8d6a4ed42f1496184f253324afc6e1068e15cc398495d8a8a2cfa4aac54b0e35252e2a48ddc92931a5ca5a874e926313142bc93ec85bb0b74a994929816602dc2c149258d8e12fc35c491b8d8e130c4534911868a032a483c04904bd0ba635b82e90a1523fe00a825c91f7095c218825a91f32f4c2a292ca91d71dcc27446d18a8e1b42471c963091e3a5a14ac53d052923862a3853916ad1c8e191872291ab099c01b48cf82262a42450c6e911a916f626385bc821b0cc4a2a855d029604344504503896e140a466c4210cad21be1989157247e21bc2ac94b7028e1d3a35fc5270d7e049469f8cf71bae0cc4466935110fe15643f394b7028e1d3c599814b1b851afe35f8dd4887f085421f46bf9b8234fc4678dcf19ee1afc69f88cf19ee0acc3658b3319221e2e08c93568d7f1afc870863b06620acc36591b5259e498c43f887d022e1f9c3ef878b2721233e0928dd6919b1bac92c86cf19f121864308dce8cab1a0434180ca825f04bc8c245ad8b5a1b3435d86548a47267c2914125824a143c2938dcf1a7e3754378887f0faa3244465c9351785041e08381eb0069230646085490a8636e2460cb310a822caa41ec577107922de36e867f0e6522ce2bf80ca845f1ce41b4822e885f10bc459842b084e3c32459d115086e3c3a217cf11224e10bc88b48b1a7e60f422e3c41d0b8d1426a958508915f11b40bd82671fd913364c984cc8b0f264c2c344c99326132225cc9930971132e4c984ca8607)))) (q (q (ReplayFast.packedGroup 6 0x168433c8c7d064e3162164c281125616d436286e90c161314164925f233a0ae47d6460b8dd20c041408605059246740af85b50cd200544d582b902aa085c10a83a912564c1c44a86c50c961bc42de86e310fe013435c87e7106a097c25a8a710e4a13547ff8af885930a04302801505921ba436286690a1a1cfc271871a85931a9416482810b6a1b1492f919d05722f12164c6050d4a279425f85b51f0219a43628c510cfe0b243058221119a040c4b549e5958e1a92460c74511823e2a352c92b0dd2192c33485b517bd1816334892b0b6a1b1464286a513ca10740fe8605098a17a24f2c2811256321450b82ef0d4a279415086e906020ea444a92f50de221fc41a8bdb1919285e49582ef0dd20c0415092f5190a1a944f286e9112a2f6c50b8301173212a42148b111d363e2a5ccc28107960f0c15349e58d8a1b7426288b78aee22da352c92b190a0bbc37483010542225414083a913ca1a9497a86f110fe20d45578b9917ad27963748c850b6a24ac1778c7f0bfe0a8418088950de2220497a86bb17b62f844f2941e97c32f4c33b8be09733168433c8b98955f2ac42d08aae9927071c9a74c8d934a1a5457844dd89ba16840e08b5900d232da538ca7113b5322626a8c29283e3872642c92b0dd2192a641cbff159e304c7898a0c99033a6418a82b318c131fe303859f1e2931f6444880110fe1f9c6878d6706ae3682168d49b05a12aa62a48aa8968b1cf44aa43278b422d14198832709aa34bc25a8f7098f32ecc2d08bb49813198c3328c08970f30642a48ac0818303045c34c758d961bec92c86ed10fe2e1c461866316fd2e1e5c3866717993196a1e909089c305e4270488faa52223a62fc2d11e2a088c0648eda984b309460e4c5380e604924d5c221042d136626c8bf0804302e404080af017602f44d580208e8316ec33f8fe48043008403e87409233020403e80af01764aaa3a0c00b13a2246232fc7410746197a628c67f05a131069838c2a94c31b8453082fa97a30f5c80e865a971b021c6254ab995722f440438b8c89b313646d8460b8b7619fc3f8860b215d30d631587f129a504c61e08130916f1d0494a88b698571a1c34280ca985337843338c38984b199c6a64bdf8dba19fc16482cb0b3e18a2345cbdf17d10d0639c83410d1530866fd86631c790b2633f94ad2a160b2260dcc130cce3402605c6930d9a286459881c918211e5e36e866d0cfe1e5c1654a55897e1c8c52a47978f2e463a5f3c6631a012f7e3318bce97b72e2c3338bce8d331f7c39441ed8dd61bb443f86fd0d321bfc595885b1aa607b46a347978a4a438a30fc79721d10d2639b867f2a161d5c30f821f0691147e36e866d0b761d5c28f82ca978f12948bc4bc5898a44a25e0c3c90bcd2c865908124977b12243964bbb8cba195c34390e8974f1b441cb809c96d73ba47a043498ae60d220c3c15d030e06243984b1b9c62198c6f841019516298a01ec03d02012be657a8b09117a2c6a538ca97229e29c217cd07316d507c617c81f10069233657c808105f2233401a4859891e18023d9c8590a8e14f461a42c98b7619fc36e87b30e821964164937c974735cc3328c1c96ef25ac2bb8b71923e22da563c54d10792b16683854519fd22a66a685451ab121665628539158d1e7e2b688590f3e22a2310c6dd0c41291661186651b5528f651e866314892dae6fc8667188d2d96331866518411bbe7c884030ddd105620a841d0c012d8e42b87070ff61fb41ab4b5f8dd621fc4618c4c8c4316ec83487b30c412d6e2aa927696ab450c2314b5187da180259ccb3920912d36064912e96932d2471f4b4b8b8207c60f88b289693198c6fe4b47aa4e095a5a2c1330a8e27264e493f106460c9c66c4b3d8cd6427c1418656967729ac3318a9096730fe48254b358a863792598c6bd22fd0b6e018854d08420b6a597c6df0d0a4f2a596c6fd0dfe3592595c6fd0dfe3582594c41b213d0e4e20f8392964f030462186671bed084e1098b16945b01f404180af017a28b2591d2cd02352c8632189dc94731b3c51c4b1f87561bb258ed33b20e12bb658e8aec962f16ec2de4625982e189249ed00307f23ba458b45bd927a16f401a4b1d82862c5e7a083f91e852c5601883d296232f9424c8bce961b12348714a1797822f145558fb5178d25164a28203142d2a2e5868a8a85df52b417782d095db2bb47f14b0f80a60f42586c49914d52c162aa8462960715444c64b01aac61ddc0678f1095ff2bfc2f785f122492bfe85c85ed21852bee85c83fd21790016002865885070a0c1114af98cb2196c04182f895ef465c82e83808b2f165c8b049398bbe24e2579c0b515e52b3656681bb23aa12c2579c0c503312bc6a0f8bd895df11fc08d45f9a55a0662000c03b00720002039c0730bf12bb620183f91fd12a9655284070806446a4eec9dd15d91d7e3af92b7255d0c7e337831e95db44ac1fe912295d319044814adf893237f2566c0c924710bdea0e82f6955b462c98a4aa5a256101488b48a5914a25ea54fc5410a7615245aa4a69958a15246144a3194d215245184a999532152429d8ac695332b0c29e8c2a952f2a5c2a4853b16152a5e6a3853d160d29c65388d8b0a7a2c62549ca9315be14e456e4a938a8e14f46524a8f95d6151c6584a8d8dc21e42470c8e11c0a14f45a54a878a7a) (ReplayFast.packedGroup 6 0x344228fcc3d0a82147a152c56b0046143442f8bd9171e2fb45e98bad17420edc15288a59e5a247242fc0c10df6496443f87590f224dc45ce479196fe2de45c0854526551d665e68bd50a8a31d22b5c50d0ad51a566658d1f1926311a2b5c56b0046390462686950eb21e441db94ff19451e46a7f8cb08d2b217c44286eb29fe3e222b5c50d0046496443f885b0ad61a549b887258eb232b41db8c9e8d2b496443f87d505a2199ca0f82d10a8a2b149ba8ca88ad7496443f87d50ad604cc347d4f9283e2fec2a28bf88ad730dc61785450a3f2c9ca0f44d5aa5628a21e1d3710f222e6a1d5cb8f17da53fc5d043a5885231d2194cbe3179a150463a42e9a83e53e499c42d199364dd467f42a5971e2fb491a8ba082671994604866314a22fe208fc28907010186a9883a4804704cc0118c85023e0a942d98f8100c20f0c48c887914990a9644a82a50de221fc41a8328854b32142d9811f00c219c48ce86e900460b44a1482a50166056c52042d1898a005433886e904be40444dc8514823f3214099811f0b664c1c4ce8280823f047c3748c850cd20a041d58514823f3214140892b004604cc44a851f0046321414083a90dd22254378887f0faa20d4099892b023e135436283090d1e22ec3f382a10b6626642b582a905d24bd45ce8bb105a2280447c8e1c85d3183c174468f91522efc34a94171845147e1d4811f23ee1356378887f106a147c644411f87521b9436286e90e0a30a434d8bdb0de221fc3ea87e7106a135425a86a326f222ec6128c2305a222dc08f8c328c53071c84245bd827a0bd2234c0d308d114d633a947e892b4c1c1408993061d0cf6a0c8d4c85a34fe4191821505a10ca644a828107521c0413289230e490556373854b11720552193c1f505f50c563759259133d0c3e1e583c31149085e9f58494832316f401a86b707de142a0c5cf5b04163dca0aac54b0d1d008e0999307050216d401183c3131d008e011826a823f199c62640238502008c09985b507964c1c1e1897a804704cc98388c1061e1ba40c8866905021cf43628315053a0c5c2da8b45042e047c983830f131a24ac0aa864b233a1b9463f815f06520cf41b486550c52062c011832686531cf42ce837e862b0c5c12f878907090c3e39e833f1d2e238c3f985e51855064609986690d8a230418b82810b6a2d1410b8215131a14d41d4892b112a1ba432586e511da047c1b18375053a0644378887f0fce20d45ce8c79155e0ab4491832906290646140919d02be24ac374864b18fe0ea42da930702662254378887f106a064416a8dbf096a135410ecdc100ce29e20c8c6e5024e18a44a28655061e08742ac819091db0c5c39e825f0f1201341c082d305c5233619f86e105c1230639e828112561ba4460871911760a048ce943911e223b2460c6690d8a2d14374892b050222ee2da86690c96497c62f86810d063b6c111865c8f6b507c5d04791a9022e523c5cd09049a34322ffc5b518fe17fa34ac69b193e32b42a286948e4b358c2d08d588e034e4c65646a59f161a6e5ff8667193d180e08c89651f421baa28fc69b1f151376367878a8967046410042efa4ca31aa099c13305de287c0998c6087570bb433f86dd05961e4476d41338d9e1ba4495864b05020bbc8ce925f075216d444a86c50dd621fc443883510aa04cc8fb82b9075637846e094051c1d0eae9d584d486972e742598c9e8267225436786eb10fe1f9c374892b0c960a04177919d24be19a42da81330d8a1cf41d584dd062e2d1415c82170a3e0854302834b038113761d588950d9e1bac43f87d505de0f949ba8c3928f62b3a1f2cbd728f62ada1d5c6cf0cd204cc36283ab062e2d1414082ef1452225436786eb10fe20d41d484dd19590eae17788950dd621fc41a8c91193e2ffc51f8cac85df0f9468083e5112a1bc443f850d05de180c35286bb075649946a646a59b762d0444a86f110fe1f54382888710aa3c4c545858c8c070f942868df087cb180c28683e51a2612cc67b43e5912a1bc443f87e707ca19c409983170dd2440c1e58b47042a143417786030e0212cc495864b1a7e539487686a51bad1c0610a892b0c9635b4a7290ed1c721a9618d867f15950bbe6308c9f0dd20f9433c88950d9e1bac442881910fe1f9c09983170ce232442da828112560bbc24c8f810752192c5a3840918e608541ec94e50bfe334233cc50d1981180e5d488950d9e1bac3018bcf110e2154a028bc28c0714345f243e58a1a12a433c88950de221fc3ea83e50c061a9438083ab184e30c424c86e91f160c1474d47018a1a2b24616854911762822352c1c726ea26a43da460398364dd464143e58d762254378887f0c064ce441188c105020ea46608ae717fe327c24c83e48c071c046608ae717fe180c64f4679912a1434374830517b612a42148f8b11822c4474d46518dc6054a305c9ff17523c4c55b4605a6ae4d1c1568ce0869753943288c80864f3ffc4f5430f93de2bac99b8b5286031bfc58542c9829632da099c6e90c0a0b241938133002a1b147d2873f264904ce374860505920c041938281125619a400a82ef0b6a3f141e283a9260e2254362821713560d2c10a8c85162e0aa4378887f02661f9c41a8c65061e31e2193c281002a0f144e0851482670a04334860510fa455c43f883505920f141d489c90266)) (q (ReplayFast.packedGroup 6 0x16b417c85410a922a645648a550f5d1a56152800f29fe198c5608b870402044c5024693854a003ca7f86630bca197c1db8b808d1f003c33194ff0d1e1bfc7c5854915411a3e5608fb5183d18b63318a290cbe0edc5cb45f78cc63ed4573456795aa3ed463b44ab854a010c2558663001e53e456b8c670a92189a255c043054a2ebc37f800f15520be63318f8a854b0a9417c952b09aa143499c42f985f20a9431d84ab0d9e1bac43f87d514a2008c35d851f0ab512ae62a8be729f10be6152866329f20be425584d5267228c43638a550bed12ae17c85490cc60a94a7c863b09aa28c45698aeb24b221f44378ad485f3198c152863b0cbe0ecca0f94f900462a02152cbcf0086008c33185670c5a0be434984ab17522fbc34793c90cfe30d415294ad2a1512ae37484aa8d27008c813468f8d1e2fca2b3c567134a143421445678cc6507c32f83b30d261d142b346938046049467c468f8d761ee232fc6bb0e3e1a4c348929a8bef198c01186bf0766017c286892c87f7506460c42efa3ee1aec43f83fb05dd147e28f8cc688f31f5423c8c828bcb29a42a285471585080610086910d3a4d5a16dc4bf05b515ae54f895c8a471b1c5ad45098a6e2a1a259c5c11651041e260810687bf02bc2f242eb8a7a148a096c74f025a2522168c96105f5069639c8b2e81830c1417040438046010c0d280c083db1b7c87141a58e721ba400794d1186a1b7433f85bb295a1cbc32f86590e1e5412060c02301821a2c0f6842905a1030602180c11d2e008c0d282eb29f2010c06081ed12c61564660874715cd0bae28f82b10cfe072c15682eb184107b602188c70181069602180c10046231c9a081ed034a1bb437f8d7283db2c6c4b185590e8e2da2060c02303da0304214868b05a33e2c0f0c6ff1771030602180c103da0b441ef81cb03c254ac2598be708cd12ce02180c103da0b441ef81cb269d0f7e02180c103da0b4418b87390dd2008c2b584b307be417428487411421142633685088ad719b428486c9268a2842284c51f26721aec375887f07f60bbca75820d0dd90fee35d933910fe156c0619339279a3262168c023062e331c16893410e721aec33694eb16560fec6b986ed0e0e0ab450c87ed0cfe16ec28343fb8046331c5b48d1b0d9e0aaca2e8b3a83db0304021802307f61a2c18b87390cda04cc4d281ed0f1e17da0f6c6e903da14242b687570c89156e9328c688a3f198c64f45098dda07b4724895487f70fec011804301821ba40a684b3868619fc342805d0c8a529c44e89d087f7048402143c38d8e4e1a060c02301820f0c59383fb29f210f6a7f8b8a87f74ce45ce8b2708110f0e02188c70182008c1fd8b27087a53e421494ff170a2dec5bf86cf268e030c37583c3021229645c0443d973a4ce4204cbff0392488a1fdc0c10086008c59383fb087a102428486c714aa53fc54c84b28a132694a7f84b396fa29fc5bd443d80462c9c21e8b9317222e5455186ff14a510f60118b2701822ffc0e4850d1452488a1fdc023164e03041fd843d29fe2df45c48b7f15421bfc2a487ba887b0fec204c023164e53e406043fb80462c9c1fd85f717262e5455186ff0e190fee060850d00462c9c51483fb0d221b3c60543fb8dda488c37f81c917ed0f0ea7f86ed0dfa2e0a060c02301822fa40118b272682331c6b9891505d3071c62140c180462c9c66380c1176e289c55a86ff096614345ea40c18046010c46389b5029a0c6c50c8d731a3638f494687288087010c011855a80870ba40608043074a53e45f943a58cc637fa174c0c100463902060c043004603041d582e90cc60e9434543aba682507c59d86cb0562517c5b442e9a83e0ba42144377a3ee198c5a086031bc10b465b492a91c290306060813305a10be62a48ab685a3010c01182d100460dda168c2f905a20e964278d4c86ef496443f87d51296507c158832987f62da2168c68b05a10be633182d1a9f22694a0f404380863342099c6c70265010e01186e92052327c17c82d124b2221c42a8885103221fc411885b1982010c64842f985a2327c28686cb102a32b2168c023198d04ce3368b028183008c09982d101820ca417c800f29fe53e45c7432999a20306168813301820ca4011850d001e4dc41d2884f1832003c33182e886530b440998c9f173a2ffc007925910fe216c9998c908087198c0218376818304cc007925910fe1bec168802306524dc41d580c10f210eae0079371164e1a3a194c329001e217c92c887f10b61c92194c00f0d962fe440a8bfa85a3008c7208133001e008c37d86cb24b221fc3ea8c43164e331c37682d10652505c4e642d180461434007925910fe1f543ac8b27283e27d4a0b8c9b0a8a32a2099c0230ab604ca152d3df188504ce15280230d760b4409980c107561bec92c887f07861bec5c28b7f13c22dea099c023054a0b4409982f904e21024a7f8cd0881307845038467180504ce01182a505a210249b88c9f0d960b4492c887f0faa04cc42d93710df64ccc5378c8e8813008c15282d124b221fc3ea81330df610242848bf88813008c15282d124b221fc3ea81330d961bec537851e86ef15041bb84990766157421e91950811147e2d585dd17f90b46168832907550b4634a925910fe1f5428f82d1185d147e92c887f0faa1b2c37d851f0cce29bc2d58cbd104a) (q (ReplayFast.packedGroup 6 0x1e2a180c6fd06010be64f182650c090bbe0868e1d25522dd2106c13305f20bbc2df80a506ee197c1d483a5041a3e2a1d2c739062e19cc2a7841d264a250437a86a70d52024432e821f0af90dde35e8cad18c231cc36786eb10fe140c27d8cb685f3043466842ef814a04341d28cd0826704cca7f8c1327824d3a099c133021a0eac66880a509f608346598f8a826714341bb82ef29fe04cc1fd42ef97fe0ddc33285bf014a0bbc32f82f907521b3c37586ed110e1bfc106885518de10748d1894106724884359801d16790dde08680a506ee53fc1d9879f0f660fee61c8603159d0ece60a8c3b09ba2b421bbc10d014a0ddc1d2c79f07490eae3328bfe874b2a4c3788cad196e21fc25b883504ca135a1bbca8f1f1231dc37f8b5e865753fc60a42f997ea313c62d86650dfe1e72177cabd15aa2b4c56e8ae10cca1bfc51c42b1a9ce14d44874165950a150c9af4133987e150c567410d85620594099925910fe1f540868a510c1504365738cb71982043463942b182ca04cc6868afd1a2615743a342af9c0632dc660855d0b110596052866b24b221fc3f387d5083a059425f87cb295615640a385a50cea196c10a8c8119c231cc5288bb882cb04cc0b280a5098a496443f87e72956051c43d8b1318e64aa46ac416592862bf463086031a1104ce05281650aa619ac4c681330dd20c1409382651cad059637d925910fe1af41578857014a1f540b285bb056214f42a382f904020bbca7f8f1314090bbe63582ef18d90be692c887f0df6029417c94ff11360bbc60642f998b2315c177c4bf03f90ac60528afd04022c4a0fec1fd1ed219d49fe4201a4b221fc3f3834d29ca19d410a906882cb1bec92c887f0d7a0abc42b87e70faa08042a382b105de254ca7f8f1302ca21ec50242ef8df6496443f86bd10ae21f46568c7310de2972158d25910fe1bec63094ff1822226c2d68c048403171457394ff04010abe332925910fe11e45ff4201957e2af40e8934e814b1714100863b014a2f3a100c201004e070c9a7802703862f9c2ee4201993e029601381c3014a198c48d85dc814b409c33180270386488c2a49339145202941008aea854b0ab450d42018d8e009c0e1925324462b9452a8a30814b009c0e1866324b221fc42d85d50766177456c4027804e02940118df6814b0ac4013802306564d0417780a5054a003c100941f055e0be41bb811315122cac3ce4377801e2d5c37e8f8a855f2db40898a94854b0a94013802326821aec15780150cda346c6b986ff16c50abe013802326820abc6218087119e4dca052c2ef0046009c15882af06ee0be40528d7286ef0a941778023004e0cac1bb8e41001e009c01183aa86ef009c0118d1b221235ca195c50d05610bbe0118027198d0ac6013802312962282157c02700462da2152c0430046009c6d542718e6e09c2145c015063109c63f986e118561cb46d78571122104b61db84da804f04b41578027054a09c4007828b29f20ac437f84291f150ac644782ef0cbe1334100428b801e31a499c862684e309c4096828b1682008c1d2832b0562029605280b116750cae01382f9958e15dc4b58b7103b50a2e011851e84e304b4152800f00864964138888910020be4195800f24b2222440086cb05165064156945d149d0a2e007925910fe1e8c36580231a563fac14587050cc2005412f808502da044c51e432b865631ea177ca971f161bf46a342af8a1a009e01391f7025a0a94007837707f60abc17786f086ef009c152800f00460ddc28f432ba83231a2157d4f9040204645e44027825a0a940078043055e28a44fc94ff0bca19b419589fb081214f42a38dd9004e0c6c42244098e0a003c5838b370f5a2a3433f8b3f09a6248a195d25911122004195854728323512195d25910fa455c36587030d762c1c59b82ad218a10fc268874c855f04b415280230656003c15783fb0812080408c8de31a8a1bfc3dd89b51bbd102635d8ca30ab621fc8d089b519390fee3138b06855f003c5a0851f1bc235346ff842d02320aba19ec1190582172c7c7432b854a003c92c8889100204b40218271067a362463d90cf1a550be633283fb16c909c692c888910022c64a0c8b06825b198c152812d29f209c417c85490a76269421486e10d262ac217cc663025a53e4152800f0cbe0edc17c8627001e197c1d4820102121a5ca7c8f8b0dfa2ed217cc2a5001e189c5d94271825a0a94007866309561774a7c827105f215242a2832b081213542b345cd8b76229a2b3c66329f210242a4866d054a003c01186f110fe21f442d91570b9a2aec21fd0c9064610fa26ac3a90a1a37d454f8a2b218910262a48aa6865727ec1958b0885f3198ca7c800f0cbe08041d4810905f21a5c8878f8a85f3198c007865f076e2bc2096c4ab054a003c01182f90812159c09684d48acf0a9400784ab0812198c011865f07660492204c6630ace17dc31342f989560a940078023081218b417c812da67228c43f9856d02590be6152800f17261bfc17c44098cc6003c2b384090bef15241958aea8813198c00787b484e3198c152800f0d1e53e413886e10bee102499c8a310d271c8c4af89248813198ca7c84088bef198c26a92230cbe07241db8bfa84e3198ca7c85f715d609c42a492228d1f198c152800f00462e74a7f85dd0d1e1a4c36386950dfe) (ReplayFast.packedGroup 6 0x9fe3af80be83cb0794a6a9365180107965f594d5188904c6374813100450526751816a817f2ccc6488323017e37540f28027038627a435d874502921c1c96986ec829302fc6ea81e5004e070c191934f19ee09fc3638dbb132e198433186671b9e309c0e981d50b6a130c19e86e11a7e11e435c8dc310f2052ca218fd30292192a19ec0bf1baa16f46eb4323817e37540f289cb004d079605f8dd503ca37042a38603017e37540f2800f064633da0f2c1e51b9e0f144d180bf1baa07946e783c50502070c9bb936e8663151c301427f817e09fc6ea43239b82046405f88e71ba909fe9548dc083cb02fc2e281251baa16fc6eb40bf8a1e0c8c53181e51bae14446e584ab0e8a37045998115099a370c2a7827f09a2324443080be84ff2ccc6e0827f0956373c3a28d8519220d6419e87fa864714446e58dbb0a8212ac6e786630d7a1d1438387dd1a7e324425588cb1b9d09fe0f28dd704fe33dc1988d3e84ff34fc2558dcf03ca375c28883231b9636144798c910c560ab4531850f1b82045c9d1853f04fe4a0c6e18c2709a20e3a255c4ab14c5142636b85088957324469f8511055a12ac0f287451b9614746c2873b0a1e37044c881170a7e190494193a3232246dc6e187db0fba1e9c29b8b33184e13440b6843b1b7514760f2851d1bad12ae0f28dd7192212ac17e8d8514c634fc28ec3230a1e0ab46e08117277912ae5318cf7192214743ed883b0a1e12ac6e045378d821d1429f93a30e0e370c33385b5040236ea255cc910dee12aa28ed0f30bc907960f28d3e865f14fc08b83210faa20d42d641e583ca173c67b41e5824a17543208dd30c562f0c2888dcb19221b5439a8a630da6079c09289950b961f643e98865235e1f7c39481e506360cbc39787310cea15642bb85810bfa4eec6e1869f0a6e1474620949308e203343a845d58baa17962878dc08bab04946488a630b961f6c41d84ab8a22372c29f84ab266d173e5318b330a22372c2a187350db6143c6e0945b1b863244a3387d510660c846c245cba322044c59945bf9a7e213c5e145bda7c634fa19ec8350faa40042a3833c8b5b0af4351931a8a07140c6d543278d6e1abc193458f8b1e50ea2d2c6b10d6e1d7c16b850a8b3707540e980348003000403542d18d5a1ad416894408afb222c0a04287836618320dac6b9036a040c45541cf850e5334309860905aa073a2b8c50f024d15ae61b92911951159e03e808308c114f6202853c817f150c36087070f52527c05f81668abb005408d825e838b21fc43e884122ae0ac2068c0d1038912ee0938f3c87eb0fd425d455b8302060c7d3453d87fe416a29dc01b162914d6385922e88ef42e423b90be8a13190437c450397d20a3c62144dd93da4f8c4f744db898e4f9428584870b05104e5b5900307ea166c803437f88260dfa26ac6e710f216f401a44d38ce207541e5910289871acc7c084c289a3153c30c44cd9fe246ec46e43bf8dce0efa264c72312be1322259c2b7203d12ae1d487c2813306bc04c4479897e153433485b5124a0b6c3d28878887f17842f18053099510a61e083c910f1106e8d5816c882b051c3fe4413a5b60df213fc66504fd039e04880e688230c5c4664409851e2ffa0e4c1c924122e2a0e4c1c9039a2e721fdcb5509510d5e1ab89f10396280a1f8c14b28f10f9633683e50b9e070c12f8257010a08540b68ea321d90f963e987db247e1e9c876816d042a02148ef43bf856e512a1d9c14f09810e9e384871707090e962dd83ef08360efc1d343779c6e2b7c6ea432b953e0caa177c66b1ed21074177427f8df609fa1abc1cd278509fe0e6827e865715ac2848b3484ff1af413f43258c8601ca18ec65520d1092e339824b004d096e040807d04b50c06192803485f3155425983bf0836090423142ef90b2195a167c41b00690b26262833884ff21c44b38b30845b47c41bf420d88fe4c52100c66b082902b60568bbc83531dcc0a2c0331fbd04360ec8042814b4714a5687f080bf04340a281a9014a0b1c089805f14ae296c52441a980be05145928a5b1625029602f8145014a2b9c36786eb10fe1f9c6438c7308260b2443a414598c2051457e8ce1014a13ec68680b11469052610a91c4828b017c1068225028a080436786eb11122004116814914b6242c6be41498d9e1bac43f887d0fbe0b1c6998db30fce1f5478982ab0d9e0cc4a72887b27220b3c0d481491e621f02116c05f0d9e1bac444880110fe1f9c9a781c3014a19ac5928b13002a0d5a100c20124b23492100c20119c20fc4692420180be33ba0a2c05f014a3e24375887f0fce31840a282ef18e621d41648ae6828b322c633822d028a08040a38410841b017c10686eb1112200413f94ff180e0d64611427f80be08343758889100221fc3f3887d014a1714630827f028a31cc18e835884ff1f9c13f82ef882631ca13fcc8b15ae319c52286fb10de290a0a2c1451915083636586cf06563e22099c67f0c41017e02f810d8c72171435f405f821a04cc02f86c7014a19cc2aa918f19a234949a781cb17e5017e099820d05f20ddc02f86910d9e250c7c5405f86ee0be417780a50d7a1bac43f805f1c06215c37e86ff06024aa46a9405f8ce610741d282cb0752017c507827e86ef0ddc3678a1e86ef029417784fb0dd6181443f81c10faa45dc0e585cb07ca))))) (q (q (q (ReplayFast.packedGroup 6 0x89411490a9037a088a006c00d0ed602cc05a80b710d23bec01c80db0b9e42f4066809f0b5e023485b90bb084a3b6a006c0af1ebe02cc05a80b710d23bec00690bf0b0248a492087e302863f0c27c90b90026524c06840af816602d405b88691df600e407080db001a42fc06e86b10d6e16042e790bd015e39dc07c8259201e05d407780fd03661dcc1c3810721f207740eb85c50bbe089485b8437013e52c41dd410781ba03f40d980b3016a02dc4348efb00ea00e407090ad0b9e42f400690bf08da16043e78b010eba09a41319233218642a41118653044a16bc85d40fd816602d405b88691df601d401c80e1215a173c85e800d217e11b42c092f520ea1f3c58082310eba09a41319233218642a42d785be81df038485680b3016a02dc4348efb0b02173c85e804f00a24bd483a90b70f9e08c493c809e81b7003406e86b70b9e42f428b80ef01fa403c29687150e32153c06d8efb02c640cc7af80e1215a041c027805125ea41d412f90b7046210dc5bf410781ba145c07780fd201e036c77d81631ebe03e4006874f025503f606e80b31a1503be2e790bd001a42fc2368581019a036c77d8075206603848568039020e004c85c81a709f23f0c0f780ef201e03f40d88089216a23543b341ef807201d43cd920524821db497e87cf051a02220d8c91f01b9069e0068013217242fc0d1c179021f13e47e14107a066038406d8efb001a42fc08380a70baa11a485c80d181a242ea083c0cd0b9e42f42c0800d217e11b42b2884b105a128a07ec0dd0d621adc05a8e77044a08a407e400d801a42dc2e790bd09e242e405b80b3016a40cc4348efb086e07ba006c5cf217a003423584f1217103f6a6490a8801b03742e790bd001a13c427a90b91f8603f47b791872576247c80740fd81ba050c7af80f90c29003685a80af016e02d48198877215a099c06d8efb007201d406e8581019a13c427a90b91f8605dc006877d0eee050c40b92f51ebe524c0d980f9115642ea06ec0db1df6173c85e80fd217211ac06e8581016e02cc05a80af1cee40cc2ca8877215a069c0d181b103de42dc08385df217604942c18517021d07be2e790bd019a0fd441592290fed06c68569075007a49e44c54107872e165402985df25fe0ccc09284ab07a2115c27a9415020d069e05780b701ba02d407e90b901b640cc43b90ad1df616042e790bd084a10ac21b90bb216e0e5c0d3924106d63dec01e41a7884a037406d8efb0b9e42f421590bb086e42dc1cb84c3201e0e8c05780b7016a03f485c903310ee42b42358e7709e613d435c8fc30c9e05c45b790c281fb13c406ec5cf217a02dc05980b51cee42fc23680dd206621a40708efb215a004c85c80fd034604be27b84ed025d068e2c085cf217a0334840836a81fb037400990b9016602d405b85cf217a40cc4348efb1cee10ac85d81ef07ad004e05980b5016e173c85e90bf206621a477d803901c242b42c080fd2176068c2128437002642dc861839704d2069c99688211ef64bd20d3d0bd086e42dc8568225046208a404390752152014c3bf85df21f22ada0d1c0fd217602cc05a80b70b9e42f481988691df601d407090ad08da16040d182292152194c8618269048e3d942b08e65105d068e05980b5016e173c85e903310d23bec07090ad08da1604441876b245249041b5803d0fee0fa485b85eb0bbe191a07ec5cf217a40cc05980b5016e21a477d846d071a173c85e842b0b02033420788032571037685f80dd2172036c77d903301c2034423490ba81a3038485681b10b9e42f42368581019a004c24e88292466220c11485ca8027038485680750b9e42f42368581019a02dc05980af1cee109421b86530c9e42dc85483971db6098c00987c1242a4a2c92091f5137a00f40ba8fc300a6403c07e857c802708a41318219034e068c0099075115647ec068817502f2403c07e8fc28363430c30280750b9e42f42368581019a09a424b8827103600dc1cd8179216a16e4807403da5ea00f483a40dda17e179406e90bb0c0a09a413185cb218503762e790bd08da037441588292482207430285810b9e42f4133826904c642d486181b11df6103485b818d06d5103620685170a3219ec807436b90421f3a0d8d0a90b9e42f42fb90c106d641d412081b08bef430c2e790bd031a203c85b40dd8b02173c85e80cd093a10ac77d80dd2a7242b22f2c6030bab173c85e90bf08da1604066807509f23f0c0bc85d488d300e485685cf217a11b42c080b5085611a47c1822504524bd487490a88bab206c3bc88270a2e1274212842b0ba916062e790bd0b02101c86045d58b3e42ea2c0c5d50b9e02dc2f286070b0117962ea80b70bca17dc85b916b0bd613e47e185fd0c0b42b407090328bfb17f4301cefb01b7036c81945fd8b9e42f48618269217e11bc0668075253226f22fbc5cf080642f22f2c4f10bab2bec2e7c0e32065172e32990a88b7f194c85d45bd89e242fa2dccfc301fa44b21eec3dd217516b627a8fc28b0342f457d840322d642da25cc0570b6a01641108f71079212e229bc34329e114a67ad82031ecd147608182b88837150c089841b1e25137e15f88630fb6174c268c83b0b71130e294949c8957137c1e944798a8616321ffc07923b10e3e58e83ff080e41921accd23067b017c68d43238a3221220f2c1e5173d) (ReplayFast.packedGroup 6 0x42dc009802d0eb651b2016c011216e20343c287f7010e42e2000c08500ea004485b80311ebe004c00680cf005a058c8078001090a0e7427884f90b0e42fc7e18261006e03ac0bc918723da1d8423d921f218611648604001802242dc0188f5f002642e446d80010eb620343c28f09015211dc0d685ac805b033c0188f5f002242dc0238013001a010423e85a3005a236c0508425095d00b602080311ebe004485b80470f1a13c421290bf007a022a008c02d00223bea02dd2e900d5010685e80d300623d7c020801300b642ec21590a101421dac57d9217010f13c401b90be80b7004485e90b70026201201ec76b242e00de0188f5f002613e4051402d889601341cb8013054e546c01e401180623d7c0098011010e13c427c90bf1f8605e40d691870ec21f8a008c011217a110c053401181a6027c85c846b00623d7c020839700263dbc0358783240a1d6c3ae8765101a48cc41883e3002202bc7e184f5217e40cc016900f02ea058c72e8e290116225c2678517084a089492f83cd00b6317a016c3972172027c069801300623d7c020806b0eca20c4235875b101a0f8c00880af1f86061427a90bf09de01d4041800d2846034424480cb005a098401b90b481a342e4235801300623d7c02080d300d61d6c40683e900ea430c57f90c101a242d413a803681a3004c0188f5f0082034c03587651062490473b925d1d1242b42eb849716de04942b08a66815f004c7b7918708d64aec09a900f217e4b14261409f89262bea043c4f1217e021c242800d013e167c28b80af027642f2057c0311ebe004c006846d09f23f0c270849b015a21b477d409f890a110c22590bd1df6034c23680ad013e3f0a056c07500623d7c009800d01d605e48f682610b0e40ca043c4f100623d7c01d8013201e02b42128443089642f404f8efb01a63f0c0b18087011502b61eb8397001a167ca1c874f1dba48b41e783cd0e2a42f402994af00460dda053c47d001a12b2051d4951f85026e28c8e288063026c01840a18fc6033c0a84089891e032a043c749257500c60188126807f100c05f403d820242f2018c031217a00fc287803c807f00c485e84e7216e100c267801314be00fca36875b0eba1e14403838907720ef485c80110b8a04942788a6709f242fc2b081371f8500f627390b70212004c2198435080628547df8a64806312a421284cf0026139c85b803f2066083485c88db0712202c3b287e300d63bec06a82492159004e819800d002642f42d181bb0331004e0189033001a004c2ce8198802700c40099033030205fc0568fc30336050c9858e6f1ebd00c601890b908d6004c2499033001a028c2c280ad032e021c57d80a10112003481980a3015a065c04380a1014e1cf41aa8e77002600c485c822501e6094412790ad25ea0a4401e40ada06605fc7e181431ebe026e2868126810f028c2c28031217211ac009849320662bec06b80870113026c9588425009a127485b80891055021e73b800d2066004c051819301ae1cf41aa8031217211ac12880f320ea09141278086814700c485c9033001a06640bf8fc302fa403c03b8181216a05bc8c5819b15e611ac00984931cee2bec06b81431ebe08e49278e6f084a214c856824704ce430c408868d24524352043d0ad25ea477485440318026124c8198e77010e00c47af804901460f5c37185bb02a5028e927804904724c448b7408787c23d7c018c143021d004e01890b700263f0c0a183e11ebd00e60068198802713e477d903302fe021c8f48f5f0082508c80781630072050401480af01a6124c85c801321762bec3db4013a06605fc8f48f5f0082508c8078163028203a4017800d015a42d40b980a3215209dc00940ad82fe0504014827b06d221ac19b8b4d0dbe1cdc05640879df600c485b8039010e3d7c1df82c3206605fc0068e7725b6065c288850d06aa0da40db90b50c3a526400782b5201e43040b1928521521e04a1380270cda0cd2043c031010e42da05bd28f0351027e27c8afa810f03d430a40398072011603380be807340cc0068383217e11b404390c1006242dc8568efb01a601d4249803915f606348618269008a16140d187b10ede12841129075084a177c90e40458332066c0b783550abd00e601c80d32a762aac3b187650fa220c424f80450945021e20380be808b1614043819b06aa0a62018c4031df610dc1d48493206600c404f925d0089027e81980af086e034c03a8e7724ba42d405b8225013e1dc4919883123261614449837906e64b6c0b7817f23ea3f0c07d8143047a3d7c51d871a816f40cc92e90b5015e10dc0698075001a02dc4148827103a0a8c130881b006e05dc0b990bf101e3f0c1ee900e816f464c2c285f8808b42d403f80810106403c854845d061625c2018cefb215a011440490ad1df6011421b83a9092600c4041845d1311011621b876b103e20ac441884d0452430c85486532aba42ea018d0ad086e011403a922924821f3c1b592f5016e3d7c01887f7217213e473b8fc3019a091c8618459070e131c27b83bb0b8a06a2066c1790b7900c67af803101ea03dc7e1900f02e2091c86184590fee42e205bc1431f861fdc27c90b8815f11bc23690c3112242fa044d2291e11004e03a82230ca60894861808904ea2d9a006d03301ba02dc05980b510d2038477d90ad001a)) (q (ReplayFast.packedGroup 6 0x346a149302819f09bc16040cd809e27da061d4250bc502be057915b0ff102be3fc916d0742179a056c5b70bcd02a68ad927f1275028e6078b9116f607345d2403b86ae00ea050c1e52135027e2dd87e0813706540c9834105da032a046cba71345022e08a811318ad016e39c86c50cfe0d043ab86dd00b5015e6398057196e026c656824315cd01961d880be80b31b142ed40578116015c046805919a21b2c04d86c50cd2019418b8b45236a21fc41a8cad193e15147c6809f0146330204fc09b195a015c64f805919a2022c04686c50cd2019418b8b4519821b2c8da888710aa10d4a18408d813632b402b8c9f0a8a01640468cd080cb0164668809b195a015c64f854500ca023634d8f8c80cb256404580570046075402c8cd10b6a1b142f986752806222c04f4059811619a402b80230d8a256402c854b0e6e15b43ab8ccd00ca26340e98b9d03aa321c63985b109921b84630406580b21cdc2b68757085a026c6568057193e151434d8c730dfe13fc3764059811616d402b80230d8a256463980590e16131436f8577178a1cc43ab831b123e333429986cd081610840328b9d03aa0fac445887d0d323182032cae718e61bfc64f808b0d761a6c5ff8b1f00ca0ea44d14059811631cc37f80591346026c2da8cad00ae327c2a280230d8a2564456830d178a1084081859b0d49016604585b500ae008c36284c50dbe22b40da830c80af13ec20e808b0b6a01642a786c512b2015c1e483c1098a222c100922b0dc61ae48f0851c8117331c0458cc1204e02fc04d8cad076a1bc443f88350d121c047d28c9e811702840458cc7013632b49ed80c3193e017c66691a1110e215443f8835011a33444198a21027229ea046c09b195a02341d480a384ca4e3a045ccc7199a4684443885510fe20d404d8cad27b6030c64f853f0b0a1ba40458cd10e7e1bec4618bff002a02341d48701098a0bbc3549324811b026c656853f0b0a0b24157408b990e026c65693db0186327c02f86e7011a022c57340a1998e028c899809b195a331c06186f1193e21fc41a85bb01520ea438084c50b8e0282054c09b195a331c378888710aa21fc41a80c3193e14fc0548873076a12d419c87008153026c6568cc70de22224400888710aa030c643895715ce4724a188845115e0d6a051c09b195a331c02f800f01861bc464f80a30752221c42a809b195a14fc33594f50b76334405382c9196d029e25b81c48147026c6568cc700be003c378887f106a030c64f8701098a20cc2dd80a183fa334204dc0bf0a1a330404d834a813f318464382c50cd216d433a8659042a22f4639409b8cf2027c663805f001e1bc4443885515ce026c65b86fd0f3a0eac00a85230b4e0234668409f878a268c2da828100ae32dc2868cc10de2221c42a8ae71fb645342d383c319a1026e04d8661097e2b9c2aa86c70756017c7b48c730ab2027c2b6898d1265027e00787471981026e04f8cd10136321c0508cc71066017a050c3c500ad027e33c8ae70a863e3204dc67915ce023436f8c91011618e4319862b198e277c666408d8d7610944ab871d0e6e1ce46608c8701360b0c00786f110fe221c44487a310aa20045738543239221142c6835b02f6099c23680d90ef64bf48fa87f5109648cc19d92650ad21bcc0a58a21022205a4119808c81371ce46308a7d190d022e42286f106360e2c4434087809203dc091406b83ce000202dc66918a213f43f240418056020400c808303be19b432e403d91ae52bc3938053254100ee5058a1d038e27f201cc1d90072310c6638309007900e6293803b0392010401c8bff0bba1bc443f87d5126a2e8a01cc03b0a4e01040e481d90542016c64384090071016e01d852729fd011e2a98026808310f45ce403d8542140c3148be880770a8426c81d903ca00e61849084806f07fc36e8a7480633d441058f6a805b27442c9802d0422082c853402da21a083c84740138afe07b2008d0d7229617d48a2400da1b217c48a34001805a42fc00090b7002240cc009800d006e461c3b0946d217a11fc94e402d89e20042000c0311ebe00448198001217601ec009800d007206348618475005a42f406b84f109f242fc7e1803701d605e43c3921720de49c41ff923304c209a485a90a9215a0da414f8225047616bc77d402d8022003423f84ad001a00440208efb08fe000485d8039031a430c23a80311ebe1094226802d1f86141428090bf0a5612c42c2803b02c2403a01dc0ed02c60c8a016c00d0022010477d847f000242ec01c818d218611d401680cf00623d7c01d801302f202b40d6900f0f0e058ca8a40398022000485d80311ebe003401c90bd08fe00f47e180411df6033c27890bf08e605e401b80ad0f0e403c3cc809a80831144877403d89f2004201cc011021e004c860840700623d7c01d80d700d61d6c3c28011019a06b2008d0b9000242ec0188f5f0026004485e8afb0076035c02d4011a066168c819801102fe00e2008cfc32172000485d80311ebe004c01d80110082524a008c0311ebe00f47e180eb000242ec85c838d08e2004c57d8011217e04d40f487868083204c40b91870eca18bc0d6403d807a42f421283af206500f62128001217640cc21584271df61e2485b402da17e00460068562800340cc00680011df6004423e84470b4612ba008d0bd0022) (q (ReplayFast.packedGroup 6 0x15203fc4bd005207ac00d850f0d6a3e0428680150d8e02fc04b819b00fd025e336825f06de12a432689dc80ff00a425e84e90a1a07ac00d80270a1e010405f86b51f02007c336801500fe195c06d809680ff5274149935905ae3e6a020c01b0a1e00a400c850d056e0ad435a866d0dce00542a6857912621a5ca75839311724cd4003947104be227439f402980360ad415b80150cda00a453b803500820e5426084950a1a143c03f4097812e02da06dc6230f7902de321838e812f0b2c20c407f804e02fc25485270c9a02aca62404180360ad415b80150cda00a453b80350982125428686b50dce12f4363869709d21c2c28780bf008201fc04b80b70a16054c1ce8b50816f04fc17382d706fd025e0cd830903560fbc59c407f92c61d5c0d5406d82e22d0a020c0bf002a2d1c15b815f056a29dc01a86b509e213d49f28653004e1b9c0208e970e5e53ec0d54041a7ca121c26d858f1252060c5768097082627b2014c01b0d6a00a498380408053006c35a82b5056e00a40e1850d0cda1b9c00a84bd0d8e00d40a0806d05b601fc274870b0a1e13c427a93e5090e02dc2f080db09b6163c494818323a218ac05f8aed127a288426e8a4881b71b9c32581510cfe0b9205bc2b503b901fe00d82b5056e01fa036c01b056a0adc036807f861e0772036c01b00da0b5c15a82b7006a050428684f9095209fa036c02900360ad415b80350282070c35a866d0dce12f4363850b02a6143c1ec8395073a0e7c1f686570cba1c2c12086010cea143437389630e6212a40cd82d31ffe10bc56d8b3f1686036c0cf4043868e53c2014c01b056e0ad435a86e7097a1b1c03f80350052062409f93ed02a60e5434b806c8053006c15b815a8037143c00d850d1336076c0d6401b8a1e266c2e085b50b86076c33686e7002a12f436380430052006c09e8e6303f619240b484d48087143c05b850d133616d42e184bd0086070c0ee81eb266a03820a7c073017d038619585b50352011408740438a1e02dc28681db133619b43738015097a1b1c53b879303d616d42e1866d03f61924a68804306ee12a485290d70406002205bc99b0b6a170c0ed866d0dce005425e86c701c2053c286850f09ca06b41b7835f016e07ec17941ad8b6a06ae0cd86490355053e00a84bd0d8e053a070c1db0a1e1b1c25e899b09ca038409e85b50b8619b43738015035a0bec3f781fa835b0d7417a41ab86125344829414f8cda3cbc0a78773120e048a0d4ca4914422cec48a416985f60d8c0b440e1827a0adc01786e701c23ca20d3c6c5085209e20d1c57705ba51c20cfc6cd0dd621fc44287d510ca08fc15d416782ce33020cec00f0de106661548190832f0aec0b041918576015a009c1a50dbe228c0098687116502260c18088831b06bc2184185a95a399c12b4181914a48d20bfc3cd07a60134318417d8cc6346a0bdc5990355022e8d2808b15ea045c56941798a8a072c33183b709bd05ce0b9806a82eb113c2544173850a399c1be417194da32846f580b11a9d05be8c88d6c82db156c91e416993a200220b3d1771ad905660828034828f072c16081b909a21f6a09ac317063d04ae97a8008820f16d419640d98a7a0362004c10f0ae20022081cb9d001204240958009024e1f744448147026a1f743ed8b9d156e041c5f285430d82009c5f881030d160784383410382061cec0048109156e041c5f285430f4e059c18b867129d605a20a3c00902122adc0838be50a861f6c3d38167028e05b43ee888910aa04d45e781590872162c2ac874f02d32f740a58bb882b3070c5ce8ab7020e2f942a18915177104d636381030aaa214c5f98673062e3f7478c8bf082072efc4ff8ab7026a2e72004c10f0a1e2e740048bf1020e2f5c5128366810b0c444a9400993fe2f5c5ce81170db202fc0838be50206021439a832f177e05645ee875310660d945d48e59001105665ce8ab702b22ee2042c0bf020627fc5eb8b9d022e041c5f28bf30df613345ee8169175200265ce82ab13fe041c5f28ab72316067c20d89f3262a1984042843b075200245e74169820e2f5c05f8b9d13fe045c0818ab70336462c4799315177203bc2018068820727fc5eb8b9d022e3cf437b8f4b02d22fcc08182fd177e08d45dc4103820e2f945eb8b9d13fe045c72a8ba9156e040c1f3819e82d31b6439a8b9d17ae045c0838be5144a0cbc79e8bbf05fa1bdc5d48f4b055610149414163897a0e92096c5450259050633982f8818f031c0a041398e7a04e2076c19d01d9058602b8cce80071a0400141538dc60642082c66d135501b6036810482a317fc3f8414181920d4a09dc053127104e605983de826f046425b814b052a523483d4135822604d2083c1070dd2043e08789fe826b2ee455b810f046a02c41c88bf30f562f72087cab717e22e74089810f001e248c5dc412ba3222ee2088c11326d5043e55b80711751041e2888bf082071f6ca3d8b9c82030bf420840fd867e4a0207dc5b50cd2007c1e58f810da20a048748bbb0192108a07cc6c512d903de36f86c71f9e03d6a98886681e73f540a18f7281df1bdc7be40ed8aaa0fda075c1170e424cda074c56d0e6e1d5c2a5883c81c30c2417b40dd836e017c45f40db8c6602fa06cd06707f2418206bc3170e8503567d9802281a7122c5864087928212fc34b80872955) (ReplayFast.packedGroup 6 0x5f41d9851482fb0494a60800f11c604cc1f986e913ba043401088c71d2e258c19f87392a42314c2758515039e0f1c43c8a608067043446380210dd205f400e802f00660c0c28a417d9d2e231c09994c10dd20a0c0be81850d561ad4471801f07e63a5c311866b213e2c848158c52830b3a5c19f8739280e29820bece97118e188c01086e1026653040a48739030e0a0c3358b4b03e22f4425983e118a500864638e9712c60cfc09994c10056020400c807d0106077c01384f509d60084311845d07aa0b4484f4139862e0cfc3f98139019600ac00c801b1e5e092c37a40b7816e2752099d4c129ea04cc33680a482670524a6081330fad05be0b78f8a82f3317465a8ae318e20acc0a594770dd505c68bb917d19bd05be28f917d02fa33fa0b5c69b22ee30920b4c6df24de068c68586111789057e36f86c500c2193c32986690cfe2f145e8828728e101ee03d805682a755ac78a414982921ba4074851482931ce43aa400d801a17bc2f690ca81c328940e680e082832f0401140598aa6016209ec19d10fe003c35d8857283e41fa096c1d51f8a008a091c6c5042d04568ce925f05710446355918f0e720b2c3cb8b2f08923b6a03ac075048d0426003851481ff0edc0e5866302f21a8435185d3218e04b207dc9ad030903de08c8311057d03d62848709295d03863328466804b009444f40db950602fc0338bdc8183144451240b793ce2382059c0610845025e44c82d904564212047c6e3256501ce05f931500e5021e3348f150a4a1c6a03dc2a5032d018e7218d1d1756318c0318ce280f32fc40228a9a80ef2bcc3ba407580f201d437489c712ae01dc0e5810e80f301ec03a8079112a1bc203cc1c300ef01dc03c89571fa625da03dc97710fe1f9c76b805700eb025c4c2807500f624fa03ac07512ae071c004407592ae01d4147800880eb244c03a8079046e1f248d482c10226239203dc9cf0a1e021c03b807b00ea023c4a888ef129a12dc175408f8182273c04787350daa021c04b80b3016e269c46980b112e502de05b89b713020cbc46c40b780ee01ec03a80b681670304043807700f624144808e61108e1ea4525408f811e03044e1408f9226021c4e7807700f601d404789bf05d612dc28789b2811f01dc03d8e7f0f4246bc7aa89bb010f0384043895b010e273c04b80e911de251c6608e7f0f4e1ffc7558752810f03844e9808701d235b44e7850f139e1cd436a8087012e25a44b9832f1189021e06d88ef0166021c48081171169021e070808701b6245c47780b302123b5c3f491a90fce03a448489cf0e6a1b54190808f01da243449a88e881b703844e780f701b603d428989c481eb03a466080b301d2330408988de81b703dc03b807501b603a466080f51c1d036e070807700ea26cc06d87eb0f4e05ac4ad40db81c2036a07bc0e1139e01dc03c8e7f0f4248fc76b831306361d4c4ad40878a2e025c03b808711ee251c76b87eb0f4e044446440e1812e03844c240f582923b5a070c07700f203844898e7f0f4248fc7f0897681c3273c04b807700ea038447b898312d2251c76b87eb0f4e05ac289897e81c3273c07085111ad9038603b80791fc21fac3d38957139e01dc03a8913138605ac28989ae81b73b5c4ad40c18a22273a05bce61107e05aa04bc097139e02dc060850f135d030679080c11442045447740c180f601dc73088470fda210c41b939d1dae231205bc95111b2143c4d3811712ea02ce7cc8ed6812f273c4bb89571dae0ab43f491a9012e26bc2a68273127e4de449b409780ee01d44ab8ed70fd6244c3d3816a811f150c2a088fc81131824a0340879302261c074898280ab1ba402f800f29fe0582028d1d706f5013e0b78cc080531b1c00380f50a1e19b400a8739034a463c29194eb0092004c059829d08460b2c014808f01f6097c0928053060a19241c28597154900a6363800701ea069433680150e7253ac291842305960fcc287850d0dbe00a425486d1024a22c41924029809e0054363866d231e012400987390a4653ac01481a50a1e1b7c0038423006a0b2c1f980510a1a12f4363818f2ad603fc07b40518cda0b2c14e8f15024a22c40ee811d01be0c92027c0150d8e19b48c780490a1e1b7c00380c080930064024404da512097a014c033005101260159307003500a633685c3044201fa00dc71503ba29da003c02900360adc09180068083020c1674029800e19b4028804f009214340148555160a119420b855c8053143c00d800700a2013c33686b511a201240148027165a143419582a902122d248db8cce805319b400a825f0a1a1b1c2a694eb010e0e4c287855d004e01545bb883c800f006c15b82b50d6a19b43738015097a1b1c286802903d63e04020804d0a9a15e4287869729d60e4c99a800709e2009c12f88ff0aba1d3c89686530e660156336873f06ee149c1b7864d22550136020866d00361ad425e802903d6167c32b848d0a1a0cac7c0801f0552143c22c83f30fae12a4887804d06ee149c0558f9c809b003c0138f8b0de2070c4be851e8083006c01486b51f0212f40f5850d0082014c05f84a90ebe094c03940418cda006c35a8029003e12f40f5804100fe087c00c850d00aa023c02680bf012e195ca0586e70ebe0b5c28580890ddd025ea4e82930b4901fe32c83510cb90156014807f09c6)))) (q (q (ReplayFast.packedGroup 6 0x83c087409780a63fea048c211012101eea568437001e01ea048c6c3021d020604086c50d8602443268e6a81231b0c36385a30a29023603986c50e261c3c0d782df295a021e47d81d880f71b0c6fe4073aa3a01cc03d83751cd6020636186c50a4d01ee36286c30ae90006101800080e71b0c362864d0a4e0c2474e40718bd605ca036c1e700d61bdc7b34063a60e0402030d3e1198101362da812d033a21f48ab887f0faa4c1c3628015132601840e181d3009901862da812d260e0a0401181310972056202ec33115f900de3748037002e049c184819b148d016e0408083213d016661c80551c29013615d82a9099501260ce887f0faa003c01181c3009100ee3d98a9329fe238201bc017006e1ba401d8319138200e201dc057004e070c074804d00761f74444819d016d013601381c3006e03a40a68121051243a44da804d011a2c9c48a89d8809b00dc01381c3227601260b59382806f19b401b87f30e6e2cbc0a6856f002a0d1402485530a36270413884a5012216a40d08bc710d60e5c0154049806e009c0ce887f0faa1ba40b081c3008f45dc0e082c080774c848bb8a96806f00dc00b86e9069200eca6886e902c21ba406e82c680770cf401bc03b006e015a01dc03b002e0d2464281c3269e015a01dc017069223aa01bc017069232140e180290fba222469086e907d6043a014d177019d006647a8143059a03ca009c64722bd004647986091d2d002e39c800b068216ec3ab94f50cfe0044361801309e244fa009c617074600da008c0171536002c36e87390cfe1cbc1b0831b088208bc04d94f5002e05846f98011257a01b2008c0ab1a4638dc5b98d7b08360f945c6400d9132025c2908f0680170034008800b0026534400c833f050a005c5a48e4300c600040f38008803300a400b873906fa3a7400c86df01ae01241174029802e0c5c00cc1d90141004e008800d0c89002e008800d0c8a0d94565868500220c144b1817b0d0e1a14008830512c6060c434837106ea003400581d9251e0514731866d009a00d4029803a80171a1c3428011060a258c0c18869001a53441b88375002e04740f28ef91572312c4e891f90015004636a800d0e72004417e8306802300442ad8685001a0174615819500260d9437b8fa709e201cc28783cc80271b540068739060d004636a800d0e723bf41b28306801b1ce4362800d0daa004474b8f151dfa49549c68361010e02ca008c013001a156c98386d5045e1a1c3428869003219a4362873900221c6c1b683711f4e16d433486c50e9613ac27a8401299217a41788060802316d433486c50e72143c2ab801110662f140af81150bcd00663628739062e03e48ef86530a1e00460b48556801b004c25485b50cd2005c39c8e4306ee192c49585e10132055c0068685002200a428a40118b6a19a4061892b0d8a25bc5e280a8801b00340084013a60e004a00bc7390dd2006400b867101f2016c02c8551008e16440c98195188216d43ab87951e29011e00c801701f2016c02381d300b21ce418b814900e201ec57b815080f7231c02d4071802e006407c805b0aa2016433881490dd2192c038833f07321b142da87c312422e9c08a815280e3053402d4013832a004a02dc019002e19c402d80a500e201ea052c62b014a23aa03dc017003216d409683170ce21b140a48c8505020414088821280b7016c00c801701f20524003855680b71ce400c8017026a09aa00bc0cb1d2e1a1c00c805b0dd201ec00b919b12c60cfc98385b50cde1b7c362864b2a5e030c77183db034d032e00c80cb00b63212073c3310b422d62071cc3906622b3a065c01900b623ac038c1c3227601c205bca3122fa276a047c5b3011e4a842f0407b82920064011861f22b61b42030c0610da101de93f807e80e31ba403d403b89e2314a010c02703861f5435d88570a3e45dc6b9401b8b56059a00cc02100361ce418b89e700323a5c02f81330dd25344019cb6900ae0cc470a401b8292006474b805f16561ce40108317016e04cc37494d1004e070c0b740198266530400d8019004e00cc0a2901d161e314a019c4832619006600d81330dd2534401083172982049439c867300660dd474e810b0c4600644ee8297111a2272019c0210ce6006c18b825b00661efc24180e3262a07cc45140338042006c374803312c616540844033804204cc019848d07ae40748b586df22de1c442e84033a9820494374830513b900ae97f817e803701c401086850036009c015928f113900ae09986e929a2008418b81490e720e0419f805f016e00ea00dc685004219b403880330e720c5c03b8019113a039c0654019862e00ac00c801b0acd01c639c853680671ce4010831700ee120c03880330ae60d0ca5c81f30e6101de13e811e80e3120c0108133006604e402e87390292008418b80330272017c05b81330dd25344252803b804e070c595816e8067008433681330dd2534418b81490e72046c2588f2f0702037c0be831b04be017c0e18a1902f21bac8e081708043015c0998021024a081c19e802100be04cc9a782ab14320744a2e803a805b017c374805706b22da40388a90804304cca608149001e067437089631d2e221c33a8855118e0084019810d02fa1c4c03b81d90ab213ac016903102ca16242d5417d92c60cfc39c80770701043646386e9021a) (q (ReplayFast.packedGroup 6 0xe0018078801f000c0db40078cde0f0405640038006018400380168007019c00480bf0c7e003c00186e90c9609ac3e181550752036c12680030036009c0e180570c6a00dc18a887f129e356200dc0030dd2192c00480bf0c7e003c2da8057002e000c3e1892b020e0ea40e1803704020c5406d887f049a1f549fd804d003d003e0168017000e003a00bc057002e076402e887f0faa002402a8c43282e35ca00bc00300121ba42da801d038e005c00d8061033a21fc3ea91771a9a2c4c2a48048802f002400e81c7008e1f7444480370006005a00fc825005100762da800300121ba400e8c8518922b3c00d81c307d6045481e401d804e070c001800918922b3c1f5887f0faa0b040898a0c8037192c196401781420c52001c003005a000c00b800f801e008a00bc50d003a0adc15a82a9033a21f48ab887f10821f5400185bb00121ba400f805b0cd6042400d8b3d007207c420e801701b6008415880a700ae01642aa83c721f5008e02a80328043015462393791995007e00f819d10fe000c02a8d730dfe008200fc00300aa4d0200ec01d003e00ac33585bb019a036c42e86e5015212d40ce8003004600dc43e915710fe21043ea805504360ac47078cc116ba0464027402b8b76016c05a80c5043e0c72011c01d003e00542dd86e5016619ac02d885d006e035c00186e9004650bc0fa80e70126193401584a5178e068445580b70b760374923402b8dd204fc79440238b7602cc2a980150cd6016c06a885d069e4a4c011822101ce024c015805e804700542dd86e5015202dc47d91df031a023200fc01d0b76000c42e80cd0dca02a425a801f004600dc0ce887f0faa000c02a803b00ae0ca45d14023833a21fc3ea801a803f19ac2dd80db006e06740018055038a390200ec5bb019a21740ce887f0faa000c02a80270386047428f88bf0581000e2dd93070cd2019c37289930006008c00e885d01aa02a4066859b073201fc63f927f011e048200ec06700060aa40ce887f0faa008c0e181908007019c00f8669033a21fc3ea85bb0dd200d400e83c9025a050402581c30e56066403980030aa61b9433493070b7602a40208111013602243b480772a1d026e33487e4811f16ec34181f721a1010625386e5027e140432a87e4806b1ba4033801f00e6154c3349307132616ec0818041050204c4214810b011a00d2020c07313264c1c2dd85df011e0ad443c8041145d023e33493070aa601cc4c981030dca16ec05480f1011b03cc3b4832700ef03b418440738dca19a498385bb12561f0c0618072803f19a4983806713261b942dd801f12561f0c061830f00ee01ce0d3842903ea01ca03bc6e50136033c16a808e803f019c046802300ee075400f9335006e28940ce887f0faa008c0e1816b001e012408f401f811a008c03b81d5003e007433480670dca16ec63f807f05061f9203bc08d004619a403385bb021203440658076820718240fa8300811b019c046826a81a3456c098408d8cd2058c04640cb8bb24afc8ad80ca816f19b412b80d104b9017e05b81a080ab040c02a800700bd042637481088207099402b805f033a21fc49381cb0206015201dc50d1f4a00ea02ac05500be067443f87d5039230748bb8056824b14ac06d4121803a007c111807e823f1aec42b941f21b500ee007803b0279047601b80db033a220435d8677027a284c99085392a562f22059c6730aa602ca02ec19d00b9045e88c91150a32406208acbff023230e2039c0730c490446039812e821f01cc200410d80e610fa085c0730b990416039874281f301cc93b40f380e65032078c073162d03b6039835c81d301cc42940e780e6132a071c07304a903760398c1681af01cc9ff40d580e64ea2067c07305c503360398998819701cc44540b780e60eb2059c073131902a603986b8813f49ec2b54087a60e4a3a033c05d0dd201840e185150dd205844f1917d227a342408b8a3480c3143405f805d013e021c0e186f110fe221c3ea885500c245f48bb8ce080c302fc5108061198211e40338aa2810f017401686e900e60f143e185b50c96021c269865101d9021e1e2850d0151017601688950b6a0354374816100ba00dc9ee86eb10fa455c43f88350faa16d406a803705020ea49838023112a021c5a78b7501ce12e407193750011021e44a85b501aa00dc011866f0662387464280871ab1017602e8d088157153c06d40a9819a03c2052c14b20f5028605f809f8c7e0022002c7c50009026e05f84a925422772043d25910fe1f9c1a6808729c9025e1da80be811b4c1c4c985b5097a15543d28302810f19d404f40818f8611245194075817e019c00440738d86043c03a80730d8a0202039c0730d8a01d43618e750412193474840818d860844102864d1cf501d603986c50e261b0c38780750c8a53448fc8e910102021c738825704162e2a043c0730d8a1c4c38781af010d0206362822503b201cc7488e71044e3a0a03dc1c905d101d636186c500ea01ec040864d014101d604d807b01021b14307861b1d5a3abc004820b1d3a39c451b8097031a481c0468ea71ca63a9472f843702ee01d2050d521017d026e039808100f63a443078e8700e63a3c048c3fd017d01ee04080730e221b14389870f01223a3c04d81af012e06340ec8e8508ca394403d88fa813701cc04886c31cda) (ReplayFast.packedGroup 6 0x12439d8265002219f4000800b0b9202aa000c0030002004437b800f0ce200ac0248265062e049c00482fd00fe001407d807903860a6c0328d011bf600cc0364011805601fc0088013055627cc03280971bed004e00180490002099400482fd011e01fa008c00300fe01240008265001e002417e80b30c3202ac0428d13146a346c0238018801f000c004800105fa01fc024800f001a00445678afd038e27ac06080ea8023000c004800105fa01fc4f9829b0556071c609400f8092002410e800307520124000800f04ca049c00486f700ca011401f804b008229ac7c98f9d0cde235c057400f801201fc03d80110082000c00081d90092049c37b807f1ce63d6c00788bf01c2275a008c00300020764024812705fa1bdc03f8011002624bc00b8f5b011622fc0c089d6802f000c0008049024e002417e8265003a08448cb8f4e8027012409382651ea50046001800105fa01fc051801114460742008c07f0092027a005c00300021bdc49540058006000417e804900790006001873b0db21be403b8049024e0024000800501dd00060018049024e002c39d86d90df200fc0448f7709da45ac13680c91ea2043c000400b8006002c57480110a2238c2008c003001a0124132812700122ba403f81cb012e3d449728f76801b012410e80088017000c00489030c562ba40248077043a01242c28a2500fe001c0228a90800f025c0a34005800a168c55640058006144400180070e7606ec002822d159a0c5c591837a800b000c254800502ea113422184510376001c4798619001a046c0058ae90bae1802005c37b009214ec497815b22ca002a006c00309520014226861911e61b6c221845102ea06ec0648481090606fc0378b230092002c2ef85d7001a048c7ff8ace8017012429d892f0252530c7ff800d159d001600184a9000a2c8c57783170ce600447ee4005800a002c024812704ca00da005c00315d21cec3e381d91206183c0954005800a11fc57783d70a6a0e9c03940058006002c0dd80070e76004400286db045a1c5c1fd80e500a100160018011001612a4003873b0df2191c33783fb016a03941c285b5000a0a02008c1bb0952111405585350072025402c400b837612a422984550f9a037c039917508fe01bc02c8034800f01240938003004a001c57481d9001600ac8af801101de005c84c4011800600942888b23000600940038ae903b200241a0802b22be012401892f5002e00443078061212a012c84940078006457c0098009001600942888049024e09947be84a91646001c01887f9027600da00bc07f0092046499381148027004c001400b8092099400180490926008c00b800b004e356401586d500fe1cec8c887d3247e017403f8049016229e2013c00300fe00ac8af862b00921444512811912ca009c35086a305520ab415284d71d2e03f441c867503c6004443285fb1af1009e001807f0056046401289f3057a0ea404b87d30fb648fc41d88dd0156009c57480070cde513413f402780061b5403f873b004e35ca005c07f005601246f08119001612ea012c023004a005c0164025804a00ac024807f005201f404180b9017602f44d889a112f2015c02f82ad00a900a60018025062e1b5439d810105c20d0c017805b001634043e38009113a01c49c680d3005212446fd402f80061b5418b82e1063600bc03f8101054a01dc977402f80ee00ac024807f1ab23784052805a805b000c18b802b0046012436a807f005e070408c89b105c20c6c0168025209d00be00180250092457c09380ee804b000c28884a90c321134516810100061b5418b82e10686144439d8025018e4c543e3402d800601242888a2500fe002c2c6805b10a21f9c1f8402b801201144f54023800614445b08003009214445128e0f00fe04640118d6d28ce1f6c41d84d7096a01a41d4873b0daa04dc0158065005a2ba414080630cd216d4017809919fa01ac6f7402d800614440248e0f144a01fc08c8d6d28ce1f6c41d84d7096a1f4c91f806907521cec36a8137055a457c01582810cd216d4017915b0952141c22c827e8057000c28880491c1e1b5403f873b026e01a41d4809700ca37b4335804f005a02ac01580728047000c28880491ada01fc70786d50e762acc09b8069004601945e5408f9a0203fc68d408d8a22000a044c0911ef101fe03a8a2080f314a400ec20f003900660018049024e1bdc17e85850b8a01e47a58e6306ea2bcc94b8ed1003101e600186f71e960dd40c5407780920992039d3810951016602c811680cf066c25d406180063b440fc80f5125d0166025805880bf0c5c3398a77113a29ca02ec0ab004f006c02e8026805f02ac33785b5005a0a0401784630482027202ec4150e61016e05580e880b3448480d8519223900de01b8f7680af19cc055846080ab070c07b404f815600b422d404d8b6a4c1c08640498a1e000a003d15b000d00de0258f78801f1434288800e80670124004402f805a02ac59e8033024a00bc8ed402b8d0a00ac014948a804f009c00d803680970fe405f40498c6e02fa023c63d017d010620280be8077145c2ab40398a2e057201bc52d01b500d629780da806714c406d402d883a036a015c41f01b500a62bd80da804f131406d402389f6036a010c6f72095007e06c80be803b08247a6401b8aee036a00bc499017d))) (q (ReplayFast.packedGroup 3 0x600c80150002003a00ac0150033000c00c84f10c220374169801c8017000c024801100321f0c005922724be020400f80f88017000c01080110b6a1f0c4c9802301c60094029801902ae19a40438049011a075c02681a700164d6401d801a804b000c008892a804700640214017811a005c09382651e96083c79a40138026000a00ac0030022053a002c0750029000e024808d00090006000816d0005008622f8002803f0004145401d9f4e000a00cc7350005005e000819a802b000452b401380020bfa008c6f70005003e001801f0dee00840259048801700540824005800209940334001801a000c007831700fe) (q (ReplayFast.packedGroup 1 0x70ca238a48800f01d4510800d0056151c08c8a9100ea00345108009008e001a000c0010025000e00880028003000c024800100164b9400880170011) (ReplayFast.packedGroup 0 0xc003807500022a740028a211256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35573 : (runProg 6 (evenMask 217) (s35573,get4 s35573 0) p35573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h16 h28 h30 h56 h64 h76 h78 h84 h90 h93 h100 h107 h108 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7299 u16 16),(R u1 Z4 1)⟩,⟨Z969,(R (R Z4767 u76 76) u84 84),Z969,Z969⟩,⟨Z1830,(R Z5206 u90 90),Z1830,Z1830⟩,⟨Z2642,Z5752,Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,Z7506,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1169 71),(R Z4878 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2012 71),(R Z5345 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2863 117),Z6471,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4083 u78 78),Z7713,(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4965 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2230 107),(R (R Z5461 u56 56) u120 120),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3181 62),(R Z6972 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z739 71),Z4439,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,(R Z5063 u84 84),Z1656,Z1656⟩,⟨(R u107 Z2446 107),(R Z5591 u100 100),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3415,(R Z7136 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3670,Z7364,(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5236,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2661,Z5818,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z304 7),Z3882,Z7546,(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z4904 u78 78) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2054 u56 56),(R Z5371 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2946 57),Z6578,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z465,(R (R Z4136 u84 84) u93 93),(R Z7751 u28 28),Z465⟩,⟨Z1556,(R Z4985 u78 78),Z1556,Z1556⟩,⟨Z2319,(R (R Z5500 u56 56) u120 120),Z2319,Z2319⟩,⟨(R Z3232 u64 64),Z7037,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4544 u56 56) u120 120),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1701 65),(R (R Z5087 u84 84) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u108 Z2497 108),Z5631,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3451,(R Z7173 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R (R Z7434 u16 16) u28 28),(R u1 Z40 1)⟩,⟨Z1108,(R (R Z4818 u76 76) u93 93),Z1108,Z1108⟩,⟨Z1950,Z5297,Z1950,Z1950⟩,⟨Z2694,(R (R Z5861 u56 56) u120 120),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3988 u76 76) u90 90),(R Z7595 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z4923 u78 78) u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2117 121),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6892,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4244 u56 56) u120 120),Z7810,(R Z540 u76 76)⟩,⟨Z1588,(R (R (R Z5009 u56 56) u78 78) u120 120),Z1588,Z1588⟩,⟨(R u62 Z2362 62),(R (R Z5530 u93 93) u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,(R Z7074 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z859,Z4652,Z859,Z859⟩,⟨Z1744,(R (R Z5127 u84 84) u100 100),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z5669 u56 56) u100 100) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3521,Z7210,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3782,(R Z7466 u16 16),(R u4 Z158 4)⟩,⟨Z1129,(R (R Z4843 u76 76) u100 100),Z1129,Z1129⟩,⟨Z1974,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1974,Z1974⟩,⟨Z2772,Z6270,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R Z4032 u76 76),(R Z7646 u28 28),(R u71 Z368 71)⟩,⟨Z1376,(R (R Z4945 u78 78) u90 90),Z1376,Z1376⟩,⟨(R u108 Z2166 108),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z3057 121),(R Z6933 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4332,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1635,(R (R (R Z5039 u56 56) u78 78) u120 120),Z1635,Z1635⟩,⟨Z2411,(R Z5560 u93 93),Z2411,Z2411⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z4739 u76 76) u78 78) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1777,(R Z5171 u84 84),Z1777,Z1777⟩,⟨Z2607,(R (R Z5714 u56 56) u120 120),Z2607,Z2607⟩,⟨Z3574,Z7259,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7305 u16 16),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4777 u76 76),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1839 u44 44),Z5211,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2646,Z5766,Z2646,Z2646⟩⟩,⟨⟨Z268,Z3864,Z7515,Z268⟩,⟨(R u71 Z1175 71),(R Z4883 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),(R Z5350 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z6509,Z2868,Z2868⟩⟩,⟨⟨Z440,(R Z4095 u78 78),Z7720,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z4969 u78 78) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2235 107),(R (R Z5470 u56 56) u120 120),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3201 126),Z6986,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4472 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5068 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z5598,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3425,Z7145,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7385,(R u65 Z28 65)⟩,⟨Z1079,(R Z4800 u76 76),Z1079,Z1079⟩,⟨Z1927,Z5258,Z1927,Z1927⟩,⟨Z2665,(R (R Z5829 u56 56) u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z3895 u76 76),(R Z7568 u28 28),(R u7 Z315 7)⟩,⟨Z1235,(R (R Z4908 u78 78) u84 84),Z1235,Z1235⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5376 u90 90),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z2951 121),Z6646,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4148 u84 84),(R Z7757 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,(R Z4990 u78 78),Z1562,Z1562⟩,⟨Z2336,(R (R Z5509 u93 93) u100 100),Z2336,Z2336⟩,⟨Z3255,Z7047,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z823 1),Z4560,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1712,Z1712⟩,⟨Z2504,Z5637,Z2504,Z2504⟩,⟨Z3458,(R Z7189 u16 16),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R (R Z7445 u16 16) u28 28),(R u65 Z66 65)⟩,⟨Z1114,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z1114,Z1114⟩,⟨Z1955,(R (R Z5304 u56 56) u120 120),Z1955,Z1955⟩,⟨(R (R Z2716 u84 84) u100 100),Z5947,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3999 u76 76),Z7612,(R u71 Z332 71)⟩,⟨Z1359,(R Z4930 u78 78),Z1359,Z1359⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5406 u90 90),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3018,Z6896,Z3018,Z3018⟩⟩,⟨⟨Z602,(R (R Z4266 u90 90) u100 100),Z7830,Z602⟩,⟨(R Z1600 u93 93),(R Z5014 u78 78),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u62 Z2368 62),(R Z5535 u93 93),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3321,(R Z7079 u16 16),Z3321,Z3321⟩⟩,⟨⟨Z877,(R (R Z4684 u56 56) u120 120),Z877,Z877⟩,⟨Z1757,(R Z5138 u84 84),Z1757,Z1757⟩,⟨Z2573,(R Z5687 u100 100),Z2573,Z2573⟩,⟨Z3530,Z7222,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3823,(R Z7474 u16 16),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u7 Z1139 7),(R Z4853 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R (R Z5329 u90 90) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6327 u16 16),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z387,(R (R Z4051 u78 78) u84 84),Z7667,Z387⟩,⟨Z1381,(R (R Z4950 u78 78) u90 90),Z1381,Z1381⟩,⟨Z2187,Z5433,Z2187,Z2187⟩,⟨Z3071,(R Z6938 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4371 u93 93),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1640,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1640,Z1640⟩,⟨(R Z2427 u43 43),(R Z5566 u93 93),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3373,Z7112,Z3373,Z3373⟩⟩,⟨⟨Z932,(R (R Z4746 u76 76) u78 78),Z932,Z932⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R (R Z5180 u56 56) u84 84) u120 120),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨Z2612,(R (R Z5729 u56 56) u120 120),Z2612,Z2612⟩,⟨Z3593,Z7273,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7326,(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1895 u53 53),Z5217,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2651,Z5772,Z2651,Z2651⟩⟩,⟨⟨Z289,Z3874,(R Z7522 u28 28),Z289⟩,⟨Z1203,(R (R (R Z4891 u56 56) u76 76) u120 120),Z1203,Z1203⟩,⟨Z2024,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z2024,Z2024⟩,⟨(R u57 Z2938 57),Z6526,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z451,(R Z4104 u78 78),(R Z7735 u28 28),Z451⟩,⟨(R Z1470 u30 30),(R (R Z4974 u78 78) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5488,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6996 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z754,(R Z4494 u100 100),Z754,Z754⟩,⟨(R u1 Z1675 1),(R (R Z5073 u84 84) u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2484,Z5609,Z2484,Z2484⟩,⟨Z3433,Z7155,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7409 u16 16),(R u65 Z32 65)⟩,⟨Z1088,(R Z4805 u76 76),Z1088,Z1088⟩,⟨Z1934,(R (R Z5265 u56 56) u120 120),Z1934,Z1934⟩,⟨Z2670,(R (R Z5840 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z319 71),Z3931,Z7582,(R u71 Z319 71)⟩,⟨(R u57 Z1245 57),(R (R Z4913 u78 78) u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5381 u90 90),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,(R Z4162 u84 84),Z7777,Z496⟩,⟨Z1566,(R (R Z4995 u78 78) u100 100),Z1566,Z1566⟩,⟨(R Z2346 u125 125),(R Z5514 u93 93),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R Z3260 u125 125),(R Z7058 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4580 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R (R Z5104 u84 84) u93 93),Z1723,Z1723⟩,⟨(R u57 Z2522 57),(R (R Z5650 u56 56) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3500,(R Z7195 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R (R Z7450 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1119,(R Z4828 u76 76),Z1119,Z1119⟩,⟨Z1963,(R Z5314 u90 90),Z1963,Z1963⟩,⟨(R u117 Z2758 117),Z6058,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4010 u76 76),Z7618,(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z4936 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2143,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2143,Z2143⟩,⟨(R u57 Z3031 57),(R Z6902 u16 16),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,(R Z4283 u90 90),Z620,Z620⟩,⟨Z1604,(R Z5019 u78 78),Z1604,Z1604⟩,⟨(R u126 Z2386 126),(R Z5541 u93 93),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3328,(R Z7085 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z887,(R (R Z4724 u56 56) u120 120),Z887,Z887⟩,⟨(R Z1761 u100 100),(R Z5146 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2584,(R Z5697 u100 100),Z2584,Z2584⟩,⟨Z3550,Z7242,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3833,(R Z7481 u16 16),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u7 Z1146 7),(R Z4860 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z5334 u90 90) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6394,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4060 u78 78) u90 90),Z7677,(R u1 Z401 1)⟩,⟨Z1388,(R (R Z4954 u78 78) u100 100),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5441,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6944 u16 16),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4380 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1644,(R Z5050 u78 78),Z1644,Z1644⟩,⟨Z2435,(R Z5571 u93 93),Z2435,Z2435⟩,⟨Z3380,Z7123,Z3380,Z3380⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z4751 u76 76) u84 84),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u107 Z1808 107),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2623,(R (R Z5735 u56 56) u120 120),Z2623,Z2623⟩,⟨Z3609,Z7280,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R Z7354 u28 28),(R u65 Z20 65)⟩,⟨(R Z1046 u53 53),(R (R Z4789 u76 76) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1902,(R Z5224 u93 93),Z1902,Z1902⟩,⟨Z2657,(R (R Z5780 u56 56) u120 120),Z2657,Z2657⟩⟩,⟨⟨Z296,Z3878,(R Z7526 u28 28),Z296⟩,⟨(R Z1208 u56 56),(R Z4896 u76 76),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2041,(R Z5366 u90 90),Z2041,Z2041⟩,⟨(R u57 Z2942 57),(R Z6546 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z459,(R Z4124 u84 84),(R Z7745 u28 28),Z459⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z4980 u78 78),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨Z2310,Z5494,Z2310,Z2310⟩,⟨(R u126 Z3209 126),Z7022,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4516,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),(R (R Z5080 u84 84) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z5616,Z2489,Z2489⟩,⟨Z3443,Z7162,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,(R Z7418 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1103,(R (R Z4813 u76 76) u93 93),Z1103,Z1103⟩,⟨Z1940,(R (R Z5274 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2680,(R (R Z5851 u56 56) u120 120),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z3978 u76 76) u84 84),(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z4919 u78 78) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u57 Z2091 57),(R Z5395 u90 90),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6888,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7785,(R (R Z518 u3 3) u43 43)⟩,⟨Z1578,(R Z5004 u78 78),Z1578,Z1578⟩,⟨(R u62 Z2354 62),(R (R Z5521 u93 93) u100 100),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3294 126),(R Z7070 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4624,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1734,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z1734,Z1734⟩,⟨(R u121 Z2542 121),(R Z5656 u100 100),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z7200 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3764,(R Z7455 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1125,(R Z4836 u76 76),Z1125,Z1125⟩,⟨Z1969,(R Z5319 u90 90),Z1969,Z1969⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6131 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4019 u76 76),Z7626,(R u7 Z344 7)⟩,⟨Z1372,(R (R (R Z4940 u78 78) u90 90) u100 100),Z1372,Z1372⟩,⟨(R Z2160 u44 44),(R Z5421 u93 93),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6917 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z638,(R (R (R Z4304 u56 56) u90 90) u120 120),Z638,Z638⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5033 u56 56) u78 78) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2401,(R (R (R Z5548 u56 56) u93 93) u120 120),Z2401,Z2401⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4735 u76 76) u78 78) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,(R Z5156 u84 84),Z1765,Z1765⟩,⟨Z2590,Z5709,Z2590,Z2590⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,Z7495,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z5340 u90 90) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6426,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4074 u78 78) u100 100),(R Z7695 u28 28),(R u65 Z421 65)⟩,⟨Z1392,(R Z4959 u78 78),Z1392,Z1392⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z5453 u100 100),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3119,Z6957,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,(R (R Z5057 u84 84) u90 90),Z1652,Z1652⟩,⟨(R u107 Z2440 107),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3386,(R Z7130 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4757 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u4 Z1822 4),(R Z5197 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2634,Z5742,Z2634,Z2634⟩,⟨Z3614,(R Z7294 u16 16),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R Z7300 u16 16),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),(R (R Z4768 u76 76) u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5207 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2643,Z5761,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,Z7510,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2013 71),(R Z5346 u90 90),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2864 117),Z6486,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4084 u78 78),Z7715,(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z4966 u78 78) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2232 107),Z5462,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3182 62),Z6976,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z740 71),Z4443,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,(R Z5065 u84 84),Z1657,Z1657⟩,⟨Z2451,(R Z5592 u100 100),Z2451,Z2451⟩,⟨Z3417,Z7138,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,Z7371,(R u65 Z25 65)⟩,⟨(R Z1070 u93 93),(R (R Z4797 u76 76) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1919,(R (R Z5244 u56 56) u120 120),Z1919,Z1919⟩,⟨Z2662,(R (R Z5820 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z305 7),Z3883,Z7552,(R u7 Z305 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z4905 u78 78) u84 84) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2055 u56 56),(R Z5372 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2947 57),Z6579,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z4142 u84 84) u100 100),(R Z7752 u28 28),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1557,(R Z4986 u78 78),Z1557,Z1557⟩,⟨Z2320,(R (R Z5506 u56 56) u120 120),Z2320,Z2320⟩,⟨(R Z3233 u64 64),(R Z7038 u16 16),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z811,Z4546,Z811,Z811⟩,⟨(R u65 Z1703 65),(R Z5094 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2498 108),Z5632,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3452,(R Z7178 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R Z7437 u16 16),(R u1 Z41 1)⟩,⟨Z1110,(R (R Z4819 u76 76) u93 93),Z1110,Z1110⟩,⟨Z1951,(R (R Z5300 u56 56) u120 120),Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z5866 u56 56) u120 120),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3992 u76 76),(R Z7596 u28 28),(R u71 Z329 71)⟩,⟨Z1341,(R Z4926 u78 78),Z1341,Z1341⟩,⟨(R u121 Z2119 121),(R Z5401 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6893,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4256 u90 90),Z7824,(R u4 Z548 4)⟩,⟨Z1589,(R Z5010 u78 78),Z1589,Z1589⟩,⟨(R u62 Z2364 62),(R (R Z5531 u93 93) u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R Z7075 u16 16),Z3318,Z3318⟩⟩,⟨⟨Z864,(R (R Z4663 u56 56) u120 120),Z864,Z864⟩,⟨Z1746,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3522,(R Z7217 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3783,(R Z7468 u16 16),(R u4 Z159 4)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,(R Z5325 u90 90),Z1975,Z1975⟩,⟨(R u62 Z2789 62),(R Z6322 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7647 u28 28),(R u71 Z369 71)⟩,⟨Z1377,(R (R Z4946 u78 78) u90 90),Z1377,Z1377⟩,⟨(R u108 Z2173 108),(R Z5429 u93 93),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6935 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z657,Z4340,Z657,Z657⟩,⟨Z1637,(R Z5040 u78 78),Z1637,Z1637⟩,⟨Z2415,(R (R (R Z5563 u56 56) u93 93) u120 120),Z2415,Z2415⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨Z917,(R (R Z4741 u76 76) u78 78),Z917,Z917⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5172 u84 84),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨Z2608,Z5716,Z2608,Z2608⟩,⟨Z3579,Z7265,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7309,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z4778 u76 76),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1871,Z5212,Z1871,Z1871⟩,⟨Z2647,Z5767,Z2647,Z2647⟩⟩,⟨⟨Z269,Z3866,Z7516,Z269⟩,⟨Z1182,(R (R (R Z4886 u56 56) u76 76) u120 120),Z1182,Z1182⟩,⟨(R u71 Z2021 71),(R Z5351 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,Z6510,Z2869,Z2869⟩⟩,⟨⟨Z441,(R Z4096 u78 78),Z7721,Z441⟩,⟨Z1461,(R (R Z4971 u78 78) u93 93),Z1461,Z1461⟩,⟨(R u107 Z2241 107),Z5472,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3202 126),Z6990,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4474 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u16 16) u64 64),Z5600,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3427,Z7147,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7386,(R u65 Z29 65)⟩,⟨Z1082,(R (R Z4801 u76 76) u100 100),Z1082,Z1082⟩,⟨Z1928,Z5260,Z1928,Z1928⟩,⟨Z2666,(R (R Z5835 u56 56) u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z316 7),(R Z3903 u84 84),Z7572,(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z4909 u78 78) u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2078 u100 100),(R Z5377 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2953 121),Z6654,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4150 u84 84),(R Z7761 u28 28),(R (R Z491 u78 78) u90 90)⟩,⟨Z1563,(R (R Z4991 u78 78) u100 100),Z1563,Z1563⟩,⟨(R Z2342 u125 125),(R Z5510 u93 93),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3257,Z7048,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z825 1),Z4564,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1713,(R Z5100 u84 84),Z1713,Z1713⟩,⟨Z2507,(R (R Z5640 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3489,(R Z7191 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R (R Z7446 u16 16) u28 28),(R u65 Z67 65)⟩,⟨Z1115,(R (R Z4824 u76 76) u93 93),Z1115,Z1115⟩,⟨Z1957,(R (R Z5310 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6029,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4002 u76 76) u100 100),Z7613,(R u71 Z333 71)⟩,⟨Z1360,(R Z4931 u78 78),Z1360,Z1360⟩,⟨(R u121 Z2126 121),(R Z5407 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3019 57),Z6898,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,(R Z4274 u90 90),Z7848,Z609⟩,⟨(R Z1601 u93 93),(R Z5015 u78 78),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2377 126),(R Z5536 u93 93),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,(R Z7080 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z879,(R (R Z4698 u56 56) u120 120),Z879,Z879⟩,⟨Z1758,(R Z5141 u84 84),Z1758,Z1758⟩,⟨Z2579,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2579,Z2579⟩,⟨Z3545,Z7225,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3824,(R Z7476 u16 16),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1141 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R (R Z5330 u90 90) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6342 u16 16),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4052 u78 78) u84 84),Z7673,(R u1 Z389 1)⟩,⟨Z1384,(R (R Z4951 u78 78) u90 90),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5435,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6939 u16 16),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4374 u93 93) u100 100),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1641,(R Z5045 u78 78),Z1641,Z1641⟩,⟨(R u107 Z2428 107),(R Z5567 u93 93),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3375,(R Z7118 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z935,(R (R (R (R Z4748 u56 56) u76 76) u78 78) u120 120),Z935,Z935⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5181 u84 84),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨Z2613,Z5730,Z2613,Z2613⟩,⟨Z3595,Z7275,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨(R Z992 u28 28),(R (R Z4786 u76 76) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1897 u53 53),(R (R Z5219 u56 56) u120 120),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2652,Z5773,Z2652,Z2652⟩⟩,⟨⟨Z292,Z3875,(R Z7523 u28 28),Z292⟩,⟨(R Z1205 u56 56),(R Z4892 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2030,(R (R Z5362 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z6533 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z452,(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7741 u28 28),Z452⟩,⟨(R Z1471 u30 30),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2280 108),(R (R Z5491 u56 56) u120 120),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3206 126),Z7003,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z794,(R (R (R Z4502 u56 56) u100 100) u120 120),Z794,Z794⟩,⟨Z1680,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1680,Z1680⟩,⟨(R u108 Z2485 108),Z5610,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3437,Z7156,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R (R Z7413 u16 16) u28 28),(R u65 Z33 65)⟩,⟨Z1092,(R Z4808 u76 76),Z1092,Z1092⟩,⟨Z1935,Z5267,Z1935,Z1935⟩,⟨Z2674,Z5842,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3974 u76 76) u78 78),Z7586,(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),(R (R Z4914 u78 78) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5390 u90 90),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z2961 121),Z6885,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z499,(R Z4172 u84 84),Z7780,Z499⟩,⟨Z1569,(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120),Z1569,Z1569⟩,⟨(R Z2347 u125 125),(R (R (R Z5518 u56 56) u93 93) u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3263 u125 125),Z7062,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z845 65),Z4587,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R Z5105 u84 84) u93 93),Z1724,Z1724⟩,⟨(R u121 Z2535 121),(R (R Z5651 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z7196 u16 16),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R (R Z7451 u16 16) u28 28),(R u65 Z71 65)⟩,⟨Z1121,(R Z4830 u76 76),Z1121,Z1121⟩,⟨Z1965,(R (R Z5315 u90 90) u100 100),Z1965,Z1965⟩,⟨(R u117 Z2761 117),Z6094,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4011 u76 76),Z7620,(R u7 Z338 7)⟩,⟨Z1368,(R (R Z4937 u78 78) u90 90),Z1368,Z1368⟩,⟨Z2154,(R Z5417 u90 90),Z2154,Z2154⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4284 u90 90),Z621,Z621⟩,⟨(R Z1605 u93 93),(R Z5020 u78 78),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2388 126),(R Z5543 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,Z7087,Z3333,Z3333⟩⟩,⟨⟨Z897,(R (R Z4727 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1762 u100 100),(R Z5147 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2585,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2585,Z2585⟩,⟨Z3563,Z7243,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z7490,Z194⟩,⟨(R u7 Z1148 7),(R Z4861 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6395,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4064 u78 78),(R Z7689 u28 28),(R u1 Z402 1)⟩,⟨Z1389,(R Z4955 u78 78),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5442,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3106,Z6948,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z719 7),(R Z4383 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1646,(R (R (R Z5054 u56 56) u78 78) u120 120),Z1646,Z1646⟩,⟨Z2437,(R (R (R Z5574 u56 56) u93 93) u120 120),Z2437,Z2437⟩,⟨Z3382,Z7126,Z3382,Z3382⟩⟩,⟨⟨(R Z943 u3 3),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1814 u100 100),(R (R (R Z5191 u56 56) u84 84) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2629,Z5736,Z2629,Z2629⟩,⟨Z3610,Z7281,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R Z7355 u28 28),(R u65 Z21 65)⟩,⟨(R Z1047 u53 53),(R (R Z4791 u76 76) u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1903 117),(R Z5229 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,(R (R Z5786 u56 56) u120 120),Z2658,Z2658⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z7529 u28 28),(R Z297 u78 78)⟩,⟨Z1210,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1210,Z1210⟩,⟨Z2048,(R Z5367 u90 90),Z2048,Z2048⟩,⟨(R u57 Z2943 57),(R Z6551 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z460,(R (R Z4128 u84 84) u90 90),(R Z7746 u28 28),Z460⟩,⟨Z1553,(R Z4981 u78 78),Z1553,Z1553⟩,⟨Z2313,(R (R Z5496 u56 56) u120 120),Z2313,Z2313⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7024,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4524,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1695 65),(R (R Z5081 u84 84) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2491 108),Z5625,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3445,Z7164,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R (R Z7424 u16 16) u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R (R (R Z4814 u76 76) u93 93) u100 100),Z1105,Z1105⟩,⟨Z1943,Z5276,Z1943,Z1943⟩,⟨Z2681,Z5852,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3980 u76 76) u84 84),(R Z7591 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4920 u78 78) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2100 57),(R Z5396 u90 90),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R Z4182 u84 84),Z7786,(R (R Z519 u3 3) u43 43)⟩,⟨Z1579,(R Z5005 u78 78),Z1579,Z1579⟩,⟨(R u62 Z2356 62),(R (R Z5524 u93 93) u100 100),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3303 126),(R Z7071 u16 16),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4639 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R (R Z5113 u84 84) u93 93),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3512,Z7204,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R Z7461 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1126,(R Z4837 u76 76),Z1126,Z1126⟩,⟨Z1971,(R Z5320 u90 90),Z1971,Z1971⟩,⟨(R (R u117 Z2769 117) u125 125),Z6149,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4020 u76 76),(R Z7633 u28 28),(R u71 Z362 71)⟩,⟨Z1373,(R (R Z4941 u78 78) u90 90),Z1373,Z1373⟩,⟨Z2161,(R Z5423 u93 93),Z2161,Z2161⟩,⟨(R u121 Z3048 121),(R Z6922 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4311 u90 90),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5034 u78 78),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z5549 u93 93),Z2403,Z2403⟩,⟨Z3351,Z7093,Z3351,Z3351⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4736 u76 76) u78 78),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1766,(R Z5165 u84 84),Z1766,Z1766⟩,⟨Z2596,Z5710,Z2596,Z2596⟩,⟨Z3569,(R Z7251 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,Z7499,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4866 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5341 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2850 u56 56),Z6442,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4076 u78 78) u100 100),Z7698,(R u65 Z422 65)⟩,⟨Z1393,(R Z4961 u78 78),Z1393,Z1393⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5456,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4415 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,(R Z5058 u84 84),Z1653,Z1653⟩,⟨Z2441,(R (R (R Z5584 u56 56) u93 93) u120 120),Z2441,Z2441⟩,⟨Z3388,(R Z7131 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4760 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1824,(R Z5198 u90 90),Z1824,Z1824⟩,⟨Z2635,(R (R Z5744 u56 56) u120 120),Z2635,Z2635⟩,⟨Z3615,(R Z7296 u16 16),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3627,(R Z7301 u16 16),(R u1 Z6 1)⟩,⟨(R u4 Z976 4),(R (R Z4770 u76 76) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z5208 u93 93),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2644,Z5762,Z2644,Z2644⟩⟩,⟨⟨Z247,Z3862,(R Z7512 u28 28),Z247⟩,⟨(R u71 Z1172 71),(R Z4881 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),(R Z5347 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2865 117),Z6502,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4091 u78 78),Z7716,(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z4967 u78 78) u93 93) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2233 107),Z5466,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),Z6980,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4459 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R Z5066 u84 84),Z1658,Z1658⟩,⟨Z2454,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2454,Z2454⟩,⟨Z3422,Z7139,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3677,Z7377,(R u65 Z26 65)⟩,⟨Z1076,(R (R Z4798 u76 76) u90 90),Z1076,Z1076⟩,⟨Z1924,Z5246,Z1924,Z1924⟩,⟨Z2663,Z5821,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z308 7),Z3885,Z7559,(R u7 Z308 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z4906 u78 78) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2058,(R Z5374 u90 90),Z2058,Z2058⟩,⟨(R u57 Z2948 57),Z6594,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4144 u84 84) u100 100),(R Z7753 u28 28),(R (R Z488 u76 76) u78 78)⟩,⟨Z1559,(R (R (R Z4988 u56 56) u78 78) u120 120),Z1559,Z1559⟩,⟨Z2323,(R (R Z5507 u56 56) u120 120),Z2323,Z2323⟩,⟨(R Z3234 u64 64),(R Z7043 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5096 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2499 108),(R (R Z5635 u56 56) u120 120),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3454,Z7182,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7438 u16 16),(R u1 Z42 1)⟩,⟨Z1112,(R (R Z4820 u76 76) u93 93),Z1112,Z1112⟩,⟨Z1952,Z5301,Z1952,Z1952⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5867 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3995 u76 76) u93 93),Z7598,(R u71 Z330 71)⟩,⟨Z1352,(R Z4927 u78 78),Z1352,Z1352⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5402 u90 90),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6894,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4260 u90 90) u93 93),Z7825,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1597,(R Z5011 u78 78),Z1597,Z1597⟩,⟨(R u62 Z2365 62),(R Z5532 u93 93),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z7076 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z866,Z4671,Z866,Z866⟩,⟨Z1755,(R (R Z5136 u84 84) u100 100),Z1755,Z1755⟩,⟨Z2560,(R Z5685 u100 100),Z2560,Z2560⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3789,(R Z7469 u16 16),(R u4 Z160 4)⟩,⟨(R u7 Z1135 7),(R (R Z4847 u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1976,(R Z5326 u90 90),Z1976,Z1976⟩,⟨(R u62 Z2790 62),(R Z6325 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4039 u56 56) u76 76) u120 120),Z7654,(R u71 Z370 71)⟩,⟨Z1378,(R (R Z4947 u78 78) u90 90),Z1378,Z1378⟩,⟨(R u108 Z2175 108),(R Z5430 u93 93),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z3059 121),(R (R Z6936 u16 16) u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z659,Z4348,Z659,Z659⟩,⟨Z1638,(R Z5041 u78 78),Z1638,Z1638⟩,⟨(R Z2423 u43 43),(R Z5564 u93 93),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3359,Z7102,Z3359,Z3359⟩⟩,⟨⟨Z922,(R (R Z4743 u76 76) u78 78),Z922,Z922⟩,⟨(R Z1788 u3 3),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2610,Z5725,Z2610,Z2610⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7314,(R u1 Z14 1)⟩,⟨Z983,(R (R (R Z4781 u56 56) u76 76) u120 120),Z983,Z983⟩,⟨Z1893,Z5214,Z1893,Z1893⟩,⟨Z2648,Z5769,Z2648,Z2648⟩⟩,⟨⟨Z270,Z3868,Z7520,Z270⟩,⟨Z1183,(R Z4887 u76 76),Z1183,Z1183⟩,⟨(R u71 Z2022 71),(R (R Z5353 u90 90) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2876 u120 120),Z6511,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z446,(R Z4099 u78 78),Z7732,Z446⟩,⟨Z1464,(R (R Z4972 u78 78) u93 93),Z1464,Z1464⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z5485 u56 56) u120 120),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3203 126),(R Z6993 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4484 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5071 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z5602,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3428,Z7152,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7404 u16 16),(R u65 Z30 65)⟩,⟨Z1083,(R Z4802 u76 76),Z1083,Z1083⟩,⟨Z1930,Z5261,Z1930,Z1930⟩,⟨Z2668,(R (R Z5836 u56 56) u120 120),Z2668,Z2668⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3915,(R Z7578 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u57 Z1242 57),(R (R Z4910 u78 78) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z2955 121),Z6682,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4152 u84 84),Z7770,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1564,(R (R Z4992 u78 78) u100 100),Z1564,Z1564⟩,⟨(R Z2344 u125 125),(R Z5511 u93 93),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3258 u125 125),(R Z7053 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z827 1),Z4568,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1714,(R Z5101 u84 84),Z1714,Z1714⟩,⟨(R u57 Z2509 57),Z5641,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3491,(R (R Z7192 u16 16) u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R (R Z7447 u16 16) u28 28),(R u65 Z68 65)⟩,⟨Z1116,(R (R Z4825 u76 76) u93 93),Z1116,Z1116⟩,⟨Z1961,(R (R Z5311 u56 56) u120 120),Z1961,Z1961⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6030,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨Z334,(R (R Z4004 u76 76) u100 100),Z7615,Z334⟩,⟨(R Z1363 u28 28),(R Z4932 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3020 57),Z6899,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z611,(R Z4275 u90 90),Z611,Z611⟩,⟨(R Z1602 u93 93),(R Z5016 u78 78),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2380 126),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3323,Z7082,Z3323,Z3323⟩⟩,⟨⟨Z882,(R (R Z4700 u56 56) u120 120),Z882,Z882⟩,⟨(R Z1759 u100 100),(R Z5142 u84 84),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2581,(R Z5692 u100 100),Z2581,Z2581⟩,⟨Z3546,Z7232,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3825,(R Z7477 u16 16),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u7 Z1143 7),(R Z4857 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),(R (R Z5332 u90 90) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6358,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4058 u78 78) u90 90),Z7675,(R u1 Z392 1)⟩,⟨Z1385,(R (R Z4952 u78 78) u93 93),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5436,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6940 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4376 u93 93) u100 100),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1642,(R Z5046 u78 78),Z1642,Z1642⟩,⟨Z2430,(R (R (R Z5569 u56 56) u93 93) u120 120),Z2430,Z2430⟩,⟨Z3376,Z7121,Z3376,Z3376⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4749 u76 76) u78 78),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u107 Z1802 107),(R Z5182 u84 84),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2619,Z5732,Z2619,Z2619⟩,⟨Z3596,Z7276,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3649,Z7337,(R (R u1 Z18 1) u3 3)⟩,⟨Z1023,(R (R (R Z4787 u76 76) u90 90) u100 100),Z1023,Z1023⟩,⟨Z1899,Z5221,Z1899,Z1899⟩,⟨Z2655,(R (R Z5776 u56 56) u120 120),Z2655,Z2655⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z7524 u28 28),(R Z294 u78 78)⟩,⟨(R Z1206 u56 56),(R Z4893 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2031,(R Z5363 u90 90),Z2031,Z2031⟩,⟨(R u57 Z2940 57),(R Z6535 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z453,(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z7742 u28 28),Z453⟩,⟨(R Z1472 u30 30),(R (R Z4977 u78 78) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5492,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u126 Z3207 126),Z7010,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z804,(R (R (R Z4503 u56 56) u100 100) u120 120),Z804,Z804⟩,⟨(R u65 Z1689 65),(R (R Z5077 u84 84) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2487 108),(R (R Z5614 u56 56) u120 120),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3708,(R Z7416 u16 16),(R u65 Z34 65)⟩,⟨Z1095,(R (R (R Z4810 u56 56) u76 76) u120 120),Z1095,Z1095⟩,⟨Z1936,Z5269,Z1936,Z1936⟩,⟨Z2675,Z5846,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3975 u76 76) u78 78),(R Z7588 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R (R Z4915 u78 78) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5391 u90 90),Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6886 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7782,(R Z514 u3 3)⟩,⟨Z1574,(R (R Z5001 u78 78) u100 100),Z1574,Z1574⟩,⟨Z2348,(R Z5519 u93 93),Z2348,Z2348⟩,⟨(R u126 Z3291 126),(R Z7068 u16 16),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4588,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R (R Z5107 u84 84) u93 93),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5652,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3503,(R Z7197 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3762,(R (R Z7452 u16 16) u28 28),(R Z87 u68 68)⟩,⟨Z1123,(R Z4831 u76 76),Z1123,Z1123⟩,⟨Z1966,(R Z5316 u90 90),Z1966,Z1966⟩,⟨(R u117 Z2764 117),(R Z6111 u16 16),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4012 u76 76),Z7621,(R u7 (R u4 Z340 4) 7)⟩,⟨Z1369,(R (R (R Z4938 u78 78) u90 90) u93 93),Z1369,Z1369⟩,⟨(R Z2157 u44 44),(R Z5418 u93 93),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z3045 121),Z6911,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z623,(R Z4288 u90 90),Z623,Z623⟩,⟨Z1606,(R Z5029 u78 78),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z5544 u93 93),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3337,Z7088,Z3337,Z3337⟩⟩,⟨⟨Z909,(R (R (R Z4733 u76 76) u78 78) u84 84),Z909,Z909⟩,⟨Z1763,(R Z5151 u84 84),Z1763,Z1763⟩,⟨Z2586,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2586,Z2586⟩,⟨Z3564,Z7246,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R Z7491 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4862 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),(R (R Z5338 u90 90) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2825,Z6406,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4068 u78 78) u93 93),(R Z7690 u28 28),(R u65 Z415 65)⟩,⟨Z1390,(R Z4956 u78 78),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z5446 u100 100),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u108 Z3116 108),(R Z6949 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4391 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,(R (R (R Z5055 u56 56) u78 78) u120 120),Z1649,Z1649⟩,⟨(R u107 Z2438 107),(R Z5575 u93 93),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3384,(R Z7128 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z958,(R (R (R Z4754 u76 76) u84 84) u93 93),Z958,Z958⟩,⟨Z1819,(R Z5193 u90 90),Z1819,Z1819⟩,⟨Z2632,Z5737,Z2632,Z2632⟩,⟨Z3611,Z7285,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R Z7356 u28 28),(R u65 Z22 65)⟩,⟨(R Z1049 u53 53),(R (R Z4793 u76 76) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1905 117),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2659,(R (R Z5787 u56 56) u120 120),Z2659,Z2659⟩⟩,⟨⟨(R Z298 u78 78),Z3880,Z7533,(R Z298 u78 78)⟩,⟨Z1222,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1222,Z1222⟩,⟨Z2052,(R Z5368 u90 90),Z2052,Z2052⟩,⟨(R u57 Z2944 57),(R Z6562 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z461,(R Z4130 u84 84),(R Z7748 u28 28),Z461⟩,⟨Z1554,(R Z4983 u78 78),Z1554,Z1554⟩,⟨Z2316,Z5497,Z2316,Z2316⟩,⟨Z3211,Z7025,Z3211,Z3211⟩⟩,⟨⟨(R Z808 u78 78),Z4528,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2493 108),(R (R Z5629 u56 56) u120 120),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3446,Z7165,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3715,(R Z7427 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1106,(R (R Z4815 u76 76) u93 93),Z1106,Z1106⟩,⟨Z1945,Z5292,Z1945,Z1945⟩,⟨Z2682,(R (R Z5854 u56 56) u120 120),Z2682,Z2682⟩⟩,⟨⟨(R u71 Z326 71),(R Z3984 u76 76),(R Z7592 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z4921 u78 78) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5397 u90 90),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6890,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4208 u100 100),Z7798,(R u107 Z535 107)⟩,⟨Z1585,(R Z5006 u78 78),Z1585,Z1585⟩,⟨(R u62 Z2358 62),(R (R Z5526 u93 93) u100 100),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3306 126),(R (R Z7072 u16 16) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4640 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,(R (R Z5114 u84 84) u93 93),Z1738,Z1738⟩,⟨(R u121 Z2547 121),(R Z5662 u100 100),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3517,Z7208,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7462 u16 16),(R u4 Z152 4)⟩,⟨Z1127,(R (R Z4839 u76 76) u100 100),Z1127,Z1127⟩,⟨Z1972,(R Z5321 u90 90),Z1972,Z1972⟩,⟨(R (R u117 Z2770 117) u125 125),Z6151,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4022 u76 76),Z7637,(R u71 Z363 71)⟩,⟨Z1374,(R (R Z4942 u78 78) u90 90),Z1374,Z1374⟩,⟨(R Z2162 u44 44),(R Z5424 u93 93),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z3055 121),Z6926,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4316 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1633,(R Z5036 u78 78),Z1633,Z1633⟩,⟨Z2404,(R Z5550 u93 93),Z2404,Z2404⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4737 u76 76) u78 78) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1768,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1768,Z1768⟩,⟨Z2598,Z5711,Z2598,Z2598⟩,⟨Z3570,(R Z7252 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,Z7501,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R Z4867 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),(R Z5342 u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2851 u53 53),Z6469,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4079 u78 78),Z7699,(R u65 Z424 65)⟩,⟨Z1427,(R (R (R Z4963 u56 56) u78 78) u120 120),Z1427,Z1427⟩,⟨(R u107 Z2226 107),Z5457,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6964,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4422 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R (R Z5059 u84 84) u93 93),Z1654,Z1654⟩,⟨Z2443,(R (R (R Z5585 u56 56) u93 93) u120 120),Z2443,Z2443⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4762 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u4 Z1825 4),(R Z5201 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2638,(R (R Z5750 u56 56) u120 120),Z2638,Z2638⟩,⟨Z3616,(R (R Z7297 u16 16) u28 28),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3633,(R Z7302 u16 16),(R u1 Z7 1)⟩,⟨Z977,(R Z4774 u76 76),Z977,Z977⟩,⟨(R u4 Z1837 4),Z5209,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2645,(R (R Z5765 u56 56) u120 120),Z2645,Z2645⟩⟩,⟨⟨Z267,Z3863,Z7513,Z267⟩,⟨(R u71 Z1174 71),(R Z4882 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2866 117),Z6506,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z436,(R Z4092 u78 78),Z7718,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z4968 u78 78) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2234 107),Z5467,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6982 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4467,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5067 u84 84),Z1659,Z1659⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5597 u100 100),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3424,Z7143,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,Z7383,(R u65 Z27 65)⟩,⟨Z1077,(R (R Z4799 u76 76) u93 93),Z1077,Z1077⟩,⟨Z1925,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1925,Z1925⟩,⟨Z2664,(R (R Z5825 u56 56) u120 120),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z314 7),Z3886,Z7566,(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z4907 u78 78) u84 84) u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,(R Z5375 u90 90),Z2071,Z2071⟩,⟨(R u121 Z2949 121),Z6622,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4146 u84 84),(R Z7754 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R Z4989 u78 78),Z1560,Z1560⟩,⟨Z2332,Z5508,Z2332,Z2332⟩,⟨Z3254,Z7046,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z817 1),Z4559,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5097 u84 84),Z1706,Z1706⟩,⟨Z2500,Z5636,Z2500,Z2500⟩,⟨Z3456,(R Z7188 u16 16),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R (R Z7444 u16 16) u28 28),(R u1 Z44 1)⟩,⟨Z1113,(R (R Z4821 u76 76) u93 93),Z1113,Z1113⟩,⟨Z1954,Z5302,Z1954,Z1954⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5872 u56 56) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3996 u76 76) u93 93),Z7599,(R u71 Z331 71)⟩,⟨Z1358,(R Z4929 u78 78),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6895,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z599,(R Z4263 u90 90),Z7826,Z599⟩,⟨Z1598,(R Z5013 u78 78),Z1598,Z1598⟩,⟨(R u62 Z2367 62),(R Z5534 u93 93),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3320,(R Z7077 u16 16),Z3320,Z3320⟩⟩,⟨⟨Z875,(R (R Z4683 u56 56) u120 120),Z875,Z875⟩,⟨Z1756,(R (R Z5137 u84 84) u100 100),Z1756,Z1756⟩,⟨Z2566,(R Z5686 u100 100),Z2566,Z2566⟩,⟨Z3525,Z7221,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3821,(R Z7472 u16 16),(R u4 Z161 4)⟩,⟨(R u7 Z1137 7),(R (R Z4848 u76 76) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R (R Z5327 u90 90) u93 93),Z1977,Z1977⟩,⟨(R u62 Z2792 62),(R Z6326 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4042 u76 76),Z7661,(R Z386 u68 68)⟩,⟨Z1379,(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z1379,Z1379⟩,⟨(R u108 Z2177 108),Z5432,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6937 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4360 u56 56) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1639,(R Z5042 u78 78),Z1639,Z1639⟩,⟨(R Z2426 u43 43),(R Z5565 u93 93),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3372,Z7105,Z3372,Z3372⟩⟩,⟨⟨Z926,(R (R Z4745 u76 76) u78 78),Z926,Z926⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5178 u84 84),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2611,Z5726,Z2611,Z2611⟩,⟨Z3591,Z7272,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7322 u28 28),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z4784 u76 76) u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1894 u53 53),Z5216,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2649,(R (R Z5771 u56 56) u120 120),Z2649,Z2649⟩⟩,⟨⟨Z285,Z3873,Z7521,Z285⟩,⟨Z1193,(R Z4888 u76 76),Z1193,Z1193⟩,⟨(R u71 Z2023 71),(R (R Z5356 u90 90) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2933 57),Z6514,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z450,(R Z4100 u78 78),(R Z7734 u28 28),Z450⟩,⟨(R Z1469 u30 30),(R (R Z4973 u78 78) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5487,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R u126 Z3204 126),(R Z6995 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4490 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),(R Z5072 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2482,Z5606,Z2482,Z2482⟩,⟨Z3430,Z7153,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R Z7405 u16 16),(R u65 Z31 65)⟩,⟨Z1086,(R Z4803 u76 76),Z1086,Z1086⟩,⟨Z1931,Z5262,Z1931,Z1931⟩,⟨Z2669,Z5837,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z318 71),(R Z3927 u100 100),Z7581,(R u71 Z318 71)⟩,⟨(R u57 Z1244 57),(R (R Z4911 u78 78) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2080 u120 120),(R Z5380 u90 90),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2956 121),Z6710,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4160 u84 84),Z7776,Z493⟩,⟨Z1565,(R (R Z4994 u78 78) u100 100),Z1565,Z1565⟩,⟨(R Z2345 u125 125),(R Z5513 u93 93),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3259 u125 125),Z7055,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4579 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R (R Z5102 u84 84) u93 93),Z1717,Z1717⟩,⟨(R u57 Z2521 57),(R (R Z5644 u56 56) u120 120),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3498,(R Z7194 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3757,(R (R Z7448 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z1118,(R Z4827 u76 76),Z1118,Z1118⟩,⟨Z1962,(R (R Z5313 u90 90) u93 93),Z1962,Z1962⟩,⟨(R u117 Z2757 117),Z6031,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4006 u76 76),Z7616,(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z4934 u56 56) u78 78) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2136,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,(R Z4276 u90 90),Z615,Z615⟩,⟨(R Z1603 u93 93),(R (R (R Z5018 u56 56) u78 78) u120 120),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2382 126),(R Z5540 u93 93),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7084,Z3326,Z3326⟩⟩,⟨⟨Z885,(R (R Z4723 u56 56) u120 120),Z885,Z885⟩,⟨(R Z1760 u100 100),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2582,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2582,Z2582⟩,⟨Z3547,Z7241,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3830,(R Z7478 u16 16),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u7 Z1145 7),(R Z4858 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R Z5333 u90 90) u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z6378,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4059 u78 78) u90 90),Z7676,(R u1 Z398 1)⟩,⟨Z1386,(R Z4953 u78 78),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z5440 u56 56) u120 120),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6941 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z705,(R Z4378 u93 93),Z705,Z705⟩,⟨Z1643,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1643,Z1643⟩,⟨(R u107 Z2433 107),(R Z5570 u93 93),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3378,Z7122,Z3378,Z3378⟩⟩,⟨⟨(R Z940 u3 3),(R (R Z4750 u76 76) u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z1805 107),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2620,Z5733,Z2620,Z2620⟩,⟨Z3608,Z7278,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7347,(R u65 Z19 65)⟩,⟨Z1044,(R (R Z4788 u76 76) u90 90),Z1044,Z1044⟩,⟨(R u117 Z1900 117),(R Z5222 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2656,Z5778,Z2656,Z2656⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z7525 u28 28),(R Z295 u78 78)⟩,⟨(R Z1207 u56 56),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2035,(R Z5365 u90 90),Z2035,Z2035⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z456,(R Z4119 u78 78),(R Z7743 u28 28),Z456⟩,⟨(R u126 Z1541 126),(R (R Z4978 u78 78) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2295,Z5493,Z2295,Z2295⟩,⟨(R u126 Z3208 126),Z7016,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5078 u84 84) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z5615,Z2488,Z2488⟩,⟨Z3441,Z7160,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3710,(R Z7417 u16 16),Z35⟩,⟨(R Z1097 u30 30),(R Z4812 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z5271,Z1937,Z1937⟩,⟨Z2676,(R (R Z5850 u56 56) u120 120),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3976 u76 76) u78 78),(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7784,(R (R Z515 u3 3) u43 43)⟩,⟨Z1577,(R Z5002 u78 78),Z1577,Z1577⟩,⟨(R u62 Z2351 62),(R Z5520 u93 93),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3293 126),(R Z7069 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4623,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5109 u84 84) u93 93),Z1729,Z1729⟩,⟨(R u121 Z2541 121),(R Z5653 u100 100),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7199 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3763,(R Z7454 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1124,(R (R (R Z4835 u56 56) u76 76) u120 120),Z1124,Z1124⟩,⟨Z1968,(R Z5317 u90 90),Z1968,Z1968⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6130 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4018 u76 76),Z7625,(R u7 (R u4 Z341 4) 7)⟩,⟨Z1370,(R (R Z4939 u78 78) u90 90),Z1370,Z1370⟩,⟨(R Z2159 u44 44),(R Z5420 u93 93),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u121 Z3046 121),Z6912,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R (R (R Z4303 u56 56) u90 90) u120 120),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5030 u78 78),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2396 u78 78),(R Z5545 u93 93),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3339,Z7089,Z3339,Z3339⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4734 u76 76) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u100 100),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2589,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2589,Z2589⟩,⟨Z3566,(R Z7248 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3839,Z7494,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4863 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),(R (R Z5339 u90 90) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6410 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4071 u78 78),(R Z7691 u28 28),(R u65 Z418 65)⟩,⟨Z1391,(R Z4958 u78 78),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u108 Z3117 108),Z6953,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4411 u56 56) u93 93) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R Z5056 u78 78),Z1650,Z1650⟩,⟨(R u107 Z2439 107),(R Z5576 u93 93),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3385,(R Z7129 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z961,(R (R Z4755 u76 76) u84 84),Z961,Z961⟩,⟨Z1821,(R (R Z5194 u90 90) u93 93),Z1821,Z1821⟩,⟨Z2633,(R (R Z5740 u56 56) u120 120),Z2633,Z2633⟩,⟨Z3613,(R Z7293 u16 16),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R (R Z4794 u76 76) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1911 117),(R Z5234 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z5788,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7540,(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R Z4903 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2053 u56 56),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2945 57),Z6577,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z462,(R Z4131 u84 84),(R Z7749 u28 28),Z462⟩,⟨Z1555,(R Z4984 u78 78),Z1555,Z1555⟩,⟨Z2318,Z5498,Z2318,Z2318⟩,⟨Z3231,Z7026,Z3231,Z3231⟩⟩,⟨⟨(R Z809 u76 76),Z4532,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1700 65),(R (R Z5086 u84 84) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z5630,Z2495,Z2495⟩,⟨Z3447,Z7170,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3733,(R Z7428 u16 16),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,(R (R Z4816 u76 76) u93 93),Z1107,Z1107⟩,⟨Z1949,(R (R Z5295 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2686,(R (R Z5860 u56 56) u120 120),Z2686,Z2686⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3986 u76 76) u90 90),(R Z7594 u28 28),(R u71 Z327 71)⟩,⟨(R Z1312 u28 28),(R Z4922 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5398 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4243 u56 56) u120 120),Z7801,(R u107 Z538 107)⟩,⟨Z1586,(R Z5007 u78 78),Z1586,Z1586⟩,⟨(R u62 Z2360 62),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3315 u120 120),(R Z7073 u16 16),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u65 Z856 65),Z4647,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z5665 u100 100),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,Z7209,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3780,(R Z7463 u16 16),(R u4 Z156 4)⟩,⟨Z1128,(R (R Z4842 u76 76) u100 100),Z1128,Z1128⟩,⟨Z1973,(R Z5322 u90 90),Z1973,Z1973⟩,⟨(R (R u117 Z2771 117) u125 125),Z6226,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4023 u76 76),Z7641,(R u71 Z364 71)⟩,⟨Z1375,(R (R Z4944 u78 78) u90 90),Z1375,Z1375⟩,⟨(R u108 Z2164 108),(R Z5425 u93 93),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6932 u16 16),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4322 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1634,(R Z5037 u78 78),Z1634,Z1634⟩,⟨Z2405,(R Z5559 u93 93),Z2405,Z2405⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4738 u76 76) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1771,(R Z5170 u84 84),Z1771,Z1771⟩,⟨Z2602,Z5712,Z2602,Z2602⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R Z7502 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4877 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),(R Z5344 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2862 117),Z6470,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4082 u78 78),Z7712,(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4964 u78 78),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2228 107),Z5458,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6965,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z736 71),Z4431,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z5062 u84 84),Z1655,Z1655⟩,⟨(R u107 Z2444 107),(R Z5586 u93 93),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3413,(R Z7134 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u4 Z1828 4),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2640,(R (R Z5751 u56 56) u120 120),Z2640,Z2640⟩,⟨Z3618,(R Z7298 u16 16),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35573 ok35573)
