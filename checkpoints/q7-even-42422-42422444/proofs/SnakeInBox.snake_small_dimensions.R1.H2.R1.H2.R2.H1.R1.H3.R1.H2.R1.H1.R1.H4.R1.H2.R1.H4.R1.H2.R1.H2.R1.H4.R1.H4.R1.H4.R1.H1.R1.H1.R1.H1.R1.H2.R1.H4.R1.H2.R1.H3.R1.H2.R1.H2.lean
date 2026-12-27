import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s37970 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 17046683688) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 8486529217773582450784) (lf 13490512069) (lf 13490512069)) (node (lf 109412288167125515646877738) (lf 909808493958610964) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 83571943735320) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 12214255668) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 1103475377529241626) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023603) (lf 8781623039076013375510) (lf 2023603) (lf 2023603))) (node (node (lf 12013707411) (lf 13422362635) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461703188) (lf 8633995060882726027318) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610379350219) (lf 134703462613062) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018081) (lf 882793493264105504) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698143899) (lf 109961363914776) (lf 14698143899) (lf 14698143899)) (node (lf 141300197630113) (lf 8634103157169387765832) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976714764448) (lf 7305793435686459179020) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3457321) (lf 891809488611885104) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 11543150636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129206509461699) (lf 1103463281961631756) (lf 129206509461699) (lf 129206509461699)) (node (lf 7315497005) (lf 828750302432985110) (lf 7315497005) (lf 7315497005))) (node (node (lf 253969) (lf 105562176487464) (lf 253969) (lf 253969)) (node (lf 95119165653132) (lf 1117002666804314164) (lf 95119165653132) (lf 95119165653132)) (node (lf 1728659) (lf 1103478676735262756) (lf 1728659) (lf 1728659)) (node (lf 8523800631) (lf 6494019610548032061466) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238247673875) (lf 14630838362) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388631) (lf 8634085132875273601078) (lf 12282388631) (lf 12282388631)) (node (lf 15101305037) (lf 6272559594774731063308) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 891813892295540772) (lf 3547567) (lf 3547567))) (node (node (lf 87971266199692) (lf 94561490010152) (lf 87971266199692) (lf 87971266199692)) (node (lf 15235375299) (lf 9371927886321861476428) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7453160227091591118868) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 1071965575314260038) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 8412616112101741101100) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132727140365) (lf 1103503963892465676) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718415) (lf 747680006884605974) (lf 17114718415) (lf 17114718415))) (node (node (lf 1433735) (lf 900814492534374444) (lf 1433735) (lf 1433735)) (node (lf 1433767) (lf 1026940568519524404) (lf 1433767) (lf 1433767)) (node (lf 14966907031) (lf 1103490771497566246) (lf 14966907031) (lf 14966907031)) (node (lf 16712130745) (lf 7969885237237047148570) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619768341) (lf 17046683659) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466523) (lf 9150503900445091135552) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 675616915288408076) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 792724799251415078) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 123151745187880) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878649893058) (lf 125358956118106) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 61029808136231) (lf 7969714097152671875092) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195205) (lf 8191264204709729747014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4899151877) (lf 3375485) (lf 4899151877) (lf 4899151877)) (node (lf 3288670245) (lf 136350985551916) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1103503964429336596) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 8781442895090918227990) (lf 1007735) (lf 1007735))) (node (node (lf 5436219409) (lf 139646432870411) (lf 5436219409) (lf 5436219409)) (node (lf 12953460909) (lf 1117021358502264884) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1103500667773452336) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 828753601639006240) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715631349909) (lf 6715389545532692463640) (lf 101715631349909) (lf 101715631349909)) (node (lf 17114259615) (lf 8412634141893413404744) (lf 17114259615) (lf 17114259615)) (node (lf 53332555800609) (lf 8191093036038052151308) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244315) (lf 999890383050244134) (lf 3244315) (lf 3244315))) (node (node (lf 12953329817) (lf 1008916274136809512) (lf 12953329817) (lf 12953329817)) (node (lf 13893165251) (lf 139653412798566) (lf 13893165251) (lf 13893165251)) (node (lf 16711999717) (lf 7305703368091958116372) (lf 16711999717) (lf 16711999717)) (lf 3490125)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 1026943867054456872) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 8634112177562782056544) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 999880487445594132) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9887797105876965343236) (lf 900803497418096664) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 59926672416805) (lf 1144014369366392884) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750363153) (lf 84670650384410) (lf 53331750363153) (lf 53331750363153)) (node (lf 1108019663920054450) (lf 6493992588950267789338) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161207443) (lf 1008916274136809483) (lf 14161207443) (lf 14161207443)) (node (lf 1396146124410372118) (lf 123157516910646) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 999920078253867210) (lf 1103500669518282826) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 909815091028377632) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698143899) (lf 8633977029991542095896) (lf 14698143899) (lf 14698143899)) (node (lf 5033730115) (lf 9372062992111659581512) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214430691488) (lf 909804095912099852) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3244331) (lf 8191327243009885143088) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 1053936877918650412) (lf 94569074278532) (lf 94569074278532)) (node (lf 8634004080183119200394) (lf 675616918174089228) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291503) (lf 8191075027137100775446) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 647199) (lf 327691) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 1026932871938015284) (lf 3288719399) (lf 3288719399)) (node (lf 14564352199) (lf 1103490771363348516) (lf 14564352199) (lf 14564352199)) (node (lf 16712130743) (lf 8781415875692177211418) (lf 16712130743) (lf 16712130743))) (node (node (lf 1252017190694215698) (lf 15033524320) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 9076626847213796245654) (lf 9371972910223507357750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 7305577262904345001996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227913) (lf 7305793448880598712356) (lf 3227913) (lf 3227913))) (node (node (lf 120957017686156) (lf 918828887084204072) (lf 120957017686156) (lf 120957017686156)) (node (lf 55530505150531) (lf 9371954907919625748556) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604257418382426180) (lf 8781325800401094754324) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359031) (lf 122058139484240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192706764834) (lf 8043699245025388494892) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 100344827939109294114947084) (lf 675621316220600340) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407411994799) (lf 6494019608349008805910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 26941189365801) (lf 1144034160575987764) (lf 26941189365801) (lf 26941189365801)) (node (lf 999917878626533526) (lf 1103503965637296166) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 9445854497302812229816) (lf 8781559990880253329434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48930482233367) (lf 1117015861950873696) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581239) (lf 125357211287616) (lf 1581239) (lf 1581239)) (node (lf 17114587355) (lf 6493947545257412608012) (lf 17114587355) (lf 17114587355)) (node (lf 3178773) (lf 909828290939273254) (lf 3178773) (lf 3178773))) (node (node (lf 14966579351) (lf 136347495333928) (lf 14966579351) (lf 14966579351)) (node (lf 1026932878448541828) (lf 139652607492186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911075) (lf 7305649324896429572116) (lf 16040911075) (lf 16040911075)) (node (lf 3211591) (lf 8191327255104513048646) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1188972293469110276) (lf 3473789) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 1103478675795738646) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 972878684648833046) (lf 1007715) (lf 1007715))) (node (node (lf 96767761850508) (lf 981884780365135883) (lf 96767761850508) (lf 96767761850508)) (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 134703731900490) (lf 16711884953) (lf 16711884953)) (node (lf 17249067255) (lf 828755800662294560) (lf 17249067255) (lf 17249067255))) (node (node (lf 828750302635278484) (lf 9150359763266782461976) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 21475369008) (lf 9371864833728054919240) (lf 21475369008) (lf 21475369008)) (node (lf 12986944728738600517664) (lf 6494019602851450667020) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 101166478917674) (lf 3211553) (lf 3211553))) (node (node (lf 15101075617) (lf 13690830888) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8412724223781565628506) (lf 1646665) (lf 1646665)) (node (lf 16711999689) (lf 882806691967041556) (lf 16711999689) (lf 16711999689)) (lf 3260753)))) (node (node (node (node (lf 548883) (lf 3440993) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 1053967664244621352) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291179273090748661770) (lf 9372063005305799114848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 6272586621870053474326) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 13758505101) (lf 1026904286984699928) (lf 13758505101) (lf 13758505101)) (node (lf 11068532859376786243596) (lf 1026926274868150324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396644407632502259728) (lf 134702523744288) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958517) (lf 6494001596149522546714) (lf 958517) (lf 958517))) (node (node (lf 29138736029715) (lf 1053952273296474184) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396180759362191382) (lf 136351656640566) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999919527894007962) (lf 134706147213392) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 7305658340891777351716) (lf 3227907) (lf 3227907))) (node (node (lf 14832378011) (lf 119856968712216) (lf 14832378011) (lf 14832378011)) (node (lf 13356277955) (lf 126457528238156) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 5903633724897170210836) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 107764488208452) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 100067101294636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1103473177566429196) (lf 1679437) (lf 1679437)) (node (lf 110621361574202983892762670) (lf 7305649325995941199894) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187975) (lf 125351036780555) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 1144026463994478644) (lf 7449468967) (lf 7449468967)) (node (lf 14967054487) (lf 1103503965503078436) (lf 14967054487) (lf 14967054487)) (node (lf 16577781943) (lf 7969786158045244817434) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 15435874315) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184537) (lf 9372062982216054931510) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913153249393756454942) (lf 8191020978444014092300) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 7969885242734605287460) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 1026915279751708712) (lf 6375612447) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 9371972922318135263308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13134604257418382180388) (lf 6493947549655459119124) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522871) (lf 891820483728162884) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 819750800901554310) (lf 8633995055385167888428) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 1103478675661520916) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372022478413690945710) (lf 7969759134248457289750) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2214731789) (lf 105562444922932) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 1117015860944044084) (lf 35737416572945) (lf 35737416572945)) (node (lf 1108007568218308758) (lf 1103492970789290026) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007725) (lf 8781623041275036631066) (lf 1007725) (lf 1007725))) (node (node (lf 5972893717) (lf 1144039658134208523) (lf 5972893717) (lf 5972893717)) (node (lf 17114341559) (lf 139650862661696) (lf 17114341559) (lf 17114341559)) (node (lf 17114587295) (lf 8781343810401557757964) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 1071957877524906022) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 981884780365135912) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630151028807) (lf 136354475212896) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 828753600833699860) (lf 16040911047) (lf 16040911047)) (lf 3342663))) (node (node (node (lf 1188989886728962064) (lf 3383707) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11611234467) (lf 9150593961442522431532) (lf 11611234467) (lf 11611234467)) (node (lf 7449862223) (lf 1103492969447112726) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 891795194960723990) (lf 679987) (lf 679987))) (node (node (lf 5570207763) (lf 12886007872) (lf 5570207763) (lf 5570207763)) (node (lf 3691405331) (lf 109963377180726) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 134706147819630) (lf 1794139) (lf 1794139)) (node (lf 17114783967) (lf 882806692772347936) (lf 17114783967) (lf 17114783967))) (node (node (lf 972878685320454294) (lf 7379517368183718068248) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12953526449) (lf 126457259802696) (lf 12953526449) (lf 12953526449)) (node (lf 123710025212121) (lf 7969759128750899150860) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178789) (lf 7969885246033140170794) (lf 3178789) (lf 3178789))) (node (node (lf 1335331) (lf 1117004865827602472) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8634103167064992415834) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040009) (lf 999900282278887444) (lf 2040009) (lf 2040009)) (lf 3342675)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1144050653250650152) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206509478091) (lf 9372063010803357253738) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742797) (lf 7969687076654419230742) (lf 7315742797) (lf 7315742797))) (node (node (lf 112711552835717) (lf 94560953106443) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 13422362676) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586579) (lf 1103500666699710496) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 747682205907861530) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876947) (lf 13691347020) (lf 10268876947) (lf 10268876947)) (node (lf 12416639143) (lf 8634058111277509328950) (lf 12416639143) (lf 12416639143)) (node (lf 6510321741) (lf 5682263784414951669772) (lf 6510321741) (lf 6510321741)) (node (lf 3318163) (lf 7305703376888051138596) (lf 3318163) (lf 3318163))) (node (node (lf 10805747853) (lf 128653061865496) (lf 10805747853) (lf 10805747853)) (node (lf 13624729795) (lf 8412697194487219961932) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 6493929535256949604372) (lf 15772475619) (lf 15772475619)) (node (lf 3211569) (lf 909835988728627270) (lf 3211569) (lf 3211569)))) (node (node (node (lf 172037) (lf 3211631) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 8412580083304722071596) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710733) (lf 1103490769752735756) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 6494001593950499291158) (lf 16040943791) (lf 16040943791))) (node (node (lf 1302667) (lf 136348502523944) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 15435874356) (lf 16040468655) (lf 16040468655)) (node (lf 14967005383) (lf 101166210785318) (lf 14967005383) (lf 14967005383)) (node (lf 206716307161204) (lf 891813891624452122) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12282159251) (lf 16644104312) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475160) (lf 8486403099391829803072) (lf 136351858475160) (lf 136351858475160)) (node (lf 123710025195727) (lf 6272568601973985820684) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293453) (lf 8781623046772594769956) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 100059182432296) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311491) (lf 9150639015030982262860) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 7969687075554907602964) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440961) (lf 972885277557784644) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 123156845821996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 81371712847892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105521) (lf 7453277321781414592534) (lf 2105521) (lf 2105521))) (node (node (lf 401425) (lf 119852807651339) (lf 401425) (lf 401425)) (node (lf 106114751783085) (lf 1117018059967332404) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 1103489672657010736) (lf 66526963769369) (lf 66526963769369)) (node (lf 2105565) (lf 7305649331493499338784) (lf 2105565) (lf 2105565))) (node (node (lf 119307280507029) (lf 10200875032) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499295) (lf 9371972915721065496640) (lf 1499295) (lf 1499295)) (node (lf 53332690051105) (lf 720652911562194956) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293463) (lf 891803991053746214) (lf 3293463) (lf 3293463))) (node (node (lf 10805829785) (lf 12885426216) (lf 10805829785) (lf 10805829785)) (node (lf 1468229558850871362) (lf 136354743648356) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 15503777959) (lf 6494019607249497178132) (lf 15503777959) (lf 15503777959)) (lf 3293515))) (node (node (node (lf 352267) (lf 3506559) (lf 352267) (lf 352267)) (node (lf 15772016811) (lf 9150638997438796218412) (lf 15772016811) (lf 15772016811)) (node (lf 14966972615) (lf 1071939182538899478) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 7969903249436533407766) (lf 2007251) (lf 2007251))) (node (node (lf 3422773267) (lf 1026926277485690944) (lf 3422773267) (lf 3422773267)) (node (lf 1466531) (lf 9150485880549023481910) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961290) (lf 1103500669115629636) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105599) (lf 972878685319921696) (lf 2105599) (lf 2105599))) (node (node (lf 1270064574753816586) (lf 7379562404179991855128) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17248559265) (lf 8265123239698251857992) (lf 17248559265) (lf 17248559265)) (node (lf 141302345490593) (lf 891813890684928012) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 972878686393663536) (lf 3227943) (lf 3227943))) (node (node (lf 3422871587) (lf 15301640232) (lf 3422871587) (lf 3422871587)) (node (lf 5436416069) (lf 9150621008329054142554) (lf 5436416069) (lf 5436416069)) (node (lf 61030076604459) (lf 891794095449096212) (lf 61030076604459) (lf 61030076604459)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1026940568519524392) (lf 11476983971) (lf 11476983971)) (node (lf 14564270279) (lf 8634103170363527299168) (lf 14564270279) (lf 14564270279)) (node (lf 109412288176132714901618730) (lf 7969903248337021779988) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1663115) (lf 83571943833624) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 981884780365135924) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 134702523695130) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 6051252716781923729434) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 13422911560) (lf 14161191059) (lf 14161191059)) (node (lf 11363716796102272647188) (lf 9150503894947532996662) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 121510733373595) (lf 1103500669249847366) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 891800692518862880) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269907) (lf 8043681219631762702360) (lf 1269907) (lf 1269907)) (node (lf 1153027619828400288) (lf 9150611991234194735176) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445746397716005191840) (lf 7453367388276404027404) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522857) (lf 7969885249331675054128) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 981879282806980652) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129207314800843) (lf 666609718919331852) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 7305631311597431685142) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 109960223064104) (lf 253963) (lf 253963)) (node (lf 96768634421388) (lf 1144024264971190324) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698569923) (lf 134702523777060) (lf 14698569923) (lf 14698569923)) (node (lf 7986798647) (lf 7453250302382673575962) (lf 7986798647) (lf 7986798647))) (node (node (lf 30238650343447) (lf 14630469643) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843421) (lf 6493920523659648335884) (lf 1843421) (lf 1843421)) (node (lf 3383707) (lf 101166076264484) (lf 3383707) (lf 3383707))) (node (node (lf 120957017735316) (lf 819749693805658152) (lf 120957017735316) (lf 120957017735316)) (node (lf 8338874188302428700867) (lf 8412724216084984234060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8634112179769926238370) (lf 675621313334919188) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 111063023091786) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8633977040986658373676) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 1103512759985618956) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 7969741119849947774998) (lf 17114718383) (lf 17114718383))) (node (node (lf 1695879) (lf 900814488306286603) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 1035947767908483124) (lf 16040452263) (lf 16040452263)) (node (lf 16577716375) (lf 1103492970520854566) (lf 16577716375) (lf 16577716375)) (node (lf 17249018073) (lf 909811792493494298) (lf 17249018073) (lf 17249018073))) (node (node (lf 1677910037) (lf 1026940571136852058) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 9371864829330008408128) (lf 1400987) (lf 1400987)) (node (lf 140202833862863) (lf 8781325796003048243212) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260687) (lf 7969786164642314584102) (lf 3260687) (lf 3260687))) (node (node (lf 1302683) (lf 125351036878888) (lf 1302683) (lf 1302683)) (node (lf 918844288368394372) (lf 126458467762266) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 65427854647335) (lf 6125057704176870785044) (lf 65427854647335) (lf 65427854647335)) (node (lf 3227973) (lf 972886377069412422) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899151889) (lf 3391869) (lf 4899151889) (lf 4899151889)) (node (lf 1333091880732508196) (lf 139649520484396) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6376005711) (lf 1103469879702585366) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 1144042956669141044) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 1103503966308384816) (lf 15101272217) (lf 15101272217)) (node (lf 1720444884832141422) (lf 7305658338692754096160) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 119307817394325) (lf 7379472332187444281368) (lf 119307817394325) (lf 119307817394325)) (node (lf 1144019870683611294) (lf 8486421118188385828936) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 53332555735073) (lf 828753600296828940) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277083) (lf 8191327237512327004198) (lf 3277083) (lf 3277083))) (node (node (lf 15100813465) (lf 1026930672914726952) (lf 15100813465) (lf 15100813465)) (node (lf 15503777987) (lf 136355146301546) (lf 15503777987) (lf 15503777987)) (node (lf 15504023753) (lf 792714903646765076) (lf 15504023753) (lf 15504023753)) (lf 3178833)))) (node (node (node (node (lf 286731) (lf 3342687) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1035951066443415592) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 9150621011627589025888) (lf 50032947060803) (lf 50032947060803)) (node (lf 129207851638955) (lf 1071938082557263892) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11068262641749675245580) (lf 918839882200645684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 1103472079396962336) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 828752501724708890) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1026930675263766600) (lf 12013756563) (lf 12013756563)) (node (lf 1396180759362289702) (lf 125356540198966) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 999920078253867162) (lf 1103512764146368586) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 8191327234213792120864) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 9150485864056349065240) (lf 14698111123) (lf 14698111123)) (node (lf 5570601027) (lf 119860458373196) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 7969903243938975268876) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 8781623053369664536624) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 1116987273641361452) (lf 125355869642914) (lf 125355869642914)) (node (lf 8634058124478226456714) (lf 1103466580496564236) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503516619794991923246) (lf 6125057705276382412822) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647215) (lf 119852807553035) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1035940071326974004) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 1103492970386636836) (lf 14564352151) (lf 14564352151)) (node (lf 17114783975) (lf 7231916395095520575514) (lf 17114783975) (lf 17114783975))) (node (node (lf 1252030384833749010) (lf 15301927012) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 106115288719513) (lf 9150620988537844842550) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 7453151215494289850380) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260681) (lf 7969876235535350530084) (lf 3260681) (lf 3260681))) (node (node (lf 1302559) (lf 11543085096) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 8486529206778466173004) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 6051225691885624573972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408183) (lf 999917876880851032) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3539315) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109426215) (lf 8265060173910305767468) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100344827939107644646129676) (lf 1103469879568367636) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773485263) (lf 7231889371298733047830) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842271574581133446) (lf 1026915282100977708) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622125) (lf 1026943867054456884) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568621060246) (lf 1103512761730449446) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1040507) (lf 999883785980477466) (lf 1040507) (lf 1040507))) (node (node (lf 5972893719) (lf 1117015862219309152) (lf 5972893719) (lf 5972893719)) (node (lf 1581231) (lf 126456722931776) (lf 1581231) (lf 1581231)) (node (lf 14967070879) (lf 828747003226963980) (lf 14967070879) (lf 14967070879)) (node (lf 3195157) (lf 101166210482214) (lf 3195157) (lf 3195157))) (node (node (lf 1826975) (lf 139646432870440) (lf 1826975) (lf 1826975)) (node (lf 1026932878649892996) (lf 125359358771296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15504007367) (lf 738671708118220820) (lf 15504007367) (lf 15504007367)) (node (lf 3227975) (lf 999910174259544138) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1188989885655154692) (lf 3506557) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 10994736874783114616842) (lf 9371927868729675431980) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 1007667) (lf 999900282413105174) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 8043645207327418089526) (lf 3691421747) (lf 3691421747)) (node (lf 123709622395033) (lf 16443179088) (lf 123709622395033) (lf 123709622395033)) (node (lf 17249067247) (lf 828759099197227040) (lf 17249067247) (lf 17249067247))) (node (node (lf 972865490711134356) (lf 900803493190074392) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 21475368992) (lf 119860189937736) (lf 21475368992) (lf 21475368992)) (node (lf 12986944728738600452128) (lf 828755799320117260) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244321) (lf 972878685991010346) (lf 3244321) (lf 3244321))) (node (node (lf 106113677861009) (lf 981896874993221672) (lf 106113677861009) (lf 106113677861009)) (node (lf 44535120453701) (lf 9150593986731289870426) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040037) (lf 891813891221798932) (lf 2040037) (lf 2040037)) (lf 3293521)))) (node (node (node (node (lf 548899) (lf 3490145) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1117018059967332392) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291233317385788735498) (lf 9150639028225121796196) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207784521898) (lf 6493947550754970746902) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112711552868493) (lf 1035911486239457304) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 1035933474257109044) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632368042000) (lf 1103489671583268896) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2040053) (lf 828753601236353050) (lf 2040053) (lf 2040053))) (node (node (lf 10182836929063844724740) (lf 1117002667811340360) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416639155) (lf 139650191573046) (lf 12416639155) (lf 12416639155)) (node (lf 1810525) (lf 1103503968992739416) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 747687703466000420) (lf 3252619) (lf 3252619))) (node (node (lf 10403094669) (lf 123155503644696) (lf 10403094669) (lf 10403094669)) (node (lf 13624713411) (lf 128656551526476) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 6051207677487115059220) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 972885284000301124) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 8412535047308448284716) (lf 125355869642884) (lf 125355869642884)) (node (lf 44535388921925) (lf 1103475376589717516) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 738672807629848598) (lf 16040943847) (lf 16040943847))) (node (node (lf 1302673) (lf 126452897726504) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 14630469684) (lf 11879702699) (lf 11879702699)) (node (lf 16577667271) (lf 1103512761596231716) (lf 16577667271) (lf 16577667271)) (node (lf 2023607) (lf 8191147086930162090010) (lf 2023607) (lf 2023607))) (node (node (lf 10268893331) (lf 15704580202) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897432) (lf 109964048269376) (lf 105565532897432) (lf 105565532897432)) (node (lf 12913288357932668928030) (lf 8781316788803793485836) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195149) (lf 8191246171619522560036) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1053936877918584872) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 8634112166567665778764) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789637) (lf 7305604288900155785236) (lf 15369789637) (lf 15369789637)) (node (lf 3350935) (lf 7969885260326791331908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 9150503889449974857772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027460) (lf 134702523645972) (lf 120960038027460) (lf 120960038027460)) (node (lf 2105583) (lf 8781415873493153955862) (lf 2105583) (lf 2105583))) (node (node (lf 3288473613) (lf 109960223064116) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1144037459110920244) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 134701583564842) (lf 1777753) (lf 1777753)) (node (lf 893021) (lf 6125057710773940551712) (lf 893021) (lf 893021))) (node (node (lf 5972959257) (lf 774702701744554008) (lf 5972959257) (lf 5972959257)) (node (lf 17114341551) (lf 8412697187890150195264) (lf 17114341551) (lf 17114341551)) (node (lf 9371954918371161129118) (lf 6272613637970259607564) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 7305793449980110340134) (lf 3211543) (lf 3211543))) (node (node (lf 10625612834976808763408) (lf 1008906378532012072) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1468216364308684866) (lf 139653010145376) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16040911015) (lf 7305658332095684329492) (lf 16040911015) (lf 16040911015)) (lf 3162443))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 8634103141776224976940) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 134700241387542) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 7969885235038023893014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 12885426187) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 8265042165009354391606) (lf 1499315) (lf 1499315)) (node (lf 52233044189267) (lf 1103490773510832196) (lf 52233044189267) (lf 52233044189267)) (node (lf 17114718431) (lf 891813892027105312) (lf 17114718431) (lf 17114718431))) (node (node (lf 972878685320454292) (lf 7527091320773662916632) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12953526433) (lf 128656283091016) (lf 12953526433) (lf 12953526433)) (node (lf 123710025212065) (lf 8191120057635816423436) (lf 123710025212065) (lf 123710025212065)) (node (lf 3195173) (lf 882806693846089776) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1144026463994478632) (lf 2617548835) (lf 2617548835)) (node (lf 5436416071) (lf 9150612001129799385178) (lf 5436416071) (lf 5436416071)) (node (lf 136354878750920) (lf 7305793440084505690132) (lf 136354878750920) (lf 136354878750920)) (lf 3211609)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 819749693805723692) (lf 55528088969221) (lf 55528088969221)) (node (lf 120410282221763) (lf 16443179131) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315742765) (lf 8191048005539336503318) (lf 7315742765) (lf 7315742765))) (node (node (lf 13758734477) (lf 9060122664) (lf 13758734477) (lf 13758734477)) (node (lf 96768634470564) (lf 981894675969933364) (lf 96768634470564) (lf 96768634470564)) (node (lf 1522266157645053970) (lf 1103503965234642976) (lf 1522266157645053970) (lf 1522266157645053970)) (node (lf 8121147495) (lf 7969741122048971030554) (lf 8121147495) (lf 8121147495))) (node (node (lf 10268876933) (lf 1053954472319729740) (lf 10268876933) (lf 10268876933)) (node (lf 12416639127) (lf 9150566945342316298294) (lf 12416639127) (lf 12416639127)) (node (lf 15101305051) (lf 5903624713299868942348) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 792723699739787300) (lf 3326211) (lf 3326211))) (node (node (lf 14832378005) (lf 136349643374616) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 8486484170782192386124) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 108863999836230) (lf 3244337) (lf 3244337)))) (node (node (node (lf 303109) (lf 3244399) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 7527172396562072010796) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132727140421) (lf 1103492968776024076) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 828753600967917590) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433739) (lf 136347495235595) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 15704342580) (lf 11745452199) (lf 11745452199)) (node (lf 14967005335) (lf 134702523793446) (lf 14967005335) (lf 14967005335)) (node (lf 1693419988264583256) (lf 909828290133966874) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282224791) (lf 16643981323) (lf 12282224791) (lf 12282224791)) (node (lf 1116998273120780440) (lf 9371846814931498893376) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202833862875) (lf 6493929530858903093260) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326221) (lf 828755801064947750) (lf 3326221) (lf 3326221))) (node (node (lf 10805829783) (lf 105557411659816) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 9371999943915899535436) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 8191048004439824875540) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 999906875724660804) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 125355869110316) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960037978252) (lf 134700107169812) (lf 120960037978252) (lf 120960037978252)) (node (lf 17181819056) (lf 792716003158392854) (lf 17181819056) (lf 17181819056))) (node (node (lf 663569) (lf 125353386082356) (lf 663569) (lf 663569)) (node (lf 11879702701) (lf 1144039658134208564) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 1103490772168654896) (lf 66526426767385) (lf 66526426767385)) (node (lf 2007261) (lf 738678305187987488) (lf 2007261) (lf 2007261))) (node (node (lf 101715631349911) (lf 1026904284635398168) (lf 101715631349911) (lf 101715631349911)) (node (lf 2089143) (lf 112163608428616) (lf 2089143) (lf 2089143)) (node (lf 53332690018385) (lf 6272631652368769122316) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 7969885243834116915238) (lf 3326231) (lf 3326231))) (node (node (lf 12953329823) (lf 1026926274868150312) (lf 12953329823) (lf 12953329823)) (node (lf 13490512067) (lf 139653278580836) (lf 13490512067) (lf 13490512067)) (node (lf 131407143297191) (lf 7305676346494193844244) (lf 131407143297191) (lf 131407143297191)) (lf 3342667))) (node (node (node (lf 614411) (lf 3539327) (lf 614411) (lf 614411)) (node (lf 15771984035) (lf 9371999926323713490988) (lf 15771984035) (lf 15771984035)) (node (lf 16040714439) (lf 1103512760656707606) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 972859988790345750) (lf 2007219) (lf 2007219))) (node (node (lf 5570256915) (lf 1053947875249963072) (lf 5570256915) (lf 5570256915)) (node (lf 1466515) (lf 112162400469046) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357961242) (lf 1103503967650562116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249067233) (lf 999900283084193824) (lf 17249067233) (lf 17249067233))) (node (node (lf 10404368998033136959498) (lf 105563317338136) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 8634058121173113978952) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 909828289194442764) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 999900284157935664) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 15435874344) (lf 11208532131) (lf 11208532131)) (node (lf 5973286981) (lf 9150639022727563657306) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133265261609034) (lf 7969885233938512265236) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3440987))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1035947767908483112) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 9150612004428334268512) (lf 14564270277) (lf 14564270277)) (node (lf 131407411962059) (lf 8781559987581718446100) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 819738704125280280) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1026920777309929524) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1103492969715548186) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 981894678989979720) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461588500) (lf 9371864823832450269238) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066955) (lf 1103512763877933126) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105569) (lf 7969885240535582031904) (lf 2105569) (lf 2105569))) (node (node (lf 14698111123) (lf 8265042148516679974936) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 9150639012831959007304) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 891789697402585100) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3162411) (lf 8191246178216592326704) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1008900880973856812) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 675616917771436044) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826438324327) (lf 720658409120333846) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385035) (lf 112159246352424) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 13690830900) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 101166076616740) (lf 14698569875) (lf 14698569875)) (node (lf 17114800375) (lf 765696604417376282) (lf 17114800375) (lf 17114800375))) (node (node (lf 30238650327059) (lf 15033491552) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282290327) (lf 8486529194683838267446) (lf 12282290327) (lf 12282290327)) (node (lf 1810637) (lf 828743704692031500) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 972878685588357156) (lf 3178761) (lf 3178761))) (node (node (lf 120957017735308) (lf 864785690750451752) (lf 120957017735308) (lf 120957017735308)) (node (lf 1613893) (lf 8634085144969901506636) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969669061156398088212) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 972888582535184458) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012546469922) (lf 9371846803936382615596) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 100344827939109294114947140) (lf 675621315817947156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485287) (lf 8191102048734865047574) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433759) (lf 11543830572) (lf 1433759) (lf 1433759)) (node (lf 1958063) (lf 1053962166686400564) (lf 1958063) (lf 1958063)) (node (lf 16577519767) (lf 134701315129382) (lf 16577519767) (lf 16577519767)) (node (lf 17249018041) (lf 7969903251635556663322) (lf 17249018041) (lf 17249018041))) (node (node (lf 48929945346069) (lf 1053962168901124186) (lf 48929945346069) (lf 48929945346069)) (node (lf 12013887643) (lf 119859653066816) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 6125012663782550487052) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293455) (lf 882806693175001126) (lf 3293455) (lf 3293455))) (node (node (lf 14966579355) (lf 126450682724392) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 128657491050586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219110) (lf 6493992585651732906004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342661) (lf 999907975236288582) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4899282961) (lf 3416479) (lf 4899282961) (lf 4899282961)) (node (lf 1400875) (lf 8412697176895033917484) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1103472078725873686) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 12214919222) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 1144050653250650164) (lf 12953460881) (lf 12953460881)) (node (lf 16711885001) (lf 134703329247300) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884832141406) (lf 747685504442744864) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 119309428007061) (lf 94568200896536) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 8633995070778330677320) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 7305658327697637818380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326235) (lf 7969786166841337839658) (lf 3326235) (lf 3326235))) (node (node (lf 12953329809) (lf 1117002666804314152) (lf 12953329809) (lf 12953329809)) (node (lf 15503843527) (lf 139653681234026) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 7969786154746709934100) (lf 2040039) (lf 2040039)) (lf 3211601)))) (node (node (node (node (lf 548875) (lf 3375457) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 1053965465221333032) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 9150639026026098540640) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139978) (lf 8191327227616722354196) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 112709673787525) (lf 981868290710913048) (lf 112709673787525) (lf 112709673787525)) (node (lf 11068532859376786292772) (lf 12885426228) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396576851988690042896) (lf 1103473178908606496) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 991349) (lf 7453223280784909303834) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 1035937874518523976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396180759362289686) (lf 126456051843126) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 999920078253801626) (lf 134704670638160) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 828753601907441700) (lf 3187075) (lf 3187075))) (node (node (lf 10805797013) (lf 9371846792941266337816) (lf 10805797013) (lf 10805797013)) (node (lf 5033746499) (lf 123158993305676) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 8191327223218675843084) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 891820490707484740) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335443) (lf 3539303) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 1144008871808237612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8634058123378647646346) (lf 1103469879031496716) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538449985582) (lf 6272631657866327261206) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593105864873607178) (lf 123154362794024) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 3154468903) (lf 1053954470104891444) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 134701180911652) (lf 14967054535) (lf 14967054535)) (node (lf 2089207) (lf 7453277323980437848090) (lf 2089207) (lf 2089207))) (node (node (lf 1252030385236410391) (lf 15301640203) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 136902151184567) (lf 9371981917422762115126) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701855) (lf 666609716033650700) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 8191237164420267802660) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 981879282806915112) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181701) (lf 8634103159368411021388) (lf 42336097181701) (lf 42336097181701)) (node (lf 13134604253569890156580) (lf 6125012668180596998164) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424567) (lf 1071975470918910040) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109418018) (lf 8412634126500250615852) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 121509793849541) (lf 1103472078591655956) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485231) (lf 7453250300183650320406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 1053936880133685292) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 1035951066443415604) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108004269683425430) (lf 134702523826218) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1007723) (lf 1071941381092147226) (lf 1007723) (lf 1007723))) (node (node (lf 2214797333) (lf 1053967664244621323) (lf 2214797333) (lf 2214797333)) (node (lf 1581215) (lf 128655746220096) (lf 1581215) (lf 1581215)) (node (lf 140202699612367) (lf 7453178237092054122508) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227925) (lf 972878685722574886) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 864791188308672552) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 126458870415456) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 7969732111551181389844) (lf 15504007335) (lf 15504007335)) (node (lf 3260743) (lf 999917870841004112) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1188989886728896516) (lf 3539325) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 10994736874783047434250) (lf 8412724198492798189612) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 7305793441184017317910) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1144014369366392843) (lf 1543675923) (lf 1543675923)) (node (lf 3557187603) (lf 8412580088802280210486) (lf 3557187603) (lf 3557187603)) (node (lf 136904298930329) (lf 134704671424600) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249067231) (lf 7305703374689027883040) (lf 17249067231) (lf 17249067231))) (node (node (lf 7969822190145161576596) (lf 10200973336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926222913568) (lf 123158724870216) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738332016672) (lf 7453250294686092181516) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277089) (lf 999900283755282474) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454617) (lf 1026932871938015272) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166964805) (lf 9371954915616207143002) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876169) (lf 101165002522644) (lf 1876169) (lf 1876169)) (lf 3342673)))) (node (node (node (node (lf 9518817198302440800260) (lf 3514795) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 29140078370853) (lf 1144039658134208552) (lf 29140078370853) (lf 29140078370853)) (node (lf 113813212455107) (lf 9371999957110039068772) (lf 113813212455107) (lf 113813212455107)) (node (lf 1071985919098699946) (lf 7305604289999667413014) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11610988677) (lf 1116976279532273688) (lf 11610988677) (lf 11610988677)) (node (lf 97318390292621) (lf 1116998268757737524) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1103490771094913056) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 7231871359099246788634) (lf 2007269) (lf 2007269))) (node (node (lf 1243006692703223812) (lf 1144024265575612488) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107957927) (lf 8265123229802647207990) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321755) (lf 1103512765488545886) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 7969741127546529169444) (lf 3260675) (lf 3260675))) (node (node (lf 14832328853) (lf 125354526933016) (lf 14832328853) (lf 14832328853)) (node (lf 14161584323) (lf 136353133035596) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 6124994653782087483412) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 999906881764573252) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3457387) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 7527136367765052981292) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 134702523580428) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718443) (lf 7969732112650693017622) (lf 17114718443) (lf 17114718443))) (node (node (lf 1433745) (lf 126453166161960) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 15033172020) (lf 11879702695) (lf 11879702695)) (node (lf 14564253847) (lf 1103475378334548006) (lf 14564253847) (lf 14564253847)) (node (lf 2039929) (lf 8781442897289941483546) (lf 2039929) (lf 2039929))) (node (node (lf 10671562903) (lf 15704342539) (lf 10671562903) (lf 10671562903)) (node (lf 136352328261814) (lf 8043681241621995257920) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 5682272791614206427148) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244301) (lf 972867685371740196) (lf 3244301) (lf 3244301))) (node (node (lf 6375596059) (lf 1116987273641295912) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 9150621000632472748108) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369789605) (lf 7453178241490100633620) (lf 15369789605) (lf 15369789605)) (node (lf 3375425) (lf 8191246189211708604484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 9371864818334892130348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713499443340) (lf 1103489670777962516) (lf 112713499443340) (lf 112713499443340)) (node (lf 1958065) (lf 7231916392896497319958) (lf 1958065) (lf 1958065))) (node (node (lf 5435957261) (lf 1105972) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681342992) (lf 1035953265466703924) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769417) (lf 1103512761998884906) (lf 66526963769417) (lf 66526963769417)) (node (lf 1711434936395595868) (lf 6493992592248802672672) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 88520954929301) (lf 83566373699608) (lf 88520954929301) (lf 88520954929301)) (node (lf 17114341535) (lf 8486484164185122619456) (lf 17114341535) (lf 17114341535)) (node (lf 1843297) (lf 7305631306099873546252) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 882796791798988838) (lf 3227927) (lf 3227927))) (node (node (lf 10625756950164884619280) (lf 1026920777309929512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027736546106405347394) (lf 126459138850916) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 16577781959) (lf 747678907372978196) (lf 16577781959) (lf 16577781959)) (lf 3195211))) (node (node (node (lf 106507) (lf 3441023) (lf 106507) (lf 106507)) (node (lf 15772000427) (lf 9150611975841031946284) (lf 15772000427) (lf 15772000427)) (node (lf 14966972619) (lf 1103500666028621846) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 3422740499) (lf 12886040640) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 8412616117599299239990) (lf 12282388643) (lf 12282388643)) (node (lf 51133398278219) (lf 1103492972534120516) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153061708850118878) (lf 909828290536620064) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 136352864600136) (lf 17248559289) (lf 17248559289)) (node (lf 141302345490649) (lf 8781415867995595816972) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 14630469672) (lf 2885984291) (lf 2885984291)) (node (lf 5973286983) (lf 9371972930014716657754) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 882786896194338836) (lf 1925227) (lf 1925227)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 29140078338053) (lf 864785690750517292) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206375243971) (lf 134703328747588) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315693645) (lf 8781343815899115896854) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 3489988619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 1026930672914726964) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794259) (lf 1103473179177041956) (lf 1794259) (lf 1794259)) (node (lf 8121147447) (lf 8191102050933888303130) (lf 8121147447) (lf 8121147447))) (node (node (lf 83572884127876) (lf 1117004867103031372) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577405111) (lf 8412724203990356328502) (lf 16577405111) (lf 16577405111)) (node (lf 14832853197) (lf 6051198665889813790732) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935))) (node (node (lf 14832377997) (lf 139648178307096) (lf 14832377997) (lf 14832377997)) (node (lf 15235342531) (lf 8634058123372137234508) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7231799298206673846292) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 972886383511928902) (lf 3309873) (lf 3309873)))) (node (node (node (lf 565253) (lf 3285391) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 109962706092076) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 134699570298892) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 7305658333195195957270) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695883) (lf 136348770959400) (lf 1695883) (lf 1695883)) (node (lf 1433771) (lf 16643981364) (lf 1433771) (lf 1433771)) (node (lf 14161600663) (lf 101166210834470) (lf 14161600663) (lf 14161600663)) (node (lf 206716307144792) (lf 101165405175834) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6715326495144419672198) (lf 16644137080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136352328261784) (lf 112163071557696) (lf 136352328261784) (lf 136352328261784)) (node (lf 123710025195679) (lf 7305586270103599759372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162383) (lf 828759099599880230) (lf 3162383) (lf 3162383))) (node (node (lf 1319071) (lf 426024) (lf 1319071) (lf 1319071)) (node (lf 112713432342661) (lf 9372062994310682837068) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029808365607) (lf 828750302298767380) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 8191327254005001420868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 126455380754476) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 81372115501076) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7969786155846221561878) (lf 958563) (lf 958563))) (node (node (lf 3288604689) (lf 125353654517812) (lf 3288604689) (lf 3288604689)) (node (lf 12953460911) (lf 1117019159478976564) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248486395928) (lf 1103492971191943216) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 17181868252) (lf 7969732118148251156512) (lf 17181868252) (lf 17181868252))) (node (node (lf 119307817394327) (lf 1116976278524985368) (lf 119307817394327) (lf 119307817394327)) (node (lf 2089135) (lf 8043699260418551283784) (lf 2089135) (lf 2089135)) (node (lf 53332690018337) (lf 7453223273088327909388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 8191246172719034187814) (lf 3162395) (lf 3162395))) (node (node (lf 15100813471) (lf 1116998268757737512) (lf 15100813471) (lf 15100813471)) (node (lf 13893181639) (lf 128658296356966) (lf 13893181639) (lf 13893181639)) (node (lf 9076870067985174806694) (lf 765693305882492948) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375437))) (node (node (node (lf 1155211) (lf 9060024331) (lf 1155211) (lf 1155211)) (node (lf 8633859947400709554314) (lf 9372062976718496792620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845519) (lf 1103472078994309146) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 999881586957221910) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8043699250522946633782) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 1103512763743715396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249067201) (lf 1071957877122252832) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579283) (lf 9150449835259330035736) (lf 10671579283) (lf 10671579283)) (node (lf 141300197695665) (lf 9150566955237920948296) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 101164465651724) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 7305793455477668479024) (lf 3309863) (lf 3309863))) (node (node (lf 11476967587) (lf 15704342568) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 9371999951612480929882) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133265261609002) (lf 8191246162823429537812) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3473755))))) (node (node (node (node (node (lf 548869) (lf 3277151) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 1117012562409111592) (lf 15235080355) (lf 15235080355)) (node (lf 118760746303684) (lf 9371972933313251541088) (lf 118760746303684) (lf 118760746303684)) (node (lf 131407411962027) (lf 972858889278717972) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9887652990688889487364) (lf 864774700399067160) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1116992771199516724) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 84670247731226) (lf 53331750395977) (lf 53331750395977)) (node (lf 1728691) (lf 8191075029336124031002) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1008916276754251848) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 119858981978166) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 134703731048522) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 8191246169420499304480) (lf 2105537) (lf 2105537))) (node (node (lf 1794203) (lf 8486403077401597247512) (lf 1794203) (lf 1794203)) (node (lf 4765294659) (lf 9371999941716876279880) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564909216) (lf 7969885229540465754124) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195179) (lf 972874282441506864) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1026915279751774252) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1103464381473275916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 7969714098252183502870) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385055) (lf 1105960) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 981896874993221684) (lf 3288719403) (lf 3288719403)) (node (lf 14967054547) (lf 1103489671851704356) (lf 14967054547) (lf 14967054547)) (node (lf 2040055) (lf 7969759136447480545306) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856673923090) (lf 15033171979) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16577388695) (lf 8634103147273783115830) (lf 16577388695) (lf 16577388695)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 999900283352629284) (lf 3211529) (lf 3211529))) (node (node (lf 120956615032972) (lf 900814488306286632) (lf 120956615032972) (lf 120956615032972)) (node (lf 42336097181763) (lf 9150593979034708475980) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162274341) (lf 8191029990041315360788) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522869) (lf 118759604551760) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794660253730) (lf 112161729380396) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 100344237589254090412032012) (lf 1103464382010146836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407411994831) (lf 8781397859094644441110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695903) (lf 11543085067) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 1117012562409111604) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 1103500667102363686) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 16711884985) (lf 8191264180520473935898) (lf 16711884985) (lf 16711884985))) (node (node (lf 2214797335) (lf 1053965467436007520) (lf 2214797335) (lf 2214797335)) (node (lf 11946770586) (lf 123158187999296) (lf 11946770586) (lf 11946770586)) (node (lf 14967070927) (lf 6272586616372495335436) (lf 14967070927) (lf 14967070927)) (node (lf 3326223) (lf 891813892429758502) (lf 3326223) (lf 3326223))) (node (node (lf 1302679) (lf 128649974415400) (lf 1302679) (lf 1302679)) (node (lf 1026930679425286276) (lf 136354072559706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13208400238163494748198) (lf 828752501322055700) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3162439) (lf 1071965570347958342) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899282969) (lf 3441021) (lf 4899282969) (lf 4899282969)) (node (lf 10994466657705893576714) (lf 8486484153190006341676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 1103473178237517846) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 101165136740374) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 12214255627) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 7527136373262611120182) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564270233) (lf 134703463465030) (lf 14564270233) (lf 14564270233)) (node (lf 1720444884832075870) (lf 7969741125347505913888) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 119309428072601) (lf 8412490000317058220056) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926222913568) (lf 9150503904843137646664) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600517712) (lf 747674509326467084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178785) (lf 909828291207708714) (lf 3178785) (lf 3178785))) (node (node (lf 15100813457) (lf 1144024264971190312) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 139654620758136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892553) (lf 8781442893991406600212) (lf 1892553) (lf 1892553)) (lf 3244369)))) (node (node (node (node (lf 286739) (lf 3408225) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 9371999954911015813216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 6051225692985136201750) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11611021453) (lf 1008889888475185176) (lf 11611021453) (lf 11611021453)) (node (lf 11068532857727317475340) (lf 981890277923356724) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396644407632502292496) (lf 1103475377931894816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958565) (lf 7969732114849716273178) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 1053952273028038728) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 128655075131446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 134705073340496) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 7231871364596804927524) (lf 3195139) (lf 3195139))) (node (node (lf 10805797005) (lf 112160387203096) (lf 10805797005) (lf 10805797005)) (node (lf 5570650179) (lf 125358016593996) (lf 5570650179) (lf 5570650179)) (node (lf 6778806339) (lf 5682272796012252938260) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 909834889216999492) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 125355399856260) (lf 7527091331768779194412) (lf 125355399856260) (lf 125355399856260)) (node (lf 8634058124478159274122) (lf 1103472078054785036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503584176538181550126) (lf 6493992586751244533782) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1187979) (lf 125353386082344) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1117004865827602484) (lf 7449468971) (lf 7449468971)) (node (lf 16577716441) (lf 1103500666968145956) (lf 16577716441) (lf 16577716441)) (node (lf 2023655) (lf 792718202181648410) (lf 2023655) (lf 2023655))) (node (node (lf 1252030385236402194) (lf 15436144742) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 136901614297241) (lf 9371999931821271629878) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451359) (lf 7969660049559096819724) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326217) (lf 891802891542118436) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 1008900880973791272) (lf 2214846487) (lf 2214846487)) (node (lf 55530236715013) (lf 9150611993433217990732) (lf 55530236715013) (lf 55530236715013)) (node (lf 107598678076771388835266596) (lf 6272586620770541846548) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473719) (lf 1071978769453793374) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 8486421102795223040044) (lf 100617059360931) (lf 100617059360931)) (node (lf 112713566560397) (lf 1103473178103300116) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 765694405394120726) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139277) (lf 1116987273641295883) (lf 139277) (lf 139277)) (node (lf 35737416605713) (lf 1053965465221333044) (lf 35737416605713) (lf 35737416605713)) (node (lf 1108007568620961942) (lf 1103489672254357546) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1007707) (lf 8191327230915257237530) (lf 1007707) (lf 1007707))) (node (node (lf 48930482233365) (lf 1117018059967332363) (lf 48930482233365) (lf 48930482233365)) (node (lf 2089153) (lf 136352327729216) (lf 2089153) (lf 2089153)) (node (lf 17114587343) (lf 693631313797922828) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 999900283486847014) (lf 3277077) (lf 3277077))) (node (node (lf 53330676293663) (lf 12214255656) (lf 53330676293663) (lf 53330676293663)) (node (lf 56629748359235) (lf 128657893703776) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577847527) (lf 6494001592850987663380) (lf 16577847527) (lf 16577847527)) (node (lf 3293511) (lf 1071975465952673872) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188989886728962052) (lf 3359103) (lf 1188989886728962052) (lf 1188989886728962052)) (node (lf 11745468587) (lf 8634085127377715462188) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 1103490770423824406) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 882787995705966614) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 900825487650652224) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 7527172402059630149686) (lf 3691405347) (lf 3691405347)) (node (lf 1117015867454455960) (lf 134705074077790) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 17114783983) (lf 792721500716531744) (lf 17114783983) (lf 17114783983))) (node (node (lf 972878684850667668) (lf 1026904284635496472) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926222913568) (lf 125357748158536) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944727638820388896) (lf 765688907835981836) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326241) (lf 891806190077001770) (lf 3326241) (lf 3326241))) (node (node (lf 8265006124671624741008) (lf 1053954470104891432) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4899528773) (lf 8486529214475047567450) (lf 4899528773) (lf 4899528773)) (node (lf 16711983305) (lf 972878684514615316) (lf 16711983305) (lf 16711983305)) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 1117021358502264872) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410416455883) (lf 9372063008604333998182) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742821) (lf 7453178242589612261398) (lf 7315742821) (lf 7315742821))) (node (node (lf 13758472325) (lf 1143997877296545816) (lf 13758472325) (lf 13758472325)) (node (lf 95119232770189) (lf 918844280247222324) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 134700912476192) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 7453232287984164061210) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086067363844) (lf 13690830859) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101717107957911) (lf 8412697182392592056374) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 5534689831825006821388) (lf 6241869901) (lf 6241869901)) (node (lf 3293443) (lf 828759099465662500) (lf 3293443) (lf 3293443))) (node (node (lf 14832328845) (lf 126454038577176) (lf 14832328845) (lf 14832328845)) (node (lf 15235326147) (lf 139651667968076) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 6272568606372032331796) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 1071964475802632260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 106501) (lf 3162479) (lf 106501) (lf 106501)) (node (lf 30239321546787) (lf 105564659515436) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336231399437) (lf 1103489670241091596) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 6272640665065582018582) (lf 16040943823) (lf 16040943823))) (node (node (lf 1695889) (lf 128652189450280) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 15301640244) (lf 1450159) (lf 1450159)) (node (lf 16577667223) (lf 1103478676869480486) (lf 16577667223) (lf 16577667223)) (node (lf 1693419988264583256) (lf 882806692369694746) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282175639) (lf 15704612970) (lf 12282175639) (lf 12282175639)) (node (lf 1116998273120780440) (lf 8265042170506912530496) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101321435) (lf 6124994649384040972300) (lf 15101321435) (lf 15101321435)) (node (lf 3260685) (lf 999889283538616356) (lf 3260685) (lf 3260685))) (node (node (lf 6375596055) (lf 1144008871808172072) (lf 6375596055) (lf 6375596055)) (node (lf 112713432342723) (lf 9371981929517390020684) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369543845) (lf 693635711844433940) (lf 15369543845) (lf 15369543845)) (node (lf 3408193) (lf 909834882237677636) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882795696851353733) (lf 3473785) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1035927981531652230) (lf 119858310889516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120960038027404) (lf 1103490770289606676) (lf 120960038027404) (lf 120960038027404)) (node (lf 17248936113) (lf 7305703369191469744150) (lf 17248936113) (lf 17248936113))) (node (node (lf 270353) (lf 425995) (lf 270353) (lf 270353)) (node (lf 11215908654132681310224) (lf 1053967664244621364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287234073) (lf 134702523875376) (lf 53332287234073) (lf 53332287234073)) (node (lf 2105589) (lf 828752502127362080) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462613) (lf 819738698689347608) (lf 101715094462613) (lf 101715094462613)) (node (lf 1499311) (lf 8634103152771341254720) (lf 1499311) (lf 1499311)) (node (lf 53332690051161) (lf 7453205258689818394636) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277079) (lf 7969876236634862157862) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919787536) (lf 1116992771199516712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1468229558850879559) (lf 128658162139236) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 16577781927) (lf 7969741118750436147220) (lf 16577781927) (lf 16577781927)) (lf 3244363))) (node (node (node (lf 221195) (lf 3473791) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 9371972904725949218860) (lf 11745452195) (lf 11745452195)) (node (lf 16040714443) (lf 1103503964563554326) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 909809593470238742) (lf 2007267) (lf 2007267))) (node (node (lf 5570224147) (lf 1008911878707740736) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 8633977046484216512566) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 134703328395332) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249067257) (lf 101165807829024) (lf 17249067257) (lf 17249067257))) (node (node (lf 1270031589404983306) (lf 8412535036313332006936) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12953460897) (lf 139651399532616) (lf 12953460897) (lf 12953460897)) (node (lf 123710025179297) (lf 882806691430170636) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 101166881570864) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 15033172008) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 8634112174264247173210) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 7453376399873705295892) (lf 61030211084363) (lf 61030211084363)) (lf 3359067)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 918828887084269612) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 666609718516678668) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315693613) (lf 6051252714582900473878) (lf 7315693613) (lf 7315693613))) (node (node (lf 139275) (lf 9328558120) (lf 139275) (lf 139275)) (node (lf 96768634470540) (lf 1053952271081603124) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728707) (lf 1103475378200330276) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 8781397861293667696666) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1144026463994478603) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810651) (lf 6124985642184786214924) (lf 1810651) (lf 1810651)) (node (lf 3449251) (lf 882806693040783396) (lf 3449251) (lf 3449251))) (node (node (lf 14832279693) (lf 9150593950447406153752) (lf 14832279693) (lf 14832279693)) (node (lf 14161633475) (lf 9150566957436944203852) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 999907981276201030) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 56628003266595) (lf 8043681230626878980140) (lf 56628003266595) (lf 56628003266595)) (node (lf 44535388872717) (lf 1103500665357533196) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 7453232285785140805654) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 94567060111404) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 17046683700) (lf 16040452267) (lf 16040452267)) (node (lf 16577716423) (lf 1103489671985922086) (lf 16577716423) (lf 16577716423)) (node (lf 16712130777) (lf 972878684917268506) (lf 16712130777) (lf 16712130777))) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 8412634137495366893632) (lf 1466539) (lf 1466539)) (node (lf 15101321423) (lf 7453160222693544607756) (lf 15101321423) (lf 15101321423)) (node (lf 3211535) (lf 7305703377987562766374) (lf 3211535) (lf 3211535))) (node (node (lf 14966595743) (lf 119852807651368) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311429) (lf 123159932829786) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 7305631310497920057364) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 909835981749305414) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2751602693) (lf 3219847) (lf 2751602693) (lf 2751602693)) (node (lf 3288670247) (lf 128654404042796) (lf 3288670247) (lf 3288670247)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547))) (node (node (lf 5436088337) (lf 128652189450292) (lf 5436088337) (lf 5436088337)) (node (lf 106114751766673) (lf 1144040757645852724) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 134701986218032) (lf 15101272265) (lf 15101272265)) (node (lf 2089087) (lf 6494001599448057430048) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007063) (lf 774702702281457688) (lf 119309428007063) (lf 119309428007063)) (node (lf 2089119) (lf 8265060189303468556360) (lf 2089119) (lf 2089119)) (node (lf 53332689952801) (lf 738667310071709708) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 972868784883367974) (lf 3195163) (lf 3195163))) (node (node (lf 10805780625) (lf 13422362664) (lf 10805780625) (lf 10805780625)) (node (lf 15503794375) (lf 136354877866086) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 8781415872393642328084) (lf 1892581) (lf 1892581)) (lf 3457357))) (node (node (node (lf 1269899) (lf 109960223064075) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 864791188308672564) (lf 1417261) (lf 1417261)) (node (lf 1071978770998051014) (lf 1103473178505953306) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023635) (lf 1071939182068891670) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703204) (lf 8412634131997808754742) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 1103492972668338246) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105593) (lf 7305793446681575456800) (lf 2105593) (lf 2105593))) (node (node (lf 1302683) (lf 7527172385566955733016) (lf 1302683) (lf 1302683)) (node (lf 141300197695649) (lf 8634085142770878251080) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564942040) (lf 972878683977744396) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 882802289357127728) (lf 3326247) (lf 3326247))) (node (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 9372063002007264231514) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 8781541973183208931348) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p37970 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20f44038530a2970afc32851498e8602b28a3c0ef02ed1dd63ba808a8e9f20f43a747cb87e612323a0c0ad0e8221343e59120a247424c392473d815a448c39e471d80f61c7489451458ebe1f22836c2ad20d9450e0a981d4a2831f243eac85f0fa944fe04082b3019510ae041842aa27b02b439e885d0e4a01b40028232a2270b8c06550898b82444a3a8d0890ea144ee056873d0e82217442687250f9644e60359137800e0f4a217c083085d1f1e3e3885d226b1f8c248513380b60ad4065513187f2122a88fd11f085d44be218848ca25b00dc045512ba1761e22894c45f071a449e1f983d4a24b023c151511ba23602b2891c85d0fc61232890c3f307ad447e01280caa23b0244065511b8e82446685d806ca1b300ec0fa90d904d91d1e3a380aca22f051c0944ff38abe3fca88ad0bb0fcd444e38e83d6a2231cf4056510f84fe0b4a119c233048d44363638336908f21944238672a217097401d8068a21342ec3cd50a9828e035c12f82a90eb141ee2af84908efb026c15047598eb220243be8245001e001483d47598e5a1d648545107828e04b2882c27f05cd422e00a80ad21161c3a3c5c8090f151f0e42687c2a20708ac117910183fa0a7a87fc0fd21811f463d987d08eeb1dd405650fd809a0a5c87dc1fd04511cfe39f80aca11b02b484681769fe702b42488ff30e7943e686e836ea1ef039417350f5a17a074a879c2e1053d42660fd9098a1d3051c87450f182c20cf2877c0cf010e01ac876d0bb0e69419602d906484cf01e413347818f02433634690cc8f031e0442b50eb859a0dba874c0d7035e074c09390e78eaa1daa872c6c70679438e3f687b30e751ce63c588090e714386072829905cd437e08781a2a1bb214c3dc47198e321fb286dc04d034d43663c5801510121c5a86bc2b504a1435635c90d38daa214443288628f03210c3c08262a1a31e94867c8430f0141a6056906900d5419615a9064a19b1a6435c50cb90e61fe643287f8a193149c265485390aa214a3a2c7450159431e3488141060143162c58fe490df21c443790508e971d2c42f8726a18711f42a950c180b2071c18d813c8f0b21743c250a78d1a1a7485350bf83ee17041264779909a1de285ec76b2177213439450b784be42da85cc691214f0bfc82786b88e67429c39947878f0e429e85382d2a16f00e4034506b90be1cca7f3d06b05a51c8e33986d51fce2112372c7230dc942d6346872320a142ce03c81f7215609a43bb90a390be1e1a3bac73d10ba1cc238ec7d10e3302b438e87468e1b1dd43be870d0e321c943e790a2a1631d0405650a3a14601b2857c84d0f9542b63be88090f9d42ae0fb8246a15301a40018126a14f217c3cc50a5a14a02b23aac84d0ea942963a18757024d1c4e05687410e261d5409742d5815a1d1416a879d8e321e72851c00707a9428642e8750a13f00ec06b8147213b01a484dc0ad20d341a439250998582016c18c82508ec720f43b15077a0ee1dd284bc1b3024d425642e87748ebf217c3af509390ba1f1a848c0ad0e82423e38987cb07a542363af908b90be1cfa844c70d210f1d9c0ea508581660b9a841c0f3210302b43a0907f8e261d54094507d81fa04f283dc12700d241e63a8907790ba1c9283ac76920e7217c3a550078106401a838c7190ef941be439883190ca20c2119c77d015a1c643a2422b84560074119506d83ee0912835c0ad0f2e41a642e873ca0cf016c160906583f60942831c05b058207ec129504b8d32412c3715061803e417e0188228a0bb1a7c82dc6e30e4721bc391886190c21b527edc3cd09991ec634c8fda8e431c843d85059840a081c34450298a4a40a2825c86f0e46412a82bc13706514156048845aa0a71a6c35b50518d3240f2827c8510f4321943d0471f90a61c7c826c7b906d1412e42786b6a0930b1c1b450478d521a4c381832d0d9141168048032a087013411650418d421b9281fc1d106d51ed63da87a990e21ea281ec6cb0dc91e8e3d1836b0e3e1ee281dc86f10e21e7a81cc30120171b5480587a2a06f0bac81ac23d0615212642486728fef21c43fb503381ce0b9a818c71f0f5a0c32817c8550f4540b617282dd0195168e016802f0b4540ae292809103ce0692814c1e501220692813c6771fd9409615d827ca0471a841855021803600bc1e1501f83fe07f41a3501d868e02040fe82bd04f9406e26084b902193fc61cc8ff0a033020c2398399085d405e003800308c20fc41e98129202b1f343abc83d0ead404e1f385cb0baa1a22808c0bd018600ca807c68f0b62403636a881d20172154433500983fe080434444c98d5e132402e847307cd401e23a842ea00b1b1c0b384eea00711f406550018a42115a7ffc67d0d06132a7fec6ad18213fee22f848e9ff3058c277480190ba20027fbc52108b53fd634986a50d913fce42e87e29fe3020c2398426899f133c33f84c89fdf1b541b4886310ca1eda35dc69d09b21aea0b6c4bb094e05b27f6c5250db93fae28b86cf081a18647f4c4f90daa1fdc7f3c87110c13f9634686b90b563f8e428881b90ca206a7f0c6cf0a2e188414686d50f26210c4344fdf8cf2148436e4fdd8d9e145c20684fe89f7145427d4fdb8d721b8c4278fd990e221ba7ebc68d0d3a1aea7eac68d0d76199c17f4fd384060aec12c4fd1847a098a35bc68d0d6d) (ReplayFast.packedGroup 6 0x20469168810a4a31274921c51f2485493e34c86b6a49b1c1c36e524b893a142a889c2db2225492633a86dca48f1a5436e52458cf21b72921c1870a15490632186412476161291fc643019548f686e836aa477079c0ee80caa47309d4307523782ca068a91ac1fd04f948ce03d8079245548c64298832a45f434c35b522d90a61ada915c58d0c0148a638486dca44f1f3c85790712162002c123522580fa038c06552238a3a143a910c42b085e0e4c7fb521f80a208ba90ec13f02ce01ac1fe8e18a43741ac3e4521987aa485e891806ca42b00fc06880872427217c908d0a10e61483e34a822ea41b1664306520b8a4606a2904c03d07de0f54903d12300d5044e0228112a40b151c2c3c49d0a1116062c386d90b01480e15681f7216e1c943c2826ca40316dc1e451ff893a146c29b8508a3fb04f42588172a3f70354021843f011547e60cd9192a2d306ec1bb81ee9f9700dc0444fc18b4245a27dfcfc108c611b47df4fc19f9611847e051f7833a464a8fac5410afd0e6e1ce839b0d1147ce3e883d2a3e31484229438187021b728f7c3df132d47b632086f4a3d70adc073837705cd47a680f822ea3cf07cc88590770489044e10a8112a3cb10041f351e388c620528f0c059038e032a8efc03707f210fc8eec06b23b743b404451d987fa01ac8ebc72f0fda12428eac1c90279474e32c86dca3a3195c36e51cf82d613a419a51cd8c961bd28e5c6350c2147268e18362a38f14543f8515180b245428e2c2af2161470e1798346a3830d3406550038396400a8dfc565091546f61c383d2a37718dc06551b9864e0c843445003858a400a8dbc5930c2546d68398114a2bb00dc067915ca36710fc04451b1a142461a8d7c031045d46b617f87a10f6e0da28d5c56503a946a62f5822aa2ef45dc39251a780620f128d0c8150e8e1c943e891a0a34b1cac3b681d4a3470ff403851a1a26e01b28cfc55d03aa439e8738128a33b407c1145087902a421a8cdc8090c591d3e3a78714a333008c1145197833a1b728cac19d06f21b728c9c57d0db946461c883e6a31f03641fe90eea2e70364153828122e546361b98332a3171ab437a518981fa04f28c3c1b301e604a28c2c39108020f1a8c1c7e30915460637982c506c51e1e1538786a2ff06cc094517d86ea44428bdc5b7078d45e61b28334a2ef428442e517587220f1a8b9c1f5007609a48958068a2bb021c39c8268a2631e5c16947878f0e09a2896c6d5224f1eec1b54397872e0e543445117836a205284bc06920f2425a888c6c5066943be232848c8dd70b1437583629feb1bdc7fa50d98df61ab42a086f4a16b145c41a50b3888a1f8443150ad8eee42a68358086a13f1dec3ab812ea0f7051c84b504ba15a0f52820c037010d1dd603a87748dcb1b2c372501380ba404a3e5c0e10f9521c603c90d88e3b119c38e486d835e427a264c4c9099521ae06d913090d3118c83d48678d9642d2432c07521dd1ec636587b090bf06bc8ae485d835e445a42ac1af215121362309126909701d48964849855a42ca421c05104512106365904a907f1b2c82046038d9a180a2ffc6cd0bfd180636686008bfb1b342fe45fb8d9a17ea27ec6cf09f913e636784f88b5b1a3c2d645af8d1e16ba0bbc07702ed022e03a808a84d301e4134417b80ee05ea043c075010d104603d8410881f01ec207408980ea0222181c69106050c063488300860b1a4418242ff8d220bfa136c07904d9104e03d84128d731a3435c46e18d961b8227fc6cf09fd13ee36784fa8d7b1a3435e46e38d961b8a373c6cb0dcd09ae03c826a82f301dc0bc45b18d1e16c22d4c68f0b5116ae34785aa906f2154424482990aa20a23d6c8550f59207642a881c906b2194425478f90ca1e3a388c84d0e211d36426874c902b2174888470b90ba1c2a3e9c85d106d1ef642e87d28f771ef43dd47a78f7a1e9a3cac7bd0f291e0e3de87829027205440947ff902a1ffa3f0c8150fc120be42188349057210c41547df90861f7a40fc843103d1fbe43887ee904b21c441747b390e2209224dc7b3093520f63d9884090171ecc40547ed8f661fb23e2c7b30f892026404883e8e3720f438d4807907a201a3fac83d0fe91db641e876c8e1f217c38747c190be1f023b9c85f0ee51b5643686d490c721ac36a484b90c61b52422c8690da91fc643386d48ce7212c33947ef908a19ca24dc7f109351c6e3f7849a802b1c6c00a47178e2e005238ac71500291c4638880148e1f1c3c00a470b8e16005287ac0d721e945c60d680d9029a097c01c90f4a12f03cc84b516f835a451a86bc05b21ad40960409024884f020c213409d80fa0272128c05b04a110a60418428885b020c216425980b6096212ac05b04a9094e02d825284af016c12b427d810209f21f3c05d07cd04f602c813c8b731a542dc46c98d261b2287fc15721fd3f4e02d8fd2a2db1bec36e516b80b206ec0ad813ca1eb43d4034507d837601640aa907ca28f01dc8a351698b3e00ca394c729109a1e6c16b479390861e4a85bc0d9216d459e32986dca2cb096c16951638aa6458624e850e8fb71ecc3ed475d90ba1d728afc07501a60a1c0208086a2bb03b40a08126a2b708647f251598be20cd28abc1fb22ab0b0c8a9c05b0ba6094a8a8c1bb0195453e01883c8a29b04c4086474387be1332056c0ad0e86)) (q (ReplayFast.packedGroup 6 0x353c266816105f201bc160825080df0cfc18381bd0682460402e8479027e01bc47d88df058e0adc20548fb8a3e069a037c2f905f60cfc0de834100ba11e409f807d244a0adc1ae8c791c5a00d402788fb00dd25163a6811491f711e409f8d3701b201f461485f5128a36b407688fa928b097c4a28daf22e636aa4a2c0d904be01a4393907301da0452037c05d08f24894152807d1d423a446d88eb11d563a2403c81f701da0fec12e806f0e4a1e14385826d071217d46148eac91f700e474d8e950e970fec3a5806a91bf351c6a48d191aa23514753920288170c1c0de91810d0a0ba41b180cb0a920cfc1a080830c2a069c292840b119b03b40798d188817020c7308d471aa2353415785f9081521c618381bd06e61a1c0b3868102b6132c8c08d4f099a017423c81610d0a0ba44668c251892350c69d82b706c6032c2a4833f0682020c69c8d350c2a34fc0d382af01de17e4292840b928a23ec46f891b081621c48d6474b8e96045263cc04d0cf61a1c340900900fa06f417d8e2c98930c1c0ce867b22fa1b72612c1bd1b32345c15b9224919b0c1c34381670d02056c2658d4f099a017423c8161027e0b1c46680bb054a0b0415e8c251b2a345c6cb825f01b20c1c0de8373230236a402e84790d0219ec1748687031e363c07d8035007600f46c98d9d20120e44622c2fb006503ee034872700f207dc6228c4900d21c9484a90ab0b761a8c2de830d0f56211c07d870f070a0e2c1f384011b3930961838d4f18490e3e01c825f216e07dc39287270f0a425483990ab0d460c34390826d00f217d436685912032377c2fc8c791c3a19cc077838f0e15377e70b80ef022930960ad868702ce1a0426581bd06e6460406c8c24919b06f41b991810d0a0cfc1a088cc984b0be417d8341067e0b1c340868702ce056c266805d099611e40b0813f0d0a06f446680bb054a0b041ae8c251c5a00d46ef8e531c2238dc0778de7216e154c39284f10eba05e26f3ce510aaa393c1fe846523ae38126efc6870d02132c2668e2d027e377c6f34e2d80ba11e401983991a6d379e01a804d1bce1e2485d8e05a16e01ac72083fd1c85379e136929303ee38aa6efc6810d0e133426584790bea30a469bc1e31a6d376638787269a6f06748b14c2980ba11e41cc8429012e00ca612cd431a7234dc85b81f70e4a1e1413685f50bf234fc80c8501034d23361b981bd039a48940658d431852309469c80830c2a34fc0d385f90a26149447d829f12362334310912c9a9f1a1c0b3868102b6132c29384cd02c204fc1b981bd060e02bc05a80cd01c6039c1b186df0a921bcc19f834105f60be46ec8d4f1bbe345c69c8d411a860a9c7b284650e4a1f4c31685f50bf2406469f4ddf879a01746ba803f1bbe393c73d82a70506219404383fb0e6239bc3c283911bce00cc02a8e329bbf00fc02e8ddd1ca20ff48ef88651c960a1c1c890691c593776141803f1caa36e685487269aeb369c6cb8da307fa0a9c141803700d61c943c2826703ee09446ca4d4f860e353c74c80751aea37746db8e0b054e0a0c0d980f3025242043a9846b214644ac7004d7580ea36e46d78ddf036603cc1558d749b7301d415382831c0a36e41fe803700d61c94396872f0f0a1e743f68ea904a236b2702c1b301e604a4840875308ca117c8518e05225709ac2fa90189d3334846998d191a5a01e415381b301e635d623290809a9f0c1c0768e991a9e35d46b78d470556119403b81b32101353e0768d4f036604a43ab872b1ecb00e485b8e5504a2359a6a7c2a71a9e354401c8e5508ca1c943e9862d1d4f17d42fc90191a993a661838e9f253a3b347528e9905560a0c0fb90b72256099a74cc2511d313a7e01f80ed1caa1c94396872f0f0a42843ce87ed0252029c0d98ea71d52094474f4ea984be3abc754828303ee099a757d18f05a610c421a82831fe23a8a74fce9f231e10c421a8ff11d2d3a9e75382831bce0b4c747825f21323a6a72ad0b700d601a41fe83f904c2094478a8f571c9301542db822e9bb337647248f8b1cba3d947c38eb108ca0abc076807903664232724c0391d5e0ff403587250eba39547508e4901de06cc0bb4eaf9cb63abc94ec0ed1cc306cc83f876102ed395602e87851d6a39841578d3b1bce396c72a8e2f072241a602a80329d6b1f4c850878501da04a405380a903663ad4834826d0c6207dc2dd82591d2141a62fa85f920323ab26f3c1f5050a099a6eccde51b32378c6918de71bb236c41fe8075006e119415781b320d14a6e37d86f4a533166c35886889cab34ec8ef8e54a52f0b7c94ac093053d4a4e15381f5050209a2399c435050e1ccc045527d88e649f26d3cda51b4e12b46cf529186824722947c0e501394a3681787b8a517149404d81a8a5133f6437052878b1616aa942c7b310314a0e27685230b054a0638186dca4ff0af41b1527d87320f9a93dc81d10651f7604d82a287971f7422543c18782007c1e552798d261bfc36e5277809e113c1c983c2a4eb0bac3d382fea4e714ac28a8568a467185c91952718a3a026c937c187034d49b609b926b8d661342934c7050b11499e175830ca4cb21144178600a4c7149c8285261883e47fa92fc7fb24bb214c35c525b84ea0d1a92cc7050db9495e2c9860ca4ab149c92152538a3a107c28447dd904a1f72916c52b09f9) (q (ReplayFast.packedGroup 6 0xaa4119470d8e1a091a986c6830d0e0832985c38707da0f4a984c1f3260f0ac412353058916446688c87e6a60740441f3530188f60f9a97fc5d91c8d47b637c91eca5fb031c05b815d03dd4bee22792f98726109a97bc2ab01a642c297ad05904a11f66208862b10121f62979cfed01394bc627b817aa5df06dc3a252ed893e0e8434452eb8a0e3fc2974c2ad04994b9e28e841724091e36134878d107a18aa8bed17d0c554b969708688a5c7137c2bf52e188ee18141d08428a5bf48ec96752dd908a20bc2fd48db905e1ff2457d2212001226e44d88af042a236a44dc21f042e226a96dc05b04a600a406552d990a2206c2d452d78c761aac37a52d58c421112969c6b30d114b3630e92cca5a316342d452cf8a461612966c3ab0b514b2e0de8c28a593107c22c48218b1618742d484450fc22082963c6b3098d4b1636c841908ad4b0e28a852b09f14b0604d829ea57f187c10b82cd05213e867cb83ef1f414af67a283ef1e8d4aee411878304c54ae679d8f490bf23d4295bc7f1256b40bc17f52b3842e16c2958c4e50d914abe041807f255b147c28652ab984a15a2954c4e10d9145ce2909172a54f07b41c152a58a4a115a951c6230dc54a8618087a710b61ada94fc07d00320204014822f05414a7603e8081053d48762d59217903e1e92901c2eb060143ce03e807f21e5479608781a6a3bb1a7435c517d90121d128b9c08300fa115a895c58d0b5543ce29181e9034942a62068600a0bb01f4013801900fe04740d0503180fa02041504f65806e01a22e4c5c90d113b362748ec98dfe1b22762d20f05413b0e422881f0b513ad641785fc9d630a84757c019005208ba74cce990d713aae03e808121e53aa6041807f0a2312742a485109d4f020c04091ca9d371a7474d4ea5a06221d2750ce99061939863d38e609d3f0e346ec4e9b861a1adc74cc72110b53a56041807f22c13a4601b806b21da212a364c6a70d913a2617083829cff18d432d4e798d4e13a438186c89cc3216c35c4e5d8576080c1294e59856a391a72ac04f0139394e4fc89e90756277a728c6cb0c36189482e42098412082c3444e4d8d12082c1a34e4b80f20a9c3a24e4783f6094a385c1f30e1538fe1c891e49c6f17041eb4e2d885210bc28e924a9c3b01ec23488149c33156c2994e1381ca0a5404e4e118bea09f2702c69f0dc5379e0738ddf837a032a6eec0e71b5f06fc0654dab9f260fe47d34da98566183413e4d9d86d61edc3dc87a110a63f52437c86f109d365e7f186b8991301646444d758b1a16ba6a8cc29019601fc1a34d4f886a10cc6934d3b9a760cea6a4c3ab081a3eda6a2d0d31fad34ee35381bd1a75350e90383d29a7f34bc0a58d169a7707bc27087011a6b0ccc3644c8980ba133a643c47b0de931260718d2c862311841f9921707ad0c261848667062101be1b9830700de0cca48dc037086a022247dc4f7081d1ce6028811c8ad707dc043873904cd10e605a81ee871f0adc17340fb928a1cd2037c6850d021a1c0b3815b099a0c1c0de83730996460423c805d1a9e30a40b0834100de021447d840b027e00dc067856b08720e3c07d891b190e10d422f8c4900d60ff47408e5d055e17e415b808906c61cc436f87d30c59321e01b8e591cf20adc1fe8c8698931c9c83580cf1f95246e06780371ca239341fe843523b903ee06780370d0a1a0434384cd060e132c8c0840b01f639447298e4d07fa119421a806b222a123207dc0cf060e1a1c34084cb2302133423c82e901f60b04102891a81f70a0c15380cf006e31246d48d9504be03ea624c0cf006e36e4702491b8d0e1a0426584cd079a149c6ee8d74871f06f46a7868702ce1a040ad84cb099a15ac02e84791852393c0de8d4f06e61a1c0b3868102b6132c18384cd068201bc0b0808511f615ac1c7805d08f2032c8c08c290d0a102c30a89371cee17e473f438f8d0a0c1c0de8373230211e402e8c290816056c0b082e9054a0b0415b8e5b027e312448d8da11c9a0e3c71f4c499ca636a41c78e46923711ac067803708f204fc0f185530dbe246c39a873121761f4c034825f189238da48dc0cf006e021c1418e4e88731a04343816702b6133426581610682021447d843902b606f41b9868702ce1a0426583411c32460470e8685099a11e402e8c2902c2021447d840b1c2e033c01b921d086a1cbc64487ed056e463c709456b80de033c01b80850d021a1c0b3815b099a132c6a783070682058409f88df0ad6246c21a8c8905820adc8ed8d349a6f41ac0444d3580d201ac1fe8eb104be3a6a644c1610d0e059c340815b099606f41a084cd00ba11e406581a70a4a246248dc8df019e00dc34281bd06e6460423c805d18520d0404288fb081636d47518ec91d8a0ff403587250e5a1cbc3ce87ed12360d8c36f82f91d3e3ad4643c2e704fe219248dcea3055e033c16082b71d2e3ab412f8eae8ad70c1c09f816702c21a1c340815b099613346a7806f11be0d0404288fb087306f41b9918108f20174614868508161854042852702c207340f181a70aa6144c292835d01963b0c7528ecd1912321c2fc8947123615ac21c8c259026218a438c0db08be4202037c06f184a21c263cc047022931262fc862c9853020415e80ca984b04fc46fc0f31cc1102e307901880df21c418383730d0e059c340815b0996) (ReplayFast.packedGroup 6 0x17402c8e23028636fa6b2c05d004a005c27783c71f6512161fc83fd07e61214243848907d2017402d8059004a005c0118f05111635941e38fb3243639b47a9816701da3bfc42e87530eae41ac395910b216e3ca47be8d81045935966d383e9004a005c6b283c29b4f0fe41fe805d00b6016400b80231f66486c7368f5302ce03b477f885d0ea61d5c835872b221642dc7948f7d0452360613f8299109636026b2c3fd0d2a0cb406080b100ba016c02c85b71d82059c6d38e3d1dc6374c01c80ed10ba1d4c3ab906b0e5601a44978ddb06560b9c13f86591096359422886dc9bb70cd41be8fec9b4f059c2db85b30d2a017402c8ddb1b4e388c73a8e31095e129c88586890e4a1d741a0916f1c29376e34a85a500ba3a146ed827f1e0e442c7998dc9095e129c85b86891e320c4c1b883349e0f0174392872721421dcc094812d0012000c00780ed102a372411c82229bb70304058805d1bb61c948858dc9216e3c641b882e69bb701748508129001203b407988151b660ab41a18dda9d0b059c02e81b3035e3a1478384af094e0d043444ec180ba016c02c8e731eb637ec0b58f31007203b488587250e4e4284835812903663b040c780891b0d4d6e34c86e0910309744405355883e1832782c3f907fa0fcc242848907d23c144454f718df21b72782c05d004a005c0b281611f663c141e3805900ba39cc02d8f5b0b6e3cc412e910b0e4a428442e800901e621b476082ad06863dc29a9c4d512714d3e37c8feca697026c22d534982ca13ba9a2c16703dd4a261c6840ea10706cc841508990a23bf63d082fe90ff087c30f85b08bd302fc058813f03de3f2207dc0fb01110cb619685e90d8e21fc1f4805d004a005c94448a18d8e02fc0588021002e13a40f7888f023a3f2243fc5e9268a17a435f86c700b6016443f82f3065121fe2f484e5017e2284058813f03de17a4363832d00ba016c02c887f120e238c7798ee11c423bec23080db0246460477e82b121114866009800524314d1627485e909ca2222993c43107914ace30f92b2a5130fcc1fc85eb078e3e32450c8a1111613a42f448a18e0617a434980c3017e017402d80590d8e1afc450835106521a1c268932f0aa5486e02e91ad87e60fe46f94fc980b24d0271ac5150dc9228645085e526a904860918121211522ce1f983f91f1922862f486c700b604fc02c8021002e38ec0a1811d1ba12216392909307a5220e90d80888bd33f2445985e9111217ac71a45e9a35a411c45988a10bde17a471a8885110538d694491ad1142016c00b8023268a08bc71a88911e2a0dec98cc2611e8538d612e825f1c6a0dec78e52899f924c9a8d6c8b31f9222848d6935b017e02c40f780170046224412e93191c6946b605f80b103de0164010801711024a24713814326953f2645988a1065a3f249a491ad208e0dcc9a751ad817e02c402e805b002e008c0f783f3269a3d6c8d68880a69f017402d83f3269a4d3c7ad4fc980ba0fcc7e4534d80ba01641f98e73028e3c129a5c11d1b8122ce450832d19124d2419788b3114d4826885872504862052459c05d00b6005c01188b307e63d6c8d6c5eb04ba08bc79848b38bd6016c00b8023045e22cc78a85f111a608644854f3f85d646b2788c387241122862f888a0925f017402d8f1104c23cfa450c32d07fa23fa196c05d00b64d2c450832f065a229c4978f5907ea17c447f532b80ba01642664f4180b63c4c1308f40a64f17c4451492fa6a6179449748b38bca17c4993432da6962284197934d26560cb44595357a42e0bfa459c05b1ebe005c01185eb045e1794459825d1e6922ce7e788b2a68f44241694fcf817e01747e185c123023f3a450c8a111153b9e06180bf00ba01649a38552914317ac19680bf016207bc9958017004608bc77393571c6a097445688a1251215b489388169c6b016471a81471db94d5e2f893569dcf005c0108891023a4d42448c05b00b2390c0a38ee6865b4d2c995805b00b2008400b8331065a4d7472185eb1106050c08e8dd69107220c440805b002e008c117889104323c529aec021002e04749a8888aa6b717c4444535180b601640a581511b290cb69a5832d06624d449aa85e926b3222c9abc92509ae23fa9aac8a7125e4d4e11e88e4a6a34d2c19683312656016401080171cf604747038143269f1794442534da6563222449c7c107612216440889311094d2e9958c892693030c05f805d00b21b2437b85530d4e4d1e24e84cca68b02fc0588059027e4d1c0a58153268a38829a3c13f017e02c402c8e69028e3be49a2c1ef26871c0c3645341a682051c0a68d9aa68336f40a18e20a13f427c126533f8042005c08e533d8286399a944c8ad03a22282406d28910194cee28986dca67320fc99bc369266b1eec43d53338a3e061c0d14907920e22240e888eea663051c0a68da2a6571b1c9954893847a224a465c525078522fe14982e69137226c45f82150432232a997c51f0db94cae272932aa65b017402c8e65028e3bca995c05d00b6009400b80230bd60f1c1178f9b1e963e4479183ef04ba228a994c25f04ba3c5a993c8e3047a2432992c2332647004c1ec532184be220298fc0591cce051c77b531d80ba0974790531b802e008c11753198bd608ba98bc503084d4c562fc826ca6271cac3e683f322714c46003806aa61f)))) (q (q (ReplayFast.packedGroup 6 0x37cc67983d10e2647e477f471380ba3e346f9816500b239b40a3888a87a301747d8816500b239b41e88f010abe051c44743d1817e02c41b981ee86fb215c35e40f587e60fbc030937b00ba3d846fa406187d2009400b83c31bd64dec0108017269a36cc2448d9f08da37ac1f4935326f6134c02d80590d8e368c6ea8c5d18b206dc1be8d2d08a2113c700838d23a6378c03d82a904be03649ba90b1027e018485780f507b2003c120871286fb0fa49a98431006e033c1e88de30a4a36fc1be86dc9b7f016c6ea80c101620b9c32a827f1c160ac43ba43d1819e00dc02d8dd5002e008c12f82a907a21dd46e5827f0b6e08b26d9c3f31b3f37ac1f4937b091201748bf8df91b3e15542af90051b7d367e02e8de10d8e01646cf81b708c6036c02d8dd307d2009400b8db3263e42c43a390bb0ef21fb47b983c526ff10c42474f738b6e372412e81f3221621b4122813f1b7e0c1c6fbc373066d36ce02e83e91b6636fc7b9805d00b2367c0a38de1036e036c02d8dd308624dfc694844f1bee38743928d79221637229bfc05d00b2367c6f081b708c6036c03a87470fda123a6d9c4f100ba378402c8d9f036e118c06d8db301594cb640585309bff07cc1224db380ba01d403b8d29031e36ca6f0c05b00ba374c15482b11bc219546ff531f8186017403a807b1a524bec6fb517f9bd64d7c9bd4ef380ba0164341867d09a137ae9bd848907d2016c02c8deb08da3bcc6f68e671e9606dc6bc932d1e464c7c77b803b04ba035c034872521264284096885d0012004490483d89de70fcc6f5d37b091201746f58f9b265a3bcc2af917ea65b058c99f517f80ba4cb48bf8ef2a6fb1a04268537b89124de62938c88a6ef1ae48278300a6eb036412f82a926e720548408725000601a29a2d34507ea0fcc7d353459f3a0ff47cd531b9a0222061fc8cf289130fa49a2848911020fcc1f783f526364d9c7dc531b91024d14244931aa6e307dc119536fa34a01a298dc3e907de0fd492c8dfba6a633e2440cdfb268a122438283e900ba01640118e0726de0fec1fe8fb11f3639c49b3931b02961624797816111014dbe02e83e91f86340c1fc8fb326ce1b72855c2ad21554db612e91e6a6d70b1c12f892ea6d321bc8665367804a005c29083c287a30aa40f982870eea022c1e887350ef2091a9b2c25b261d4d8e0a481af03ad4d867309202a6a7009400b8695078d12266fd848907f20e9402e8f618042005c9a68e1489134d146fd848907d2017401280171ec215c42ba936102ca4d4c9b1517f87d2035c02e805b00b20fcc7328f47035e35e48bf8f20a6c722cc7c85361a67e37ea780ceff07e63c027b0cf61267e05940b18efa9ec3017401080171ec23e7c9a6c16502393d869a683e907e63d829afc165267d4d76012801726a7491c1e34f6181ae016c02c8fbb1cfa3d840d78d7922fe3cda9a6c021002e04fc08e534984ba3c8a704ce091e694d162448924a43721443d092029c0f017402d8f5b07fa3d626fecf3107fa3cba6fdc4891c0e01746fc8dfb00ba486c02d8dd307d235e47048dc89bf7381c02e8df907fa37ec06d921b1bfa01646cf805b1ba612241f485771b7e06bc0a38d791b9245fe8d2910a9ee7486c1f48e75804a005c1e14e078912381c73a4ec184be22b273ac3ef07e637d473a8d651b9539d602d8dd51c1309744564e0787d20fbc1fa83f31c1239d401280171bea381c1e185751fd9170e35b87ef109d12262aa84888b7f163430b85aa82431a0c33e84cc81eb0aa439f8745261e1c3c83885c30b7e03d407b82450fde048442786b7112912267608f7307d20cb49a484889ee712147b983f522fe1af4428885910b61e8440987bb0ada4d14107830511a94d1602d917b1f9f035c02d80591cf63d7c7e68f35028e06bc01d81f300d243d43928365212a0da402d8f5f00b239ec1548855048e0c1c7e7517f9ee60fd41f78ec1090a0cb402d80231f7245fc98dc5b7243d45fe45c917b9e6a09747af4f73865a4d4c242805d1f853cce9268f049e0f1e841824ec1890a3b0402e8df89d8312147604f05817e02c49a24ec187d20fbc6fa805b1baa35e46e5825d114d39d601280170d2a0f1c62a4489890a37b42448ec102c639d2760c4851f4e0cb49a94e7587d20cb4277448987d20cb402c8489027e135c2778e749d0b398c0a38ef09ceb39a40a38ef8891312141968059091205c444a84d51f4d38567cd8ddb87de3e42244c48507d2016c02c8025002e12241f78ceb1f523d2c7338ef71f2212bc25380d7078e35e42d98f230d12442c39290a110ba03cc1a08ebc9b4f3d1412f8f729af3009400b917a891301747cd448587d20cb402e805b00b2009400b848907e612146738f471cca3e7c1fe88b31f3a35e46f584ef1ff20f1c09f84af094e3bcc2d985b70d123c8488587252142217407983411d7135e6242805d07e622cc02c8e65090e1224087814301da369c3928727214241ac6ed8d791c2a05a40c7917f1d7138561f9805d090a016473281431115376e01c80889b4f017402c8e650286016c7a3910b1e4235962db931a890b0fe41fe83f307d20cb4242813f1b4e35949a4934c9acb0cb405f80b103de066c1bf92471ac9369e242813f07fa0fcc1f4832d00ba01646d3814309de39ca6d3c3f3090a0ff409f83e9065a01742778dfa9b03) (ReplayFast.packedGroup 6 0x1be437a4817835e03b4389d1b50ea604a22b6c1d5035e03b4873423f81ea0fcc1f78061007215b41bf8167027e0fa402d8817047e23dc06b87131eaa37cc03491d31aca3d02389c0d707d20fbc1f988170e2624bc6f9910b11f924be1f483ef07e6205c0768d6523a637ac7bf48fda3a63c6a47bc3e907de0fcc40b803901da017402d8f011dca23f46ac8d6511ee3b6a47ec8fd1aca3b6a47ec05b1dca00e40f98e75089e474c7848eef00f60e346ec90b691ef07cc12e8075019e442c39290a1212a1c2c09483cf014e091a11fc06101ea0dfc2b683f307de00e40b3813f01da0fa402e805b004a005c11f8f011dca11446bc83c31ab23b6c2268075019e442c0f98e9f1e1108fe07a83f300c203b41f4823f08a221740128017078610c406b803900b61d4c3ab906b0e5631740348d6704ba35e46af423f8a4a03d41f783f300b63d540d780d700c200e407680c3004a147c2138fb700f6119c1c6885d21021d4c3ad870f0fa208fc1ec4817a6a633da2b6c061021e01642b688f707d215b407a83f307ea0fbc7dc93671bf6018440b91d31f0d205e02d8f5f02864c822b6d37901ea24bc4a483f500c2050c1f9837f021e0164196889502d607342b688170f7634f41b588fc9a7b016c7af837b1f0e097c45c494992924de4196492f81ea0fcc1f783f507d2017402c8fb9099e149c6bc8d3d0d7a216442d88130f7624ba69ec05b1ebe35e4704492f80b63d7c79a825d1f9e15b247bc1e302d5232e06e9080915b064436e437f80c20dfc07a805907e64cf2452c04502290dfe1bf80d901ea0fcc7bb837f019e03d41f983e900ba38546758d7d23a61146012801708a20f0a1bfc0f507e6017402d837f1c2a3d2c8858d651e450dfe393837f114a018407a83f307d241ac01c8025002e0f0c218844f011235f2452c06101ea0fcc02c8e6701da016c7a5872500720fa47d1807b071a1c2c6bc8f22914303b4094456b83620752276c1b702510dfe07a83ef07e63e4207ac05d06fe03d4242c8b31f3503d61bf805d09da15ac242857d0af603d2242c37f00c2016402e8e65028603b42428f9f036e04a41bf805d07d2018402c8e6502863e6c06d805b1e8e1d5c395910b1af23c82242c37f00ba13b42b58f9b09a6149c19684851292228402e8f75039a0ddc47b836d86da437435e48a180ba0dfc7cd8527090a016c7608f468ad701749a2837f89da0174450856b06fe3e0c1fe8f8086ff15ac1f488a526a613b4030805d01b222b40a188cb1c0e097c1548d651bfa479c1838e7508a21b741bf9110919722b40a180d900720fa402e8e0704be42dc393906b0ee635946fe88cb1b0a0ff46c348cb83e6009400b8089050e10c411185a5078922b602e80591ce60ff4738456b87d2229403084ed114200e402e80591aca24bc456814300c6395c02c805d00b638f46b28e3103e60aa4363816726a60dcc6fb8307048a1ddc83588cb0ad634f2465c287010d22b603084ed114201744528d65125e1b1c0b3803900b222b406d80690e4a428446593211cae03b41b98f051bee15dc1838f85036e049a465c05d1aca1b1c450803900b6016471e80ed01b624bc03487252142016402e805b1c7a059c1b98df71e0a0c1c2bb8127036e3d72456c4ed00ba059c450805b1eb24c847c048a589da0fa402e888f200a0174276888f263615ec8c948a187d20174450935326352286450837b114a1b1c0b3833c914b0fa402e8025002e0f0c447c88f07fa0fec7d8488f9f660fe47e1456ba3ee3c12276c06100ba016c2768ee30ad63bb444788cb1aaa0a6476c825d00ba32548e988a50a4622b42438f029aab017464a88a09197017464a80b1002e0274450c52523a5223e02e80591c4603b402d8ee3021e360401c83e9004a005c6aa8075019e223c39a8087011209fc2188dbf1db2442c0f987270e1e0e9c1e18efe911f01746aa80cf00b63b8c0878d8107d242ec8858ed91af23bfc1fc8f028ad70184276805d00b2388c076810f1b02016c77190b70e4e41cc01c811489db01841f4805d00b6016406b814d09da15ac05481af1c7a39c472b83f91b6642dc736872f0fda009400b937f078515ae030814d00ba016c02c856b1eb239c47c0871381da37aa2b5c061029a035c01c83e900ba016c1fc8db303aa1dac85d8069125e15ac85b8d791ea515ae02e8d791ef913b606b80610072017408780c100b601642b58db309da339c7a38e65111e06bc389852324164c7491490e089db15ac6d983fd07f201840a680d7021e0fa406080b100ba009400b88cb035e0dc40ea876b05ce1d54945885f060e0f0c19983351f6613b44504db38aaa36ca465c05d00b2009400b8c6f1cda232c8e9456b80c2016c02e8f590caa3f1c158805900ba39c402d8f59029a035c01c8017004637cc8858f2f045209fc14c82931b0a15ac7b74df381da45da6f5d177216d378e28e8456911f01840a6810f00ba01647cd81691b66223a6f0c0ed10b924be9b5805d125e097478c4dd581da41fa6e9c52324b1372e02e80170046483c6544dbf802e46626d9c55f0909368e03c81f70e1d367e01f8c5d81a2022262cc03f02291d3608a874d0ec103ee01f80d101f503d667386dc80c301841fc80f526f601747cd935f1bf11c4e0a3936e89131ab444b43d1850e022a030c0f500c24dec244805d1f1a)) (q (ReplayFast.packedGroup 6 0x23be03088eea6ff0184487537b84de41fc8f6842f067e0d7c1cf83a107261a246a886db0126116a6b2c02f1ac94de634a809b0a4a42de78186dd0cb242da9b5c2eb06054d9e04d8525251606940878175060219c427f520b87763c0a83fc02520fd3e860e6836a9ddb0b1c1b7492ba4a23bb4138809b0a4a40641328409209e3e849a2920b24be4dac9bc937b0d324dfc5a483bd26ce2f2a1dec69901361494204852b077a1adc42888590ff2204c78c856902ea07340d243bd9256020c26a84d916de265473a83bd1e054dfe34882651f9d4dee34884091f9e2f6a9bcc52524f21a442048fcf17b148ae30b922aa6df04dc73a536b84e2413c348826508123f3c5e0525fa68a45a2905d251268a149404d8fa104e2413c93c8eed04ca10245e28be517c645a434c86910a4a482c92f8bcf26cf47f438281cd0afe196c2699365858e43e435b525f8d3214ac92f8f19258605d433881a7021e0c043cf8fd920790ef61c983bd26414d7e19e8ca2a6bb19c417f53538d421b8a9a6c1d901954d2e1d292d0a68b11dc21783931e053e86924835f068610bc7d081a7034a00bc00f933d83be0472776c2711dda413e29286950dba026c92687051e060ee4827907f818610ba827c52501060ee41df842f006602dc0638183034e069408c81ee9ddb0994204907e91b7444c32d465fa09e433232eceed0cba197c30088db09fd3bb643091110fee3bb28bfd17f10e94cc609b84cea64304cc019531fa1121af298ec6cb22754c6e34084c6a6271a6492ed25d10653e86217802518513dee81783049eef18947d04eeb9eee3bac2af8f7aa60f0e7c01786930d4e134497682f302794c162c89110a5ef3c1c428525f8d32497a978c6ad23d94ba601982fb25af128434452c98d4a47b2954c4d3099d4a0e1b1832524d549268f686f924914a0609c926589420432918c52b26d148b6606852b17f5486e070873ca433185c2c6915aa4172d347e78b48a403007c11751fd8e0a16128fcc4771bed47de15e92dea3cf1a4c940486f90de1ada301c5910c4a180a8efc1fd0b7146d620283c6a367015422d519f877a116a8ccd21b1fad460691e8fd6a2ff214c86651778d1a2af20dcc1b9019545a61708df6a2870efc22d513b906a214486651118d9a4992469c06111a5439e9189052a17f1a647f250b78b6e0a8a6decded1b7a157c6f848ff80c223fa83fcab7157640963478fce993707f41174c999932156c2b28c9a9f9f1b3430b858d24c93f1e3658699245d3f0e86986bc993332642af8d129f6f0cd46764fb381b64c123ecc46b0fb13ec602a92009f0f07248fe4f858362467a704c0db1c1137ae23b8dea8ea3035c3a84f8381b64c4a7bac07525ed20861d588209ee7038416b4f6f81ae450a70cc4631c310c4606d83108f9711943e5471d81b61c727b0c0e722d131660778c5887a301041e84f5f836a4bc27aec51d25913d060f192829c6f11bc71b4f3381aa46ca6f3c2b71bcd3c6628a922c9e1303548ef486981be21a2782c2af217d219601b88648f631a343d845878a3e161a703c0551c0d36160e28d849e0714949a54e898e0e3a226bac6171ae93c060e591809097033c42546bb8d1a1aea6aac5cd1aa91c0638092a89dff1be496b4e79866239e276cced9013a007400f827d019210a2777c5c10e193bb633684fe9dc7061c76dc50b0d0e0d1a76cc0b5016e09f401884289d8311f415f80ca9d3f1b2c4224e7d83d24b3a73dc1fb04a139de29b92e29ceb139c2674e65842e187c9434e5b856a095a72bc02d003608ba727d13b000200346a14e4183f6095271ec00d07a538ce91886b69c631a1c1944d3b86e634ea1bdc37b1acd1c3690c870c9c4b11f40e586f30aa5388e0fb92e89c2b2e2c3108a569c23039c2c04e0b868e0a4c80e4d878d6613041944897806e361a44ac89710822252704c3fd0aca1242703c2931bfb16dc6fdc1fd04591dd606a84650ee916762ce80329bef1c1c32d4df38ba24c026f5c6091c5936e629f923a9b67080c8124d87819e36e403447518366051c3a8907a9b0b11d428385529b0304148604d798b3e10743064d6781ce374c0f74d65803e04726afc1c706c5356613a829a9aab19f433b868320b20ad41294c5d87ee10fc0218461070e4c2c44987c88b5318742d4457d8d36162c96c86b8888f1464223445185d61c8a1bfc61d1fc908fe2c586b910a2206c42386d10b5103d62e0930680c3016407a823f00c20fd41f98e7a80c308fc1bf80f50afa01841f48025002e35641f483ef07e6149462e80591e663892030c57d047e03d4030810f039a357c6a08d5f07d235942288d549acb10c41f483ef18ba053406b83f300b2030c05f805b1aaa390422791d30dba39dc72d807b08ce0e3415490b70e4a1ef440a840f036213c473e86ed0aa5357e1f48025002e35661e18d549a8314940d44c5d80b24d4c636457d87d203d411f8d5526ce4d4c02c8061021e030402d8025002e008c01c83f31c8215f4712933101ae0f1c1e18d790b4a10c4719825d03e6442c39287270f7a41ac3b98c5d0446350413f91d324ee396c73b828108ce0e342088e111c9d15f69b3857c9aab01641f783f31cdd08fe0308143047e222a69ec1f326c915f62be935c984b30942b749498cf219d426848cb835e232a497c2290b7123f6292845891ef) (q (ReplayFast.packedGroup 6 0x14a449585210afe134c8fe86171faa1b749e58be11e06078c1c985e7078e280419e80550432328a9e5c57d274b0e94781492b8c2e1c14204842b12561a6492e93a527fe144c8fe857f2533073426986b710b61eec94c836ea74b2f0c5c885172795497634c861724ba4ef2495c6170d221b345e48b970a2e1fc49ff88530bff4f345f04529a4a20ef438285a90d9a10245ed8bd916921a64294892b0a4247f42bf81cd09a617fc35b8a5b10b61eec04d836f24424a6616393a092572f043488b8f0a2e44ea294c7050da6186430d8b8f14b6148449543bd8b5249441de852916a22d3c5a3869924a22d1428a86170d221b3486a45298c2e1a443669019081214a45e38be717a214ac28a941d10c621845ef87ff1fb24b0c41f8495274a2c42294c58d0c2e102494c93f90a522f4c34c88399fca08644fb45298b1a185c34886cd0a2a444496e82af22761a4443187ff106a1edc3f8902f0b764354332883909f214a4317483990721d7c332866709fe0c04a0dd16f06d54fe62c6861717921a649d6cfe5043227d26cbc6171b2e4b4294cc6170d224a649d68be1179a14ac28a8866a533185c5df8bc91786439c312941d0aae4b721ded2510b524a6480c8bc117b62f645a48bcb0a5614549fc8bd5283e186c52d83bd0062506aa0fc6990d221b92a0dcbc10a2a40641de8f03003a179c1e353f9a4a22f04204941d2802186c439887b14b61e843fc87bb26cf4fe49b393d3858e4f4a94cc40925314dee3579416a5334a6430b937b178e2f9c5e8852b0a2a50749f6d3ff17bd4dee30b937b279e4fb49ffc6910c2e1b34422881f0bce4e5496882191ca54fb628b851517194f3e5c58bbf279e2f229bdc6170d224dec9d68be117222f349e7c51927954eb630b86cd0d361ae44288831106a4ef428a8bd2a6f72e2c5df8bc9178614649d1529997822f6c5ec8bcb171e14549ff45a9957a2a349d687050b524a641ad8a811dfe2ae49288ab3279a216c3dd937b154a14847d091fca6f7185c3668517279d16a69d687050b524a669bd8ab68b532af455f9251275a1c142d4852123fa15fc0e684d32532488404d91f6a5332a349d082c721f343e492750e78c2e439c9de45a98b1a2afc92893ad157a45dc5599019081210ac2168aa5018e00bc1cf851727462ae42d486af27d916a638292990db6179c2bf8a9909a60eac2d453ad957a4944204941f0df23bfc55c93ad28362ada9d6c5910c2e4eb49e6541fa4a22acc55a851508122afc295941f2846413c510861b2841508e2048aa50c3250862ef941d1571507e55a925115662afc2958abd0d3214548bb8ab70c2e1b92a0ed3bd20de5002a0dd3f724924bc29d9c61f10694dee34a940e934b087c10c89a4a60f0e7c9835295a4920d3c9d9907f085e0e4ca0d86430df23fb433d835f20aa3542924c6f924a241fc04185250dba49241af867506ba4dec94a50558a4a4152a0dc6f90dea19d47f653b38df24eca978d2f10855506680692d0a82f09442ee5307a60e13a426351df8b2e477aa0ac7a727f5504e30e93caa8231a546e9540f8a461b728fbd07f010610bc910801f01c64bcc0c7867b23ee0d1aa06c81d0f71502e2c682190b55502602a83c6a36b148c2bf492b925615fc781809b07260a8402a91b4a80f14949265313a6264ef2a02c61b10c5500e0ba8265068d5006312869f0dc14ffe30c93caa09f4944827892b0136089415045c385d6170a9fec2171fc94fee33382fea7f324ac960537d84ca4df29fbd3b1276610ba9fac21f27294fce290857ea18b297c55d8bd717ba2c3c5f1821f0d4643129f8ca5d279e28c29f7c21513f14fb626884c709c604f29f5c219136d4fa610a89fca4f7186c2c6821f0bf649ec2df53e78b164f9634d8fe4a7c70bac35187ee9dd70b3477553e18f7617ec3118eed0cb517fe30d86990d6e214442d88310f760dbc163865b0c4617ec2ff866f05024c7a9efc21913554f7610b89bc9fab2afc5f28a6317b62f9c10f85bf1046207c3d388571fa94f6e365869927394f660e88c24a7af0a241b45391843e4e447eb5089843e0bac84486b6a48b061c922533d8122069499e81a6a7ab1acc09b84caa7a707341b74acd8c4a2b329e8c6a50de94f3e351868f21a916be9ab85aea79b1a6c35c53cb8d224c729e4c6230cb54f1e5c793c315f54f1634690d4a787087c9e0c2eb05fd3b8e28f8ee2a77f211441793bca76b185c9da53b18062007c9d853b3819202dc9d953bd8b2218942fd53bb8c36186450f5245a48a142a9dcc32906c549d693a86d4a76f4edc30f861d14a14ede539862117594ed630d861914994ece17393a0a7630e841c9892ea75f16e42f683c2a75b214441885fb0c46462a9d5c6190c2e2aa29bec4d3258e4df41b153a98c32185c5d153a78c32185c5d745a98b523f8c92753a58d62131c26881370bce13ba9d1c62525b94e8623b865aa73f121c410539d8d2248ba982c61926094a661799298938f0e642398428938b27144e589c7273718947025127a24e21ea9ccc61710694e5e0ba84fca6fb070c0e3937d068d4e56366858d0c2e4e4e80685aaa7230bac844538f8c2e3f1a96ec6cd0b1a185c96e5295a2264a54065538d85d63a6a9c5c0c706c520464088568a7131ab434453879066207496853858d1a1a3c56c538380c224529c0c0611225) (ReplayFast.packedGroup 6 0x4ef628a8bc4a7571bdc9e853a38d321a74597539fa19a4d5e7f288510cde3bf27e2c66726ad3eee7dd83ef1f894e3e97b86bca4eb087c93a537d8a3214545ce536794f6187c60a5365844e08940195345a42e4a1a5f5c61f25e12e9e28c8515173126be10f8219135d2e7e5cf85170a2a2e9a5cfcbeb0a322e7a989c52b107d4bc610f9282a533087c10c89b4a1ab1a7486a525f959214545695249868e0af413e4bed8d1a3f0a5d4c7071cf92e865d485150a322e825d4cba90a2e2fb28fcc4870acd2fa65d1851717d147de10f89aca3bf1c147f650c58d1a48ba5eecfe30d6d1e0608792028e3f085450444f99fae460442785591fb220fa1dec3bd0e3e13e42f58be289f3494438f84f9276210bc1de8a5f0bbe2f7455d90c5069e47e45f282c713fa0d2410a8781047a2c3a862c3bd24a21c7c27c8bc527ee1c1437c8bcf24622f92827c52b10ea414227cc71f09f249441de8bc5209e504428a8bce8e3f13e478783bd17ae2aec3489251178a1b3c204871f14be087c30f90c50e0e0d3c73e8be5179e14543f88863205e1ffc9ae92c2a18b0ef45eb871f14be187c55d8be324a22d348ef8be51dfe0d6c86251df94be187c5e286cf0d32477c2898515179e1c148fe857f253247da8efc6990d22435238fc3bd17c613e49288bc52492149492f8be5169a1a6438f8515179e1c148fe857f039a134c9a293650cb51c7e1de84f924922f9434c86b910b61eec42887f90f420ef455d925109f2497c5a68bc508124d9a27cd251085a13e49d883bd172613e452f8621157649445e28517085a0e841cf86cf17ae087c38f8be323be2c3c941c69124e91c7e1de84f914be2aec5c9862124a22f1428b86cf0e3d13e692883bd178a2e4c28b842d07260e8421584770d9e2aec204928317ae17ac2ef85b917c62f74107869b0d7221443d087f927820bfc587867106b613e45f294110a562f3a941d169169a1a4430e871f17c61bfc32d82c71fdd1c7e34887f110a64f345ee8eff219a2f921dec71f077a3c3e34986ff1fd91c7e1de9251081210ac2168477259200c400f85e50bd64a0c2f8916904621c7c215842d073e0e4c23b83a10bca477c064803104b217c48b485eb24f64b242048f0f25e24c4c9a5cbc30a2e2e42787cbdb172e298c5898b7717c228041d5821f047a3c3a978c6910d9a4bc49df934aa6f72f2c52c8e6513ed4d2e3488bd527ea2972989c625277a41bc70252f18d222f6c9fa8a62a5074944215928307794a565e48517172d4a0e2f292c90dfe1a4c20486dd2742144c16385f10e3e148c348927b0d9a3fbc59e8b4b16922ccc9cf8b46a4f7186430b8b8ea3bf1a4c17986a90d111c7e55f8ab7154a4eac55c8a99277a0eac9c343bda4a20ef4383871f0d2a3fb46b050b5a05e4f0283fd1df04f924ae5598abf14422ad455c861b12553586215842d08ee45a49d8471f877a1c1c928871f1ac21a4492f8e7d20fe2f1c5ec8a6117a214549fa507fa4a241fc04190b508ee10bc1c9834b20aa470285ad2510e0e497c73e8df7045642d4289924d21ce0ddc1b88c9119de328c2ac821f1795497658385151611439e52b851514b142d634886cd06923f5434e86b910a2206c85a861b106942d652d89ab1e6f185ca054d61877a0d3c383925108122acc8bb8abd157e2adc30b8e7d156a1454295941d1572179c54c84d5271d1c7e1de834f24a24064204842b085a032423b8031003e0e841c983490e3e35845e38bd9172a145c8b48a611c671a449fa4d618e0e39f420480c908ee0d2438f80b722d202741188d610d3a11dc1a480c908124dec8b48e329e5b087c9f74d6196162c4c57d8b07161228c410f852b1e6e3cb421f8d609fab1a4458593f5146138ce34893b50d9a1ae442887a11c663f5485a93c69fab296c531925d14b938ce5e08bc924ba2f0a495c52b28391c7e3838ab3157e4eac73e8ab50a5650749bd8ab8877b0ef4928929525e116a616385298e3e1ae21dec3bd282249442d483bd0a5210242ef892b178e2f9c5e88bdf0a2a14ac827941d0c362982495c691125649442048fd50da638cc28a9313179938ce3698699177e2f0ca0e93bd0aae38ca7eac6910d9a494480c8409209e4ec421780c91faa186c41a93db10c6218443984d30ffe20949de8bcd178614ac961883f092a4b1c5864fd58d32296452e8a570a56500443988750ff220c442992c30c061adc24a937c92571b349288bc917a614548278a630c36177c5f0869b21a914a6204842d07420e4c2ef85ed0b7250441078529178e2f9c5e88b9517be14ac30c941c8a531a443668529219a21443d087f905fe19c44958619216a4f3a495cb8b25862e32294c6cd17922f4c5cb8be116ee145430c869b09aa4e721dec5a924a2406420483bd0e0a14a430b858d12562d445a786991faa14848fe857f09a6439c5a58fed03ba19e433a86770d6e214441885fb0c46196c2ee82b725053f565a2869108122cf428b93a327fe2d2a495c52924a20ef42d4840912562f9c7ea852123fa49ec5ef81e31336179c5ba806713fd49ee30b8625277a49ec4198a61103a4d2c7814fd597ce2f1c3488409172a145c96e862527d924ae2d485290b1a185c92883bd0e0a1024495852123fa15fc0e684d31faa1a6435b885110b620c49f053f98c464f2e163865a9fab0ef438292510b52))))) (q (q (q (ReplayFast.packedGroup 6 0x10342224a35946a4f0c57348219516121c20688210bca2a4a4f1c7f1205e4f0410a89e2949b2bfc526943d0fe12bde9868b9c953f2bdc5219275153d511e51d8aef27862a5aa01c68f081a1b3c4308fcf280619b2a1ec9ed205e4f1aa1ad3b5276d50c634793948cdb1fdc412866ca607132c26684790aa548de00e802d246d46768ce9303072216e2a15c1a3034a5016025811ca7ef1b34a0253ed89ae2dd29ddc49f27114e5e24f83db07454b5623a842aa543127c344492b957610342f2892aa46f04749e74fdd809e069a336c40d1fba13f433685270bf6188c9d5511d8a3e49e282fc05520be0f0a869ca571ca22f0a0b6c5eb02d9112e00e802d22390a16142844aa0ff059c91b42cb859e0b2c8a44c59859a4ce22b0c519154905b60b68c590ac1306636586cd183131660c3851f0bda494462c86870a1e4ec47bdc4750851316683f8346984b2a94a058abe94530bac81c45618bda158232ec527272d158632e8abd0cba05b42b08ab5285e28a44ae943522ee434c7eb8a808cbb15840b693bb1ef638548a1869110c61f849f68b11178e2dd45f18a6112762e541758487081a4b5422483ad074e309426b82118d221b543d3903905fe0844142865d01de1d3c62c4c25978e3854348914310c62e545f1840d0fc211240428b1105d61b543d38c25039a4f049508285021e19740ba81a0a7db3dec70a91430d2220d442893ed09aa477457853ed8d2220d442893bf20a64fa62ef8b0ca7773dec70a91430d222f4486a8b089ef73dec310861914bd3dee5c9861b148d15861ad856102da3dea514d3bb286228a27bdcaa515662aec20685df125515860b685611ef541fe924801d006209dc1e1907ea79f068c0d380e301393dee9f68691178e2f445f18b95081a3dec1ad8be6a71f007401883c28ac30d241ad85609c2b385428c8515171538565c68517177d267e429904e92d32d6c28c8b6c91131b349e745ff80b217a40308169111115862ef816d12d2158470a923127ed15864b4899f0bfe13542b0855d10ce2dda4cfd1430d221af44cf8851109e20d47ec92950ab24142986c54924a105b60b68525283d450e36786cd17893bae2928097228524be5e984d516ed1e1e175869d061505b60b683b98a4a1a54926416d925e0ee41df816d0776149434a85b30bbe4c343c3895d0d2217fc775896909aa15749b48b7692d325a45e98bcd0c4a2f3a2ffc6911dd6093c1b587b910a643342ff424f849e2d1a3c3d38f021e068c0e68787133f1a4477586bd133e216c3dd836b169a2d2c3128b50a71f1e1c3488eeb271e1af44cf88510f420c043358667285648bc9f48a5f14c6189452e53e98c364fa2a15d0e7042a4ffe4fa851513ed4c36928849d1d2a152c2879277034e06947fc930d0d024ee6359927fa4fe0d1a986c6891dce311288ec11d28651e1e8bb8ab515662aec5108ab90f0e2afa775cbd1178e2f9c5f18a610f0e2f7a4cfc99f0d321a6c5f0499f8d6e213c42d8fd90f761b8c5a88a0114c625f6166836892d31ec45e9495d957a2ad426a8a98849f1354599416d82fe061c03f93d1125e0efc1dd83b90a4a1a542d985b70ca619641278d850aa6115c0618193031e31140b68335067a1acc09b8689094e05aa0b6c17f030e154c23c845d016e447425d84a702da25749a0930d1335257673493411df23e9c7bc8fad1f3a06bc06e83f30556393a127d3d10ca6149434a892f0b6e16cc1df83bb07720ef422b80910326063c1278335067a0bcc35981370d1205ac254847f06320bcc0bf807f288a23fca1547878a2a3942127d3d1125e0eec29283bd08ae063c0c986590ca616dc2d9818302fe01fc1df83b90f0e134c6448173188a50ac4ae9341027a093c35984bd27fd093e048817f00fe11fca23824f28892576986899f12fa25747758968a61b264c26a89808f0f149434a845701224f443c3911d82fe01fc1a086890d660d8c06080c905825114a1547878cb2194c0bf807f06864c3402d82c1285644740f884a91e4a3de47d28fad1ed6036413082810bf21e1a986c3430d0e19fc0bf807f261a50ac02c80c1277124be292944b08b601f404b8453276250f41a3868505f224baa25c52528963614229544b8a4a0ef4229544980c22222a23c09124ee11fc06554458046083413b80caa88714545e35441817202ec1b1511d8a4a194c23f911d08ad50fe03f802924912cb634c869d0d362cb2a1ed07f018209dca15543b95c614ac5625439885650de23a8477275550d636786cd15893bce05f85531de550cea1381bd034550c63108aaca85f146428a8aa6a85b039472a505d815e02e40f7905ca8573114019942983064922622c2f91889508e03f807d034d21c603d8870a0731a4481c52a18d220c0495087a7205e198442d87f1173e3f5ca1152a18d220c04950902f173e50943f854278346069c07181eea84b1b3c3668bfaa847146428a8afca843045483a81d4a83f1a547b8540b881a3dea9ffc69505f2165c34453f7a7ee186430d8a54a7ef29ec3108bbaa7b3135c9ec4fc78d2214647e353eda7da186430d8a52a7db29e43108bb8a66f4cdc37153e1842a0bfa9e8c6951fd93dee28a86cd10c21fdc29592c30cca1b923c8cf7b0f214f3e36586cf17f9479634887f1108a40bc3c98303051e02148f253c7842a4f029dfc69d2739) (ReplayFast.packedGroup 6 0x87c5f3868f18320bac24c8a8b178d126610f868f030e24e449e834d0696126428c8b9520524b9c06544998a3e061c35082eb23ca1b9413285271db50e9e0e78bd1157a0e9c5e38515153d0e9e0e7872318322f9c5e88abd17c6163449c8a61127a29ec0c3851f153e14645ca8ad516220bcc52683a7068e49243f9835904ca36cc105933d1852105c91185870cfe149c8018479093217743128bde95ab087c34793c305d61a8451a879f0fde149c24a9242953f29847198be28e471c8c0b68bcb153e1c8c0b68ad5261a1f8256acab715aa0d6c5854ad58d1a2f5c3668a5b0c361fc481793ef27812a7e39181cf02da2f62391c723179e29ec52c8ab5043e0d6c2258b0894630384246437d903e0df2391d30d02da2a7c8a18a7b06b61c8c58793bd15a91c8e356868f0b1a2b5c8738a2114620bac34e883527e24efc39187ab09a6135424a830d147a047c3a14ad795ae19b492e821f08952b5e56a8fd515012b5634790d495934e1c2fe4ac1842e293e52786bc955b03841558fe6953f4c348a18a7b039e29845e38abd043e145434787f1205e4f041ad8b108b871a742e14a8b8a2a4ada53dc61f0c2e297a532c6b7149f3f8c89541cf949e073c0b68bca949f073c5e78f0f223a073c52c868f0d9a185c70a8845103e2e3455a821f0be235d41d58b6c949b00b4a144a43812e35024d9c083223d10e628f818708361fcc622421183de50aa0e7c16d04222f5c108816d08721c0c0e786931486447455b8bdb0d222f04a058f0f171d084621c83490e06073c349816d223a22245268a4f042226cc5328f0f26f9299634783490fe240bc58793c314bd0846108892b8a2649e2108c6170d1e1fc4495940b0c2e3c3c108492b94ae24ac5834a4fa23a29945278aba94cb3c3ca174a4f8c2e293488e868f149e502c7878aa4949f288ca188217137d29360e7911d11121a3c0b6843906922934527936717fa29ec597851524e9293e30b868f10fe1fc458982eb256a1e5610f8794949b1a3c5718a2d24be272c10b939494873fb49da4a41843247da4d9cfed276d24ae10f90b490ff14545e44795a7d628b224cc5fd20de1b9a21cc1cf02da10e44448f0f286a12645d3879510fe2f6c295892b13662b5c5398691106a218443987f7107e2c9c1798a4104ca284410a82cd1fc126ce295840d2816507434885e515a924ae2958bad15521a4441a8873280217945d5487f974e2fd45328bf115821a442f28e5117dd1e565ab8b59167e2d4ca058691152112660b68f0f286a073c21c88890d1e293428a8a9f108a207c4958499281617c455d8795148626cc1d582190b611e562f8887f16e5126628a868f10c21fdc36a87a70f2a293c5568a5109320bcc52089ef04ca2a2a527c52b0a2a1a3c41a887328022b242f28a4e95931a3c28a93f50d1e3092495ca4d0a2a1a3c0e78439111205b47879435108a207c5cb892b15c629ec2f88b8710ff0eac43f492b839e298c52681cf1e1e05b4a1a851508721a3c4448845103e2e5c2f8892b16ee087c1d58d74953f05b40e78f0f149a1a3ca1a8b51167a502c5a64a8b843e0b341464a4d8872295c21c81cf11123c3c0b69435151614643478845103e2934562821f0be22dec1d585b0949b10e40e78f0f149a2a2c28c868f0bca434a545cb9d14922a9c70a8e32949b1a3c5d08bfd14d64fd45644a418a5614541a381750dca203633284fa8ad320342b44a35907e40ec9e045fd8b1a17f23c8c21f0f220a3a21cc1cf0d26061c28f84390d4e494424e854b0a8e143c4aa89c708520bcc17d801f06c64f3c05a811d013a13a40d289e382aa133221cc51f030e073c34986a71d2a494424e854b0a4e488c196841b12aa0bcc622809706c61fcc21c81a492ab393492448638d3e1b92410c6cd2831203e3ca88228fe7046c04b81a6839f1a4c37b8fed039d1f8628a8bc08cdb145455945af842e2552225d3c1242e44aa224c8450b1a3ad2222c23d0b890eb60ab815b03450e9e2259248839f0d3c0e742118d1e2bec93a8a46839f05b4a1a835b039e084456b8bad14e62c9c28c83a70d9e4c345f843a78d221fc481793c1042a2842108c1cf0be205b4108930d174d08461ad86cd0b5e50d455b8b490fe608449868bc084231a44366848727b2218c3f08861081a19b4222844900ee0eb41d386cd14b62c2c17582108fe71a44a1a8a4c8b5f50d454e8b6114822bd4348851913c5073e37b86932676073a2b3d21d05fd120e3d4830c839f17c40b694350d260d6c37b81cf09061fcc55d85670cd219ac57b83ab265e29a410f85ae8acf1a3c1ad85668fe71a3c3678abb0acf1fc4817881d09320eac43f8a5e893329449e18b0089071a3c54f86cf261a2dea0e7c16d286a0d6c0e7848307561b343479418839f05b42f881cf0d1e12649fa8a3c89334c3454d41cf8d9a1a3ca1a835b039e120c24383ab081a42ca241c6cd0d1e1fc48178aa515f64f0c52341cf90421b34347943506b61ad443088350fe220943db902f2466511c20694030cda3f3c96e82e90c460abc9d585271fd6126454c8a35027e073c26e87f30ebe506c81c41cf906a203c2b392ab01be120c0e7908c946b1a3c96e86232756149c36688350f6e28d49fa903906d6053c4b14a35a55607444c0482186b62ccc41086cd0d1e50d443187f10fc240bc51a84870756)) (q (ReplayFast.packedGroup 6 0x10243004ae7816a02cc1b1465d82864db22fdc57f0b12150c91d45578b1a17ea108c2110cf60a166e9816c84230a14108865d14f62f9452f86990aae2aea532c1e3093119762c6861704220a1432e8a6315ce288232ec2850b1a185c59f828514ca2afa27cc2b706c508461ad828504222aec52f9391161d08461ad943f02da08444628b2684230a14a1f821106be163453d8b5302da197428b8b3f0e0a23545528fed0cea0d7427c465d850a084453d858d287e0d7c5a9914302da1c14347865d1a8a3fb41ae88e50cea13e25a9cab314ae2cfe10f837c8cbb1a3c6a293f70fe2211457d87ff10a620bc206905324562c341328eff0cba0d1a593c54116431ab421c4a6f8d961b345f2428582da148c142867b24b1278e2759268915f150477f4673843e4f7a24cc4df24d10a1624c8b2102da50d45308b9517c6151c3918547178e10342c686cd0d1e19cc5ba83ab108a444440f87df050a35d2339c547178e1034347852309be18f45f392dd0c4a179c5ef463d8df647d22a3c53724a112665908499127205b438489e3287e39f429f81cb205a22bc32d809120051266537854718322f9c5a78be30b1a2f1c530849902da1c1455e88af012219cc588821f127244ac40c881d1fb241341ac939b058e0d5c6a88bdf0c7a196a339c21f0d1e1a8494193c3146a0bac3d384f30ce52c860b68ad58a4649e2545c1e31a7529be0b6943f0a821ab437d852325c60d6c5379381087129be29184e10e023d042c181e71a7529ae9ee8a2092671e9c9ae480f901e0a4243fc16d0e0a061c43f8023249122be80083bd08ea488243fc523030e49141a3902b0a7214f46144839a87e05b40c392492056008c06584170a72161a391cbc70a2e2e52372c3ab256513e621c85430196024445744398df6148c92086f4842305b4105c6fb0a4614ec922416d841605b41088bca839f082c0b6821118061b34536861b039e30143918c07074f1a3489d421182da082c5eb83a70a3213e433d8211041605b441c43a782da084427c867b08720e9c346820b0e462f6c3728bc1281620e6a038b8e8dcb1c8c0b6821109f219ec21c82f305f61a041748687074e1b3410581870a3e494428785270396102437284d309aa136455b8ad503c2437c81c46e582da082c1d3872317b64944293886e89f30844105816d09f2278c3f044f98e460e9c346820b02da2f6c52d861b263910e6a0393b484230e9c105816d0e4613e417982110d9a1f8421c44f98e4613e4105816d0a8e1f8227cc723074e082c0b6854709f21a345ed8bc10d3214ac3724439887213e630d8a5a88731a3441a887316162f6c9898bc08417073c10582e905e610e427c8acf181a29bc590821f214d13e654583a70e4610e45e986990b1a185c41c443989f2082c17986870e460e9c43f84d913322aec53d8937161e2f944998a5f0d964bc428993bd0a32061c2878439172521fe10582f3074e13e439193a314d621fa57bc51f249929ae587908914bd21fe55d84f9951629ac27c83a70b1a185c10582f30cf61c8c43f8a6315cf1a648ad89aa90ff163430b86cd10fe1a648ad89cf25e2501c70a487f90fe4bc45894a8b874e1c8c5458a2094cb1a6453289bc95af1c1c816838295ab04f44c0899d099a50748f74a8b957e1a645734a6b8416147c33d924d09f1293623282af229113e61058211074e185c179872315aa2a2c27c8515149a298a27cc4f914d52a2e56a8723041608441d386170d9a0bcc174868f043e2a2c27c887f15ad2b5610582110cda1c8c1d3861715662afc526c52b10cd16767e285aa8b371abc344859b0b39082e526820b15aa29bc10f861f074e1c8c6078699273d2b561058a4d0e460e9c5e986170b1a1a644d78fe4949b082c567820b144a293457b869915aa27022a3c547153d2bde105872315a5293610581cf15a1082e1d38a4d0a2a2bdc105852b14be1a64347861f0dc92bde1d38a4d0a2a082c29586990c2e1a3c3724af58fda1dba573cad51379299630b821714c92b562c6861727f92b162f38ab890df1a64437437d86fa16aa526cad513c60e9c1058699158a29ec5264ac593c62b142c68a230c3e1a649fe89be95ab2b541d3820b0a8e2acc52b86990c3e29365e2858d2759151e5268187093a494428f92490a1e152c2a38357003a008c0188429267a354256ac3a704161b7c56a8a9f09f12b8e34c861f0aaf087c9cf44f994ae1b2c10f8ad709f249742ab8a3495af187c9788b0695ab082c36f8ab3153f061c54f457d8c2e299227cc51524ba13e45a2420b8e462f942c68a7b14c6082c1d3834916261a749fe8a0084170e9c391820b10fe1a345318be527ea2afa105c3a70e46061c1a392490416008c00e8db3203a147c526943f14c62f9453d8ad516260d6455f8ad70a322e5c99e9445082e143c2c384530cfe11e480183a50bba15f45f04ad78d1a4fd256ac187060e2a7e93f8a79839649421d3c1cf02da0e9c5ec49e3830e0d1c6d99249203a147ca1f89e3246e07840d28ed922c1278e0c3834704160d3428f9029288a105c2878679280d084628f81870e461a1c34082f305f6490c2878e950a8e152c1b180c1016a084421c8429138e007c9e7809d034a058c4f1493d877a14323f9c78f0f6d126630f861714f10e9e0e7872317a229ec53083a7157a12641a48b108933) (q (ReplayFast.packedGroup 6 0x434019938326fe01847e345ff862248dc04a86951ba6177c03e85ff0b721a0c34285950b2e25ac54482951cba2b747f58f9c95bb13bc342868302ca057c1a1907f021a147c7794a8985360d1c32c81970db925ae04a827f12d63be47d38dab01ae2a240cf81930dba0d1c75f86590ca6397403b81ad1ef23eb476d82ab08ca3f9a544cef902e637bc0a6898092d701f419e833512d6046447f803292d743540b58059006517fe18892370772025404d86951ba6177c03e820f044a0a5c2da896b09de3ce419a8e410bfe043c0cf819302b21b741a3865305d2271442acbe710aa149c2568a8910e61e841818aa115ba3ddc5704a89a07a20fc595485598320ef42c38e15169e2af418190390f3e1e847ec87b70dce0da442a922d0c4a18645da49c58d7a2cb4428884f0f423f643d48303138a2b34544903515bd2b363d893690a4e0ef42c391c1159917fe2ff90d302d200cc25a8f8709560ef41d14f3985e63ce43598689093e00cc9c1937f00c24e043d88fc78c4a24324b5c09b24ce49047c98ef91f4e36ac0b98def029a25fc4c2896b1316263421e8fc6a4cf0a6414b819324ce0d1c35e82f3066a39046d58f791e9a097c4f25267909e3f6442887a105320a5c107810f03260d1c17482f306060cd472089c524bf3de412f8f4ca4830cf419a831b02d548de34a8dd302da164c2dc804d045243f480f860f032e459a8bbc69122ed48be7ea92178582094a8fcc18f032605ca8fbd27d1ef6131a8fac2c50ca147be23c83e682fb05f40d181bb021940463cf87a70f52216c8668b111f031a849334f7f9efe0fbc7c04ef3a0223bcc0194acf8a3e2b3a726c4d300fa4e0481d80330266304408c9264959f12940c28acf1ef6143a567c51f1c9a142c214818520212b365668ace8303060428551e5a74210aa8e0d43b0a561894561513b8d2a447e8b392569fc30bec88f8c449f3b00cc7a0c0611db6228a188c5df06213a8643a8853249e27fa188c6951ba60c440b6859324ee184c92b8637009e194c8b38e3f27a24bcc28f8197078602cc1ca8553067e49fc7a092c686230ee434a85b706213a5634c8ea1249d384e0cf819d02e50c46027809b07860e541c890211ba644ec18882db1c26474c0cf819d032e0d1c34082f31abe0cd40b484ef17550c46027809b07860e541c88025011e49dc6e9807d0536196c1378e5d0db22d4c19f83971d2a3f8476d86b3062224bc7ce817f1822032c81d847f22c3149c9b44f9da4fe357c85343119e9a3e747d68fa71e4a170401d83109fc30c7419a4e95811e01f426984ef0d6612bc19a847f1d2a3b6c065817f03b2068c0878a011fc245849278a0f22ff14ac503516190a2213c3d08fd92406271289dc04f01360f0c1ca83911ba619548b3829b032e09bc8a580c708fa44ec98d93b9072d44ee7a08362a2572794507848713e1447e80880c10ca1444601c806a8fb317e43ec4feb89de04cc08c8feb02193b6e76d93291e19098e10a826297872f143128bc2a14f072c2674f8b8d660e5a79cc6b325ad3b463468b2d245d0bd617a90a69d033ce47c58ed11d0200ec06c8261212d43a635981372606133406383e6a1bf03b487450b389a64cc485950d5826205aa869c13302d142d605a80b70ca142ce5fe903a9db7098476d50a785ee00ca846c061114542261618252a0df260426c8b6c9823063c0c9816b02e604dc19a4ad398222b4a82bc1d10a323ebe243856e9d2b3d3c7cf8e951f5d414e09e84cea09b0cf45008f4d04ba3c9281dc99b27da2f42814d33916213f3e4978fce9df712bc261816a9d2b170474a4e6b8a322e5a42ace6b1e9e3bec41f88549fd7063c08281689fc3274429589d2925f24bc5f34db9826e4f54267849f07cd302e5688ac70a5636e2373c6e71c0a2fe42958c0a9fab1acc82b4fcf9f9e1af45f34fcf90b2204c5bb8b9723f22f4a7e2c09b25493d0693684ee849f093c5a74b2b8d3e2caa76dd3291e793ad6029811c9d2b3c9c7a78f9f1f5200ec99483109cfb1eb443a4e6f8202040c3444e6d816e031c0f74e5183be4d32726c51f0a1138ce11e902298234c7c6084db9957e350455e4db38a562f1a6a2ca0f047a302a612c08f03491c8e252850a8caf1c8c6a092948773164c13a860f0772195c0c3851f1db60b143798b3f8396472232bc6570772164c13a860f0c2611dc04186951fe2109c012839f184a18d432986550c721b7414f808f032e0d1c3408b3e8caf164c13a860f27a2195c9604d41a2fe4d6a612c02504ea0bcc1ac83571aa21954602c08f053d2cfe8018d5f09a10ee634a8af7077209d42c986130c1e11dc16f8083084e00944d9c34b238121fe291922885bf023c16f829e8b03005c012805d0792101a0eec21109a605b429181dd03d21c242c441dd8422134c0b6852303ba0bcca1f85810e0a16242bf8b3f031e0d1c9248277004636e22c0c2f3030e0d1c924858104ee20e220ac4152001077610884d302da148c3828fed0b1215fc33d81dd10fe26cc93f818f167f115c20ad221082a401a4d9c16d0e0a3fb433d887f03ba079c1ae854313662cfc0c7900097fb28f426d896497eb2dcc26d89988b0305b40e581dd0b012cfe9248b3f068d2eb673783f31cd92eae26691d5098d2e8696a83bc96b316349664b2784ca2c9a5a9c1870a1d2cfe0118c28964f) (ReplayFast.packedGroup 6 0x47942ef906715be24bc4ae903b17ea1ec432f84830c4a05144cb4adf89de2b7c57ed25f13fd2b7e2778adf15c33d347bc825f14012b7e4208ebf1e9a35fc7bc8fa526d2033c12f8077036a0ac42348fe695bb0c0c0c88889203e076c0f285250a3e144c38381cf04520e5400c801706ee09e40658ad38c6e4e8492b4ad19afe3e9c7c98dab087e2d9a566c1c1020a04f2538c6550c1d0c0e28f8889041e044c34a8ad11d560ee411382e1044a3a2414f8349067e0d0c19c81a1027e043c08c8165159a24bc4ae865f16224e0435082eb00660c0c2ca849f0f3e1a247ec86af14e220fa32fc31105d6197c1814acd869222241dc820f159a2f9c2ef89c5157e0bac5894acd82260d2428f83b91112083c56685b717a245a47128db31b1a3ef47848fcc959b1a64927884f1fb21b8c2ef8acd138a0bac5868625161d25ae452896a95a3144c0e785250a3e2224089839521f60144551c34303412226383869511121b72544c3930065222608981d90a26147c292888903c207944b981db0bbe073c1a48593072a16e40408e5d04f2408409e8a8909de495c7f893b1084e11d42674a898c6e19547a080ca94fb10b42ca8a0f872616e2444c11303b21c1c44483830a4a147c28981cf0b260e542dc827b068619546d481a12762014c9d749e7803a00c49d74889911225ce1a4833883a7074c6e081471b49222608981d9111125ae34c8311219a0bac42787a9061e237e4fb823d1799229686684d510a6413c5b548898a26073c28f8525072a09ec2c985b92042177c08983430342014c87f8165275e46749d892571c4a133a1cac5930c1e184c31b82d5a762109a0ecc2e10545074e0a1814d1c4d044e0ec87070d2a4934a03819d02263a241c1942d246d044e4b585df03b21a5492681970692501c0ce834b04ae0d340cf851f0a26374c1b2837105aa164c1dc85b91caa013c93b83c3016e37dc3098391072a154c311833f0d121a5c089892f12ba4aa43d8811f16220bac186872110f61b8a089c697067204fc44487b10226057c0e98972911322247fe8a7d14322b945c48c17177a2cc410a8487047a3c4a444cabf1f9e1e8c452938d16251e8e2348fbe82271ec408987a303a7074c53047a395a6364a0e9c7b10dc6302c10a8ea08227237c53081131b763acc7438e9d1d8e3b2c07681af055221c2089c1b7022636dc6da845f15b9044e0db80ed02521d4c3aa90730ed6074c3d1811322fd0b560ec8695249a065c1a48339027e501c0ce896b06e2177c1a58257033e147c2898dd306ca01f40b68d6104fe023c04a829b067e283c1e18025072e26cc34b8efb08ba279c269815f11122f9c7e788a505aa2b44569488988ba05b413f836511122a2416a8aa31cbe386c72291711c510b566ca8d991b1e364406b82a900ee06b416a4a8988ba237c5518e871d3a3b1c75981af151122261a4836526d22b3444488a5836e237c56e80ed02521d4c3aa90730ed622940e9ce8301ae074a56ecdb51b5a36c4544c07b26e92226927884f0f524da43d8888915122b4c17e830d1da22c242958afd0c322c62569ce2b1c1e38bc8b88e1e9513363c6d084f71785279e1a48efb0d2e05ac08f89e7125e25742418b1105d60c34390887b207a29c69168bd10a561b8c3128bf893cf0d2422e869702da09fc1b2897314e2279c5448be715a3222455f82fd1d364314597861916092a265448aa39b662f42538cdd71b8237947018e0d055229c2544c16d0f62188c8b44a718362037403d82d4941f076434a924d033a065c4b583711ba605b414d833f04e202541a48339033e147c03e85b90d061654507815f021a3bca507c349067205ac02c932093cf3e247678f0b22e23d8a4b9cdcd1e3a3c5476e91711d1d25ae0ec8695249a065c28f940700fa013487e901f068e08a43438685011e0ee46b085df0b6e25ac01283a307c226ca4b5cfe122d11e8e5388a0f042a2b42241c92f165a4334188884f05d6120a2ffc5f904d10eb61cf842686232c2426a8af083b30c4491b83b9012a1a546e985df00fa0764127895d0bfe083c11285b5075a06f479c81cd031e49fc17487a28bff1a546e981d9125e134c18892370772025404d85df00fa16e434186850cfa16542cb8a8923ee393413793690a4e161c7ff8ef30272357a1d6c95d049e24bc26983b9012a026c8bb807d0d2a083c11282970b6a3ce419a83ad02fe061c0c181931822385481d8bf5027a433498e934110a218643d093c112e50eb6269834705d20bfc3d187a72022216c08f8149219a05c44cd41d986221a546e985df0bfe063c1d684ef200a07644b585b90d0a165c917927e92d70c4491b85ff0d2a374c0c781cd0772026c2ef820f052e0d1c174896b169e2af43d1c7a305fd25ae4b589e71546367459d49e7a6d22b342938d9d077a161c59b852b166925ae35e8859102625ac5698e6b1f5e2ac46ce8b4292d71af442887a105fe2b321d6c311246e1a540ce86dd0ca619640c7819904fe374c2ef83ad1f263e9c6d58f791f5a3afc01e80db08ca0aac03b896b1e4a09844f38fe713ca2784296936892d706646f7818f1d7e03bc03b819d012a01f41128297068e06f47b582fb05e64a44a139067018204fc7a6803300d607dc1c28dd8875b0ee404a807d067a0cd41d6813f060e0bcc1a3829704e216e474086830b2a)))) (q (q (ReplayFast.packedGroup 6 0x6841a38171021e0ba442a4d61a88236325e1c3030d2a0cd45e182f31655015e18185230a3e304402082c706da4e0408985b90b2a2d3c02b8be717a22f1c2959028982316dc020811313ce01041dc811306da0a8413285130a3e45dc5ef8b95178e2f8c206930497f306f40d0436d86da2ef60898b2d00812cbe1a18b2e965b149434a90b693cf073c151436d80820db44f3811306061a5436e8659053e09bc72e8add941e0d0c1b181bd0349279e02086950dba0c0c0898b2f0cb20d0c14f49c58b2e279a1b6c51f00820ee45d08bf906da0c0c2918113177a089c1128d61053e0b1c72c8a0f165a304456e804102260a7c112822707720c0c6c7938313893046291851f0d0a165460886e71de5363e0208113053e089411383b9060616d44e2806116323f1c9bf49c5a8820b6c1078d8d093e0e8c1f08e51222605fc1a381a105d2043c4e24d8d988a00cc0c18e0a9ac30c0c02083b90db22ef4149836d1cba283c1378c178cb64e2c8a54c118d0a1a0c0c18119181704cc0864bf98b6e2ef6181836d0082044c1508e5d141e2cb415182c70772147c5de852916a12ef672e8a0f165a0b1c2948e5d141e2cb435c8851106209945a58b3d168a2d34206860295bb14a41274a0f85e63f521b6c303066a1a541798bbd0606283c9c1833506da01040898bc300ad283e181833505e61a545de8a0f0d3201040898add17870104112822707720c0c19a82f30dce1a545e186831e712f0e09b86b305e6148c28f868921d23bcc0b2818302192b762d482a2941f0104181833505e60db4089869511de283c56e8bbd8b2a2caa59ac2930cb52cae35992a095bb0bcc373936500ad283e1798183023204c4932405785e61b9c15085b904e21a0c02b8033030604648a6436d941e0c0c291804102261a5459583c315ba089c08d892f05420a8c1638343034207341b64b2b866a0bcc7c54add8082283c1e182270226010415182c70d3214a2507c3030a46093c5a8924f0606148c28f8b51168e267c5a240418bbe01024b5c98f114b13645c647338c721ccc32d43958c72183a020c6951ba6010216acab30a2e2a92020c2d50082044c0b6839508b644ec20f892f072a05b42c980410d2a1b7416a84d30606044c1df913b12ba49f420c88a5270240ec59b92a91b7204cc09a8a8904f61bac30748a5849e433442d87bb166a433442d87bb24fa3614954811f12d62294859897d13ed0e560208113141e061c1ca4a0f82da164c0d38a0f0b72407c4214a0f82da014c89d93b107850e560b685930082044c1ca8add022601040b683950b261a5436e905f0ca6495c5078b2a95bb2b742dc42d5a8220b525dac6330c1d2e260c381a496cf1abc96b46e780fe02041a342d585aa05b2264cbd10a322e5202bc11b00ad0b56373804105aa164c9c0811327a2194c96284571dd6183c6bc8083083e09ec59b80330306069c0d280fd02063fe42644a0f8b72014c5074b439cd62f4a544c08315112cde0e58552941f283c9d746e78dce05b2597c1a521e2069a373c04102260b5422b82d50606164c373804102261a548b3860f1dd6107404186bd11fe43ec42d87bb04f62cbc0198183166b3e840d24b2f91de28dc0198183034a069c7fc90f1165d0b5602082d5276244ea16ac0410d2a447c59a82d50b260104089869522ce183c59b90fb00a249ba59dc51916792cde02081130b724ebc029926e966b18dc21185930c1e01040898b3515bb2b740288b2a966b16e49d7805316570d0c0d34ad3815e02ec173472385ea29120c2c1850e45291624e92d29113458c286465f8192197a399c2b30572183a373c041039f1a548e940418a46073c49783030082147c36c8733049e07342ef865b0c461ec437341cf839e010418185230a3e1b6444481cd0bbe2f9c32d8623169e1b9e89386e68e670adc81941cf8a4605b402085250a46147c28986d906060e5413c903315a60b5492b8623039e1af442d87bb10b2204c0e6884114022f4c875856f14aa121c52241cf90822d42020c6d91112144c29181cf15a6149428f8113072a09e439985130a46073c2ef851f0a4a164c2dc902100820bcc1ca827b1656044c1a181a100a648bc08e4b2f9e4a35fc1438f788083144c29181cf0a3e14941ca82790db22224569811300821cce56e8b3500a205fc0d040418606144c28f85230a4a1b6444481cf0bbe2b4c16a92570c462cdc1ca8e5d1656164c08986950b722cbc2778f251afe3be47d38f4d1f4a3de402080d104b60aa43994b37a2ee093c497895d0f621b2c5308b110dce0bac439887b0f4220d43dd93d705fd2cbe2929021163239742898523039e09ec0408343067e068408d8033072e3b6c34b8a011d421b8a595c6d91112144c29181cf0a3e14941ca827916562b4c0898359165e2cd61ca808115ba005c07480ca965f2cac17985130a46073c28f8525072a0c0c19e859302261a542dc831d06860e5c0d0811b275d2cae181833496334e0c3d8938095bf031484247519df23eac7d38ebf1cd2157c3a84adda1f60e52444c3030a3e14942898523039e22241ca82b305ce02dc87d801f084e195492b48898b2616e432a92570c1e0e4c15984270cbf02dc17343038d2a374c181448380863cca181c7070d2a1b74444830303c20644292851f041e1c1c089834912e62b7413f83b905c2) (q (ReplayFast.packedGroup 6 0x8fc33890b88937134c33b85e7130213544c9849b133a1a645718d9712ca266413a8bb4a1071a544ca507fa24636b27d7c61f1eed079e7d68fbd03ce3eba24dc6db0c790bf61e684c6802b0e2c24d8014847f162c34d86b9047e214417e881b0b593ebe36d86d71f5e032a82fc1cb185141761fd83fd19ed413e04982a2a09b134c64c8c970aba1594687504b889e0f22808c475089e404281ad0351ca1220e06a8dad086a220a81ac6db034e0d746c2502999d2404636d869507264be41e485071fb93ff62c58ec29fd710046724fe181b62f0a7e7c1fd1b993e4e0158f929f9b19dc1ca48218c2e2082568c69d15a13f1e2a791ec9f7f1a548ba4fbd8cea19e40df81bb09953ebe29f92e29f5b1b6c36b85889f5719d433c8135099606fc0b54fa58cf61b9a7cec6750cf24caa7c9c6db0d2a0064041845707913e2e36d8e51019603940d443ed808e0fb27c4c5990c1d111635184449f0743441314f7985824bd21cfc39f0a0a10ba104c20904f93dde10f859c9ee709c41a34f6b87ea3cba7b1c01d234d3d0610c859c9e73107c2c34f3388fa11d49064f25893a0eb2789c51d0a113c2e295935a9df703b40d79420982f0cbc09b816e887b16645da443b800e036c036872f0fda1cb43ce8465182e28c4704843d087644b2779c63324193bbe36d81a29dd711bc777480d819e01b2370c52b1fb21fdc40686e0936b284c4e4821f13692b6610a821715b1286e50d8a85042a28ca50dc219042e286a488c5f912213a9601d8ea49da300ec0354e6982a6051c7344ecf81e605ea765c4750a0e4be2763c4f11d7f11d497c4eb38406454a2e6c5cd0d113a9613080689d4300dc0354e9d80f201dc6a34aad88ca0a1c5564e9b83e6091a747c7c50e753a1e06f91aa9d07080c15d82509d03489c1ea800d002608ca735c3f1237d397e1c98f7a9c9b107c9114e458a3614ec2854e2b8586095a714c50b0a1e11d44d94e27826e05c22cece270cc61672713d3570d71387e06c934700d9170e34885c29c37117c246423180aa08c21d0c6830a16143c1d08f7a9c1f1ab437a85491c1b11d42134e0392ca136452c48038a6205ec3af88029bdf4e8431b860c9bcb10942844dd9894213326c6c58d103e20bc6c685aa9b9b015454444498d1e1122609c6a11d4a20fa5dccc130c3a2ee26e0c27904de05b26ddc38900921c526dbc5d91c7d044e01c80ef01ae05ec089806a9b6706dc4504db188c24c2a6d6c467071a0f4a6d2c55d03623dba3a5c0390e9504be0db812e87db0e1c1f683b09b33484c6cf4d95829a051c6cc49058b26183a477c6350c1d223606c806c910f166491c44898d4e1ab4244893909a632242939369127d122624486a7127112266ca8021002e1ad4244888d110e1acc19b811d0bd122366ca84891b4a149c02e80591cea23ba244cda5124a01846d68db30912149c02e80591b6239d44824489911a14ac2444db38d2e249435b885b0f7640fa6d6cdad1b4936c602e80590d5a39d448a4dad8cfe49526d4c5191069369635980bf1b2a369435686970d6e213c7ec80610d02030c02e80591b5a36a44714dad818602fc02e8059107e24546d4ce75153e154a6d2c86f0d6a36543598337267e17a42444da1881218326cec6090851241629589049b2b030c35680bf1b3a32246ca85529b3b1a9c49c869709a6249435b86ad1b2a24844cf893e9b2b19d457b4d91a50a171a6c7c617103620c49438d8d8bfa083c132829a9aff18d492b4d618bb642226a1c4611f05305e1558f728f47149c3d148fd813623f22abc6170aad2d4e28f8b528bfb185c2fe4c118c2e4b421e8c0d307a1061628f818498171a449c244518d22114211fc68f047d2fd62e0904b01e92f0e1fc803d00d52ef60a38f8307e61d5c42e80110006350a597c07721052cb634793b295fb145c3f84ae180a60f0a56ec5450b092b4691e86b893cf190491f43558a8647b21a9c35506a6032a4b5cb7309aa2f3a42acdef028639a222cc07d010611621f0c07f0106143a1b6c31d0d110c4603f8081017202ec8e44303988a00cc08c81830942302a089c75f0e4d015e1888b108083177c0208113165a0db418180570082044c34a86dd1ba60ee44f38227044a196414f8e5d07c2061c0d38739005e2b3a1f0c33d174225ac70a84ef067a16dc42a436d80ae148c27783030a3e144c19e804102260ee45d0836d07c20a7c72e896b10ab215481d8afc92d713bc4978ae090ab13bc19e917710aa2fd498e861912d521567d28d7f24be3e4c21b89e887c3015c02083e1044e08941dc851f17420c0c291905d09de0cf413f81130526396432a8ad120762152568ce59058e083c34a86550b6a21544ae824f1e723cfc18848559ed63e947a68d7f1f5a0ab40fb85f922b90f861b6804100ae148c2778303067a044c15082a31cba0b1c1f0885520762b4242ac6990a3e148c9b48529168e14ac5a2436d8082015c18181130d2a16dc8108eb505420db415143e189de24bc826436d868606840e7c1bd1acd015e5de80410226015c14f826f039e39741818b2f15b9073e089804100ae0a8c36c83b90b6a0a7c1378e5d06062f0c5078c1680af073c02b85b50caa0c0c02082930772147c5d0852306da39641128227041e304416d82e32702044c5e18a0f1ac200ac24f83a307c2032c728817f026a) (ReplayFast.packedGroup 6 0x3bbc0dd8021004e0b843498131067a08fc67686db0cea0b8c16d813303dd0ea6170869302620cf4629823f19da008401386db0cea0b8c16d8143029a31ac648810522a206ec73681338aee10e40d38295239104c6098867b0cf21b6c0be4131826603ac34a8e570262008401391131f6e117409f802f00360ea46568c4d18ca00e41f283e900d61c9439790a10fda13b42468cb1086211d41e48cab0866329a1f2c45d0d2a19d433c83c7194e0fe45e1872f0fda12342198cab08ea11cc26843a98cf619e408680eb0d2a04c416d8021004e444c7db813f047e00bc00d802d0e1605ae1d483c708ba1a5434986550be605ac1f287251da2442c5e183f3197e176467943e58d261a542f985bb08ba42843e9870f18f60f942dd86770cea505c1838127014e06dc317886f13ca0fcc44049e58d2a1a4c5c189e504322a8263dc5bb19fa332c78885d91a091c3e84a825d261242ac1a18cd482d716ec63d8c6d02d62f0c2ec872518ce425412e9308875300ec22e80eb005e006c016869505b609fc1f4840300d61c94393872f214242543f6848d08620f2432a85e704a60ea463d8c6f18ce17040b543a9875232fc2768433199211d466143a98ee600ec12e81f30446342c67983a911521c3a685c4ed01ea33f468a843308ea342a385c03b01d604c416d8021004e444c7db813f005e006c0168c73228a1c94850914d080634042768d0f08ea179c683825300f60e343858cc4a29b117434a8693078e33dc32a85f31a2216ec7888d0108e611e42ec8d071a1e33140db82b11c394516017801b0d2a1a4c768910b07d233141e385f30bb233dc89dc3ef1a013ede06d80d7192e059c6754131827e08fc34a8e5701d60b84657803b1f560c1c098816f18ea3edc09387570e5644ec03580db1a1944ee017801b0d2a0fa41e38cf907f234327dbc307014e02849b68319198d3eae3498fb6847f008401386750cf20b84269811718a63eac099823f2225314e349833d18a5449e06d91d8a247045c629456b8eda15aa88fd0e3091943fe34a82a11d8a502287dce5d1cb20a82762c031003e3b127dfc04f1f7d43a636d86950782015422b8393078d435622d8c3719e6271c425843519e9434e00883d2a1a3070c1a350b78d0a181c1a350b38d120cfc30948898aa622240655085937626944ed428f8c420a3a841c61d147541ce5ad861d1069113622685011d7d08c61e380310461413600e8031078d29962918a64a06b148c8b650299d561b9c0b686851d314046893883e911302f405c808300fe22227dec68f25b93eb6291824c9eef1cd48578dac9e5b020403f91c29dfb1d8c0bd4e99810602043094e61a28a3d7a702c21925ee43325eecbdd1821304e14a82b7068e070c0654acb8da63d023fac081010646da3e0c54923151dee36d86d709c616223a5d0ed109513761f98ca8849b137c31e424b8832183211fc4cb08f213320b5cc7318de31b406d8f10825719dc36b83df07ba0d4c065902d0e6647d432d411782d608fc269810f022e04ac0b7416b89a63e72095c24d022e05ac269810f0cea19e409584cd07ba092a249c81b04933bf433785ac8257093408b84d30cea19e409583dd099907e630e859c8257093426981170cf219d426686d70cb61004265816b1f7a07e411f813f0072093c0358725214204ac249830706320b1491282490db6116c6398c6718da309c12f843f13d1124e0b5869306e60cd2095c16b047e04fc63480ed02560c1c1b3c3731e01093e06d80d919bd093608b816b09a6043c33a86791f3a1334265847904961a4c34a86d70be6174432d424b8db6508c6f341f9822e0fa434984d30cea19e426686950be617641fe8cc5047e05ac0f0811707d208fc0b586931596257426986750cf2133424983fd0d2a17cc2e885bb039a04fc1278335060e13740fc877b0eae31cc124c0ed025507e6124824d049607e412f82ff251a0d9a26ec2b11a2109260f9825d0491124e269810f02dd0ed62608406822f3e940b5823f02b600e4565813f021e381467580db022e33946098492822f05ac11f815b007204fc269874b00d6004407787270e56320c3e090730fea47e41d883b5022e137461a861d1eee2192702c3fd19d5124e6728ceb01b601ac39787ed09221174248849308c6117c218902919dd304e0ad8059027e036c2ad806b19de1c94260909319ce36b46748475202240d2565c16b03c608fa512c69d1cc24f024e0c9c11596085c51249af80aa46bc1e3471f935e1c7c5364bb58cde0bfa0b5c4d3047e043c0b581730cea1a4c33c8bb5182604dc19a8b11098e149c9b4834f1625304e269823f021e05cc5da86750d2619e418383351826131c2938693157a4da41a78abe9827134c11f810f02d605cc5da8e050cf219d426984c70a4e1a4c1758307066a047c609834f17cd381617584d3047e043c0b5811f1c09265e74c8695132e26aa74cc6951e59381634e8e98976b2ed4269823f021e05ac08f86931c0a04dc8268bd1156a2c2434e82eb1d333a641864e0589a608fc08784c102d52ed62698fac932f086452d423f82a208fa24dc695179627dc10c8ab4847f08fc349899a847f25b48418959043208fc24d89970bce25961fd8980893719dc9e693e7109e185c30f8fd91332259491c86230c6a38144ce423f92b2086424d89970d36))) (q (ReplayFast.packedGroup 6 0x1a4c34a83e90be61954079820f054204c4170827f01b60fe41fe83f3022605ac0be813f067a27946768ce71d6a314c25a814318d505f634986950be6442c0be85d91d06340c6798ce7060e0f0419e831f02ca059c2188c6f18ae366464a417d8d2632ec663833d066a05940af8167060e313c6339215191905ae1f983fd07f20fa434a827f0e4a1c9c400906b109610c42438481086a0f0467a8cf919e611cc7f8805d095a04cc2788cfb035614c2089c5bb14e2310c61c813f0bb230c412e910b20ee4c22079c6950d2605ac089817d01e60fa41fc865507ca17ca079c17d01b605ac08982931d8a1a5475780f305b60b843988a71027e2a8463d8c3717861cbc3f6848d08ba118c2308c411b96377263dc16b02260a4c762817d0e620b845388aa1027e036c34a8055045e07ec6188655188611948c2848d18721f9c2e090af21764c444264aa18d2a10c45508c3380aa0f22550c431027e036c61b8433178630ec3928655212619dc3078c43138e11948de8c388e6305f40b5811305263b1434a8eaf01e604c417182db05c209fc6198aa1087e1cc44f2c69313c92a8606d86931d22212c09f873b067a1ce45504c3381b61a543498055079210c4748884b027e1cec19e8eb51543314c3f68143091a31ac22e915082fb05ac08982931d8a1a54170827f154205f487f805507d20f242188c3d0eeb033c748417d82fa1dd25c1c27f10c905f6089829302d61b6c34a869307d217cc32a85bb087a0f9461e8cd308b634441f782af02fa3402550c693047d1dd60b58775187929c6349833d18691dd6170827f0ee9279619e8ce48eeb1a4c432823f827e0cf4675411382d60b8413f8c2f047e044a398c13f10c910e6349935e847f05ac61780cf00ea0a8436d86950d260b8c13f83e90be619546568cb307f20fcc2328ca71952372c1e085d90862115c64e884b08e60ac4398913f035620520b5c299087205ac11f83e907f23efc653423f82d610e411f8299052a1a5404a809b0caa46146538c9f0cee183c65989c708ca32ac26ec3890ee905ae32a8439053232a41f98461047e0a5464f80f305b632cc26e870f195617e41c6816b08622206385848c82d71a541e0816b080a179c0c78199195e094c63e8c4d02a2327401c80ef00d6368c393470f809e1a5438744dd85320a5464f8cb30cee183c21c8ca907e6118411f807d01e60b6c65383870eea32ac26e802501863c0c21444dd89ba11d46ee477588661f642fc870b8fca1f5420844dd9bce0ef423f4439853232b211fc29901b632b2079c2db05c203cc06b80cf1916438461640f38d2a1a4c079823f07d219542f984390532329c6568fbf09b910e61f4869504fe0f946538cad19660f041fe83f3086232bc65484ad0bb246146588c9d056230bc01a87750362322a1f2c3e90db619dc13f829321d2183c67b845b199e33f41f982af19e643542ec89c70e6232fc67a878503ee17fa11fc0f302621a5416d82e104fe08fc6568cf7192e4384149805507ca30f476293271d2108fe079813105c209fc3858881047e324c21c8c36847f0a4c76286950d260b8413f8055079210c44f28c2d047e3a424f2c69500aa08bc0fd8023052604c417083e50d2a3b141e484310db61a4c170827f034a21946198c3113ca1f9c3bc8c350caa461419a8c4318720c1c78249e590d21234620845d038a04ca440cc2f0227044c432470b81e61a5414c8ca7009e1c2c387c39320951c2e0798299194e0a5464f807905c2322c08981310db61a5433c8cab08be1c2c03580030072313475a8193013631f428783c1035a278c38787650e8e05ec15784f719663894658470f88be1fb47048405195d1c2e22f86950e5e1fb4704848d195e10c41d4c405078103ce16d82e104fe0e9401e83a90e160a6465683f9022601ac85d872f0fce03cc317c7d9195503ce1708299022632b414a81310fda21a4658847501e63c0c33b8a71085503ce278850701e631f2089c6930c5d03ce0d6806b02261c943958c4d0eba1db4025811d1d0e05ec65780f302b23192385c27f05c20b6c1d4803d074a04c436d845b0e1630f461783f905260f94762806b0e5e1fb44348c410e1e11f43ec8c3b084e141c0d247d98866386a387c6771886183c2328f7b091a10cc61d470b82621a5434982e104fe1c2c1f483f907de17cc32a8cad1a2234042dd829319a610f4157817d938e05f4683470b807a1a4c21c8cad23f61cd485d806b0c5f04fc9af443990ca0f9609f814d0e72314a1d4c03d0d26322c64b90e107f230b48fd8735217601ac11fc13f067a32420bec389086e1f620b5c695003a453a099c69505c6444c89f807d1d6104c634982e1026204cc08c833c826704c409980d7019e32440cc8c34826700840138133222604c407f86951cae328c01d86db0cf60b8c170827f02d6069414a834682d700bc00d811908ba1a540cc81ef186a15540438ceb0e761fb424883e907f20f1c6724133818e04c407e8c6b01fe320c0d986951cae328c075802f0036008401386db0cf2072c6f38cef0a16320c03b86db0d2a069414a809b199a0f2421381f519ca33a46dd84f71df904c601080270db619ec33c82e305b604c40be80ca826319ec33c8133021a0ea4170869302620cf434a8e57194608fc6768ceb01b603ac017801b005a0b6c0b54133820a) (q (ReplayFast.packedGroup 6 0x33469680e71a3636ec68f8205040e00c40a381af016e30841f3856307d214fc6978ed11a621594392872b214220043b6812d0a664d8c18386df06ca2b9a6decc2108c2118c694853f1a6136ee03c8147055a09749b6886d060e118c2328d251a6234cc1b88f009b3304fc0a38d61827a345a2e7c2a70b9d34ee2318ff29a2b349484c8d1c9a2312b46974d0f84ba342e692831f1a3d34161cb906899fb19546994cfb854a0a9c15482ab1a42347c7598d3299e30fcc69180e104c200ec0368725212633c468f8c2d19f933c61f98d2301c2098401d806d0e5a1e74392909319e216ec67d8cfd9a6611dc6d68d2a99f7348c13080e10556397416982811a4133c68948d2b08ee31fc6994cd586e23492667c4651a6533361a18d209997036c0364cb581c21242647c28122c9323618f8d2498ff0fcc63dc46f07ad315e73d8d1c8f1b0abc3c64c5385660b9c1cfc275077a11d41cf4c439d06310618c8d24987301e49b84c379a420d0c68c4c318962345a1eac5c108de42bc3bc83d5002603d2616c0e10562097c613c3f31dd5212612d82811091306e283901897eb17d43154b83855208cc3a28fe703e207dc404827f1a4218ac1a185f5067e4922550c4c11a612a2e6c08d248ddb11d40418fed24761bb46c24a4d89622932538cd2514ab057c526c3f51a5d1e6e3cd8d1b22d6056c01780eb020e04145268d191a4606d4698901b09620dcc69d8d291a5e3c0405b8c4915ce0fc469986df0a821524a198525084e34ac6d687c90f9e42bc3af88090fce05e4316840d0f951e6e0d681b11a3234c4566813f02be13046978d2907ea1e6c85790bb22711e6e25d84c318421e6c52a8f791a3d295626083431a4234a4566815f1a5e0fd409f8a551a663c041b283711a46097c16b4a5580be38dc003920680bf11bc2e081f700f20ac402c8c2117ea0f5412f825d0f921f3c85787d11a463474838872f1e0a0c1c02f90b1149a04fc0ad8f1100d6346c6938035035a06c468c8d3100fe041426184bb20120d041cb803280bf035c02f8d1b1b4603ac8b54a4d959a34640d68d1b01ce2a2c7b045cf8502099a2e4c5cf0b91217e2008df28ee725f494693e08ea31be44f3865a87cb0fbc1f98fb887b740ec83784db09aa264a09dc13b0bb60b0c23d927d07ce00c41ce82590c260d84328413b8386072c0e381bd0172176c161847b00b60f6c24d831906c2194409d868309521274250861307ca00cc0fd87511fe21dcc0b8885e93cb157c774485f823a4d046e38ded1be236f401d82208ee7043c29281a28ea30c6418387508277126c0e5813a8e63187c30e8a548b4f13645e54563896612a4344453f897212fc82c449b8bb638aa240cef9029638821f2c01d1ac10ea67eb8b28847f162c2e3413b880604ea110c463224d07267018a6083031314344413b82761acc265417d8a3e06020b9c52508a505ae0b58e01086e34b20b5c43f086634aa098c0db22321f62089d12319d903e6230856507e21242079c69305c203cc089829501f20cf419a813f060e0c6418d813101ae19540b5936d055a0ac466a416b81ae32d4633816b198a332c03c81af0eae29320b5cc6710be41ec627819318fd04c607c82e10d260cd418c8131060e0cf409f8113052a03cc6478c8d055a4db406d8c968267119489341318262044a07cc11301f204c614a867b031e0d1a07cc11301e603e42aa8131027e324409980d719d631ac0d7809b03aa42f40b5413380b203e436d8131027e044c14a80f30dae333464881f501ae33ac2c281c90266117423e847919e2339c0b983f30e4a3b42098c0f90db61b5c2c48131022650141708c9118a603cc77780f90aaa1b6c36b8585038a12c463581af02fa018429f813282fb053406b91a51da103e608980f302621a4c1708c9101ae03e4a028c53029a045c67684ef07d233ac768817d0e5e42843f6822110d233ba110c4b11bc231aa0bec0d700761c940be8ced02a60ff4768417d8fc61c9406b869309de0fa40358869028e33bc2588c6a81f3324406b80f302260a5466681f5027e03e412e8cbb0caa016c6758cf108ca05cc3928ed117860fa41f9817d19c905ce157807904fe1e1440a8269035606c42fc813319de11d4674416b8d2a3b445e183e90782339207cc13f1922035c0798113052a33340fa803b058e09fc03487250e4e1cbc3ae87730fda088c110816b02e6043c0c98c83035a43d41b487b70f420c0407c817682e7324460d86930d1605cc269823f19ca169c24d89ff19d6158c7e1423f8d2a0ea20b5c43102d633943878ce919d6117c24683e907e605f67df8ce682d719546758cf107f243ba089c0f300760b84089816b01b605f4035872521420f9461a8a710d260cd411f8307184212040b3815f185a217c6134481847e308408b8c3e847f1a4c19a830714e2055c8788c27047e30b21f2c11302fa2e0a11fc1af025905f60b580db022603cc01d869305c209fc09f833d14e2021c39a90af217601b412e8cbb0caa43ec2ec8cf10b76339c23283d682d71a4c170823f022609fc4328c3c822703cc10782a102621b6c34a869305c209fc1f486550be616ec0898c3d1a2205ac662805b0bb2080c7418d01060e0fbc1fa8cf71a1a0f0421884571512014c62d8ceb067a0c7c0b38c731b32325a0b5c0cf0076097485693088227) (ReplayFast.packedGroup 6 0x840628765019603343038d1f020a346403b84a101d600bc15d8d330b82097c2378d231bce346c69681ad1a4a45243a2871d06360dc43b188091a562b9c0bd86df09e218c42fa842e8577181c15d8d1e9a77181469d4bf588ea34aa3b2ce9b08ba12843b2879b1a491d9622e86071a3e041468c8077094245243a2876310121d946998d5f08e611d469485c117ea0ef26afc1051a3201dc250845d0c0e347c8a487630eca34cc85890af01d634ac7af8d3108f234a469685c122511d96075847d08ee1d946984d3b885e10a428e850a8fb7041c082847108de34c480d8d288c0f323430345cd98421abc2e64607805a0942250c4a1054a00b430382508ecb3d7c6954607988212861528021004e00b40628d1f05520ab46918d210fb61284889827c8943347c1568d21068600bc0138021003631141588d33005a308430387651a62128497484c302191d9668f82ad1a420ac469986091a560d0c68c82a91a46009c3ed80211bce346c69680ab014e03ac2af84f71ebe4cb43b247db9a3e0ac469984771a5611ec694838d08fa34c401082ad1a420aa469180ab014a03ac017801b004e31141a18d1909ee3d7c3b087650fb6104c2fa8e0b1a3a07cc01d8710896f149c6108d81218234640758107094212d425b8d290d120fcc69d8d2b1cc236b269dd0c1005e0c6c6c082a51a76348c1b88d5f1b624eac19d4db188ee18147164d3b85560a9c6998deb1a412e1e053879b86361e6a5bfc3e90ab6118c5bdc7ed196917fe23985ff1d652a2e88a8cb48e3306dc0da8d171a3217fc09f8a8a8bff00f4110c55b0441102e2ad846301b620543f1886b0bfe10c47f884f101590816610853f1a62081410385631a5e156c69982031a420abc03c846501b600c438c83e71b6e0fa4693870b0816127482c84c51a2e34fc0db909b17851c2e2328d2b02d617fc2fc83890e151c666998d21055e01e406d847307ba34ac30a85f90a5f156c23283fd16fe43648ff8b8716f6124429787189a1f06c469d4c3188ca34b2597c25f11191f1e23080db1e22051c618413390161f4469381331b6234a2099c3e90aca036c0998d3108c606c43a0c48b08620f647f841339a4e15943a08d33007a054c099474187d215940e680db08f6017416385d11c7e03a4693815317861cbc3f685ff0c93020c80145ff81b634ac0b5845f09150f662788530864b035c0a9806a825f0fcc237812f036e06c468b8d1b19aa0c942dd83d8864b0fcc237832507b3036c0628c211ace0574697855b0f8d0c962e08d1f064a396a097c3f301b611bc1578079229220543a387570e4a1f441ec85ff0b82347c72c8e5b1a3a0c1c01d806d1a1e345c869812e8bff01e4157846f01b61d021ecc0db0e8e1f446f841c1855e17fa062c1c107d234b406d8eaf1a52031468f80c707fa0fe46978d271c7e12b42e884b51a6234cc68b8efd1d620ac459783d8838334b40e08463039634c20e0ce49018a347c7628d330c923b146998d2d01b607040628d1f035644f415dc25f05753b1669680db03823abc69480c51a3e06ac75882b1216244f485d825d178601ac68e8d27006a38062db91848e7b33f469141c18b763abc6948d2d0356031c70081c107ce49f41c88d2b00f6353c39e4e01818a347c121823b1d623be470041c18b763abc69480c71ec20704759ce3f1a4d07067628d2d018a347c0d5803d17863acc392823d2142205403b80091a32049c0e08d169ec33abc2018d289d5f3d847574f7987d646f23e3c7c707ad3d8669681bd1a363c1623080df17793bf62368d2908e211a46998d2b073237ca77cd07900e13bbe25a8d169d673b140d5909d1c9301dc1ec4e2181b23a92700c1bd038e070c68d8e211a2d03160e380c49887118c696412d8bb2094a062cd171d66031406b8147188634cc77781fb1a3a00ec0348725214206ac0964c43828e310c01d8e491a39310e75880c501ae380484b83d983863462062ceb1018904b609481c311990316062812d1882095a096ceaf0ba634cc2ec8d2908de04b4062825103f6347469283d90bca0cd21eccd2504c20dc4691412d9a5234cc2dd81ab060e04b43ad87d107ae0f64032800d002242941578c429ddf03148a94ee9838e429a762cd2f1a7e054c0dd8d1a9d633ac4759c1bd1a353ac60a38eaf838e345a74dc0db1a5938061838e831a420abc03c80c504a207ec68e825710da11bc7004e9187e634b2724c0d7018a07ec97f8e471a5216ec2e98d3308de3c447248d269c4341ec68c4e1b81b6446a700c5d91a5136ee1578d33054e348c2e98dba9887310c6904df18b7644826e3ce831a41343e15a8e5904ae343c68e4c1b81ce4542424c45f07121042324c2a905750f8e1cd83e685771954691400b8012002c84f40c19a2e06dc69881b31a3216ec15b8d23058a34cc35780c9018202ec61084cd07c60aec60d8d2b0bf2212468e90090066042c80942bb84ca19247c442818b7634bc15280551a3a34fc06d83fd1da21c9484a82811a420aec68f825d1d350a0668e85bb04ca371c68f82b51a460a741408261134d0b4e153828105a5371e0fa82ad04ba091a6decd2d08c2118c5508d289b77039c68d8d2d019a02d46dd8d1f1b8e36f41294dcba0f2441a6e3c0cd1a5a039c68d8dbb1a3e02d46e58d291b8e094a6e5c0e71a3634b40668bbc9b8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ac83882b7025e032c22e84790e8a34c4098cb8725de345a097cd21010622d469585cb0ba2185469985f9116d03d66968d2300be0174062913f1c0e11cc6938d2b014300f41fc813080bf0284694816b018a34b406d83f308c2017c6959129215e1f9c07a8d21010244cc68f8655091a34cc6a782b1119a381c12e8d1c81eb3354132805f1a5634a469683f30142031407a8d1f1aaa0ad496d85c9226618542f389111a6503d60b591290f92428c0fb86551a66070415b910480bf028406280832266347c6968d290caa34cc15888cd04ba347402f82e11b7e40b202fc6551a6634b432c8c210dba0ac4466825d1a3a14bc690812f1a62349423083f301b605ac062844d1a4e0e1c788805f027e34fc2b887c701e914be15988be814334a40b58c2108ba1c643ed86551a6634b42978d1f1aaa43ec3b285d70bce177c5268d2b08ea34c40978d2118a602843444a4d87e6036c89490af0fce1f642468d2708620f02297c27f08ba0ac4466825d1a3a0a4c690812f03ee14ba466c0db184d1f6e17087188ecb3a0c83282a08e33335432f452f8f1a34c42fc8bf488170fcc665416b9a5a335432a8d330eca347c2e08d290b7605ac93e8d2b08d601ec02e82b1004e031461080db08160acc89f82e708f20a4c32c8d311a3a1b7412e81f300761374697852f216242743bc813f048a359c1838d991a3514be0d881b71a36345c2bd92fc89bb0ff42ad91d71995102e06d8cd50caa34cc3b28d1f0b8234a42dd816b24fa34ac235807b056234840fb85f90816349c1c88e3f23de197c698827f0c220704297878b1a5e4bbc777440b88d60fe426e416b87d21d9468f8cd50caa34cc1588403080234b4693840b018a017489f8d211a5e05ac385c083056e032a0b5cd2d08ca036c0628d2b02d61c2c1c485f90aaa15942088d1b0fae07bc85d813f1785102e23c84731a6234ac03d84011a4e100c69783e90e32102a3ccd07f00d91d962dd80c5056a4b6c3b290fb0cbd1d961a48e5a8e3b41641294181855642c2099cd291a3e0aa406d845d185a34cc23b847d1a5634c403d838d07e6424401380c5036e345c6d687cf0fa241c43978071030204fc0994205858e07ec6788d1c825b0814096453f984214fc90b46ed9882396a12cc7250f0a02d47238d1d063209647e981f10b9e3482318c03b019a0c940368d1b04c2039c691460789a6009c09f8d3f2182349221dc25f0552036401380c521761de403882bb027e34fc099c30702790496693803d07fa097c0988d2b0e5e1fb439290a107fa134c12f8c2100ba11cc93e8e3f1a4e04cc5bf8d1b1a62130468b8d3f024a10ec09488cd0dda4baa21dc0a903660f5468c4125807a1c9484a872707fa097c15480d9183e308c15e82c51a4234cc03c906d08ca205421d81251b4517362c985b88b930b0c2e992da8a6b0e4442f44a1856a128218ac1b11c39028618a8d24804f009c0c18d18804f009c01080a102ea00bc00d8c4524c91286620825087ab00f406d8131091a34ac21892ea8303060403642bb84be2cbc0c0c0050489042623c84731a6213dc69540f583de346a050c18101420b1469940a18302028415b8d228143028468f8d25020e0424016831f0b9a0952050c25f01b20aec69884710142041468c8077094242c4857874520e20f5469485c1264603d21eac0a1020a346403b84a1030203240848107005e30841ea83e920250f5689e911b0b7600f475942bb8fb6036405081051a3201dc25090b1098234a452683d48143060406480b5020a34642508021004e02840da81ad1a62346c8018de7058234cc6918d1f04be13046948a4d1dd506060828d190c6234a40c081b5154106060138021018a1d9406581811a36312429a8d331836348c23282bb019a181c68f81051a3201dc2e48b82830314d469987db030117263188d290eca041468c8077020e128401785bb07ce12d480d83e91c7e34bc6988d27081634b20c0c1051a3206b403b84a1004e00840628765019603343a387ed0c6234a4083802f030216ec1f3901b07d234c44348d2c8303181c68f81051a3201dc2508027004203143b280cb019a45243b186311a52172469582bb0212041c075802f184230e4690817b09e210bc30581808c6314d469982bb004e00840628765019603343038d1f020a346403b84a10b8211bc3188d1b035a489c9924631819a309c62445c98a6a34cc2358027004203143b280cb019a041468c8077020e128407585c91a52406c3188d308b9314d469986071a3e170438e4535820a04240838c210b9214d485b86888a6b14d43b280c5020a041c2e48ccf1a560aec01380210196033468c84a101d60c9c1b18365205a348c16b87990ebe3d7c2618d30999f18241a345c98a6a1d940848107184217248fa471d8576009c01080c50eca032c06686071a3e041468c84a101d6119c38e8d31199e06b468d8c4907e61c32667ca4d1d011c7603b8631836a45243b18f5e8a6b009c01080c50eca032c06681051a3201dc0848107094200bc61086df0dde1bcc3448d31036a34ec695846909ee452440385348577009c01080c50eca032c06686071a3e041468c80770212041c250802f18420aec694901307d210042018d271a5a34bc01e825f1a4a348c18d83711bce2b9c68d81ad064a102c3928d31102a1bcc66742bb804e) (ReplayFast.packedGroup 6 0x345c0d78d1b189206dc69881b31a32042405880af004e308425c813102660f54693413380aa0e4401984bf201104c6007805f1a2e06bc68d8c49036e34c41fe8d1080e3003c02f8d17035e346c62481b71a62033403883f307fa3444694412f825a348c02f93751a2d04b60848125024f017c68b800f01ce346c0d780cd26e5042602f8d17001e033412f825d1a4634740738d2d1a36051c0d78125102a1c9408480032101049603c8077186d042600780cd178601ac69383f30b6e01548c28d28818b07ec00780b504a1030609390791d49017e0078027018a017c0738d1b018204246cc40c18182042618d8d2481eb157c29940c180be030468f86ed0d5e03d2060c00f00be039c68d81091a52130469881b11a5a118c25a8d2f0aca0ff470880c1019a049409783df13c22bcc484812c825f282c58f8931025b08e440a4125801e017c0738d1b1a5a042469484b51a5e15942608e111a62030406685bb0bfe34ac18a823b0486274a084c0c12126017c69683f31c6e33f207ac0c12126003c02f8d2d016a308437685bb25ea12f46948dbd2241030602f8c210182347c37686af01ea34bc255905921ae030468540f5801e017c0608d1f0dda1abc39280e71a3634b406680b1015e009c61083fd02a618c45e18d1d1a4e41940fd83231a0903063f18725001e017c0738d1b1a5a0334060825d1a3a349407a8d2f07fa054c1928bc3006a349c70385b71a4246141568d2908c21e6c72740f5801e017c0738d1b1a5a12d42588d291a620fcc43440c1801e017c0738d1b1a5a033407a8d2f096a12c46948d3107e611840d88071018204fc25b8d2481eb0ff40a9807080bf03d469484b51a5e017c1fe8d2c80bf03d469484c11a6212d46978d2300be347c00780cd08761f9c69684630ab6124207ac0f50e4a424c7488d2300be347c154800f04be42540138d2d01d211841e98013048a0c1c8b58d2481eb348c02f8d1f04be003c0668027018a03d409e813f14e201c207acd2300be347c12f800f019a02c4057802718420c1c35980f51a6212ec2588d2f07ea18c403680711a3a00f409990091a0a349a07ac2a904be003c23680c10362346c62483f308160aec00391f30efd030600780cd1a5a0fcc060405f804e031402f8c8d027903068d080010815017e00780b5184204dc02f8d29097a131497a405f826e04fc691800f019a02d402f87251d4a315a02fc137027e348c00780cd016a424c6928a551cf6347475282590b760f5c23785d31a65003e02f80d9025e34a4098800f018211e40968d30818334b40978d2900ba017c07a8d1f04be03640628c291a4204242dd90ab212a1c9406084b51a5e181c8d140c180be03d468f825f1a5a03140978d2900ba30a469081090b7642ac84a872502d6349c1ef800f1a2e06cc0db8d191a6201fc25c84ad01960a040604109801e34b40978d2900be03d468f825f01b2042468b81b71a6212b46978d3f07fa01c471f8124821334b4098812f1a5203d468f805f096a13046978d3107fa156c21d87e71969003e0e08d21026204bc694805d00be03d468f82a901b2031400790b100f634ac2398c28801f0704690812f1a5201740628c290ef2017c06c813101ea347c154812f1a5211cc695807b0e7e1d7c12f84791a6238743cb82d706ca03240e08d21018a07dc36f8363060e0d0c1228d19001e04240bd41f780be03d468f82a901b204c40978d2908e634ac03d8747107a202c12f8d2d08f634cc7f3827f08f234c406481c11a42308470c862d1a5e17d425484b3041107066968131025e34a402f80f51a3e0aa412f80d900f207dc61c8e4b216216ec3c590bb02d6349c1c881c124fa4c0469593151a65070602f80f51a3e097c69690bb02d6349c0978d2907d20ffc21d416b807a0fe46654133804e031409f813d062e3492098cd2d188634c40978d2900ba119422f8d330c9234aa091c307004e031409f81231ac104be69683cd00be03d468f82a904be03640628c2d02660fcc2308d33025e348404082bf0196016468b813110fa4682097c0f51a3e017c12f82a908c203641f9870d0b7630b469983cd026607dc162812f0262345c8f0807f1a3206d469886f3096247d421d85f50f1209b2098cc21036606bc68c8d1b0ca622b2097c0f51a3e01e423083f300be0aa412f80d9234103d616080f51a5904b60988d2481eb017c07a8d29025a16ec2e98d33055604bc0b582611a2905ae06c840b006a001c01e803b109a349c68e87cf0b6e07ec3ce910f045904be392909318fd04b607a8d2900be0314129820525b503d62ec812d0bb2031423d92da80bf348c02f80f51a3e176437640f59a5a348c02f805d018a070407a846508be34cc69582b90106032a07acd2319fa348c0e0805f00ba031407a870b1a5503d6691816b01ea34841568d2d01b604bc0e080f51a4207dc6928d2300be01740b580c501520adc1b880cb0caa0b9c0418d3304fe34ac2fc878c838303d469082ad1a4a34b406d8d2300be05ac22e847908e611ec6988d2b1a6604bc098cb87036e345a097c5f900f245f207ac0f51a4a097468e8d2306e214ba07acd2d01b6348c02f805d02d60314692812f227e03d422e847908e611ec68e8d311a5634cc0f9807b26120ac48388131046504be6928d2d01b6348c02f805d02d603146908079055a)) (q (ReplayFast.packedGroup 6 0x1a0c30a4baf8d0618325c3c079054e42c245bc8b7170745046d64b7f84ea2412121c61f059a085c1214a5394a62ebc3108a7494a7187c30e8a52963f1a7c295903c8abb15741b548218d1e2082579c6ad07221abc1f34acf8c3a12823acc61d0eb12b263db903e954311dc2134a9f855203847f0825f268d29c61b590dd21990a761298e5d056a0a7252ad1ef0241282e505876a949b1ad419a4a3180aa3802505c755230d27860678f6493a7172c71f49119796185c5e749098c6a1f02357c54f190d03460d680d085031abc1404375807a0dd247dc1af220d03e606f80f8919b13a460b48bf88ca28c2407c02d101d07762d281dc8423169410848b788ce4a2245ac433109122b62308f78911f43cc8144887819e3a8243ec2e10535203601b880c90cf1ab47e3485f80ea3a7242ac07d1f25211623a8b36907b1bfc69a482987324c1a407c01b159d112e30b844a8fb74c3454f47918c3e1e423e7c61715911f1e28f92448f6b17d41de479b80a24112068c0d103a91e5e14190408f1b013c1c9844f07891dfe15f8609246905260a48f848ef319fc71843e5911e0fd41f247658a420eec229475f8e0a4fca160c2c104ad1d6634687f1218a207433192cc8e8b440c15147438f5a0c2a39ec4031be51ca62a691ec8e3b0b8488181d88e33023c074470da18a1adc33492d88e173994a0690ea8ddb4cd481e46e98e12173a364c68d2639194e347858b0c3a4034966464f8b164b32324c705236918e638285210b0918c61e083c7009e4002303c68f16dd17fe34986a71e4a1a222fcc5ed0081176e02983c68baf039c0f7420d84f608322e7c5230b111726232921a8ae30ca4160871c8ad33b840a38e3a8abb1ed418545498d3a4f1229fc6a3061514f610c84a08a67152479c452f90521112262c6910d9620d443393db0f6e15741b5448d88c21232021c04307623a3c04444a18d22211436a881f0f4e128225bc61f043e206c3d084a1976a16aa091c1230d063932240c32f09d21b2222ecfc10c2511361eb845a835311740d281871c4a06a42268dd31f3a138c99f446f835e0752226c44d0caa03a222ec51f0a463892226c6f303960b1423e9003185201fc8e481a521e6147c86144498ba638aa21dc64f0de90f7e34d90b887af014c6b283c687ab3fc4203437587f60dce6d290bd06490d9e0a78e8720ea31e2191c46911f50c5e205846111090aee0d2804b03450ae602890da855b187430c8c148503139c3a142598a5615a20bec53d02f9094620f91ca848f16840914245848a098412e8ede848b3b5412f8ed28487203c2d5423b84ea0a82119c61d0c2e2e72116c617089108263488fee840b18cc44342038c7246ea0fbc6691fc907ce04184751b5d070e73381431bd9070642a814b02a2366a0c0d0890c1d04ce03a82a705063f9a098ce69090104be9e38ab4825b402c9e3412784ea184a092c31d06ea1ba41b14123883e184a084d44317a103161628dde80e303740c0406f8db206a202fc1c317f1009e06f91e2801f1064906400b889e3952002c027060e01bc68f805f1a2e0014007800b20ca34746dd8dc68017002c03840278016003c074806f1a3e001402f8d17001e009c6908dbb1a3a07ec250402780de347c013805f1a2e002c68d8147001e033410183431a32425c01a803b1a3a0a4c11440aba39e0cca037c06f0009009e00280271a3e01be15482b10e79009e00280ab004d002e002800f01ce33ec6914005801e0014005806f1892118c2328d311a660d9c692406f80de01c6074800e80df00146188cfc801700140058d290152017c68b800f019a0c1c696846508be34cc695839900de039c68d814710be349c6e58bc280df0014183806f1a3e34b42318d31001634a4054805f1a2e003c0668d2304be1d642568d3e80df34b40058d2908c611946988d330bb614fa005c4611a5900160028d1f0016009e620805f1a2e003c06680b504ae419c68e82611a46039c2ec8d2d1a362ef4694400b800a347c02f8d17001604fc0a38d251a360c648c6400b801601c4392878500be345c0d98d19000a347c09281271a460d0c6908d1503ea173a005c0051a3e049402f8d17001e033484e80030076429468e8307018900160028d1d03e6003c066810900161c9484a8245004e1e140968d230b9e3484123805f1a2e04941a1920903663462013c0051a3a07cc084800b0e4a4254122800f019a048c09288148017001468e81f30076042402f8d17001e033405b8c2100d201b469f814707d2349468d8c4901ce05ac2058d231a4e34a409883911c7e12a42dd9013261e01bc00540058212017c68b800f0162009c09781471a363124099872502d6349c002877f20e21f440e0807900f634847e78d2a8383003c02f8d17028e346c6248d3f019a4bbc69884ad1a520fcc89b840a800b0424007805f1a2e04bc0a38d1b189204cc392816b1a4e01540028d2506e634fc09f8245060e4432002c16b1a4e003c05880af004e07c4002803308160e44694413380be345c0978109001e033484a8125102a048c0d9906d186d04be084800f019a04b4691813306ca1ca4084800f019a01a40388001025d04ce0968d230212017c68b800f024a04bc0d981b7035e34646988d1b189201c4392872f212a1fb40998d29185a34cc780830720da3332099c00f00be) (q (ReplayFast.packedGroup 6 0x5e00b8bb48373005c0dc4a89802e309a3cdc0170f35185600b861486db005c1b6445d802e11720f9c01703e5293600b92de8b37005c2cd4203802e080a4f3c0171b99031600b80c48ea3005c3a8412b802e04aa4d9c0171825222600b888883cf005c0f3493f802e4ba249cc0171f150d4e00b8352924b005c7144921802e279a181c0170605245600b8e509227005c5444723802e1c8a487c01713650bd600b82f4921b005c56b490b802e3112484c0172595241e00b913e91ff005c6ee48f1802e30a2472c0171aa1238e00b8de691b7005c88948d5802e4892469c0172475231600b90028dcf005c81640cb802e032a019c017006510be00b835d10ce1be47f6930d0a4a19ec33b86e706be032c048905508ae0e4c21783c711de0d0c62b48a78c6a09d406086f482e31be429d88a70c6a05c413a9239018219f437a4891802e074c8ef88910cea19dc0ee835f06ba0d5447780cb068640aa0e9c01703a52306270863c9173070491c45fb802e1bec2fd48a78c3e420a29dc61d0c2e2d920e9c53b164105c631a817103a619fc47783431c89226e37c86351136196a451c6350df203cc32d489b802e0b8c2f98eff1de610f423a905e912b18d486c48918df23fb404d8fc501e64e8473f922091173d044ef4779802e1be41aa88da8e3b17945b846fd85ce1b1607281a48183472c06088ee8d7716647798f331fe2109c0189416875b19fc1d68c37239917be34d93c48b03107c5a944eb802e39340c59253083e0d0c22e8611200602346f144998c160d1a209cb830825030e06186cb16ed12263438b5286f711f48b1432d8df22422122c0171842379401941d38a3614ec341867d0a1218140b841cf8d12070600b8fc081874c3406141718a764a6a061c6cf16d503062cf8e0c817f005c771924304e23082058c6cf1fd1017606c80c080b30ddc0e74025802e026c3ee82db05c6149494581a703723f1420c84750779005e646801680470fbc7aa4017802e229a010c61d15f9005e47f8017065a017424440179116005c09f83390692009200bc32d00461b6c36c8021002e02c409f811d1f92465c28f80bf1272235409f8059002e008408e81c109a600944728fd710a21e849e388c50bda1c72058c0b1111502fe01280c3017e0d442a98ccc816300940f0817080b73b5c793855f1e45008e011802506922392011c023004a0d3c49f402392720cb44928023004a078444586bb109e3f6402d86a10a4e40f202dc32d124a008c0e6802503c2222c26c86bb10b2204c93992511241008e01080170046016c08e83391f92222a02dc025065a122437e84e71f3a1b72011c32d004a008c1a884888047005c010811d060e00941b28059002e008c3839247045e016c44d86dd189a322c86f8c6480b70094383805b05c245a402e80b1048a1b7431181d3022e2252196c32d0a42137c52640b180b602c412e82611b9d0cb601281e90931074e02d80591b2a051c12f8c668163016c6e1825f1b8901761a7802589d60094872805c80c3146c92c405d80c2074c02e802509d602fc12f825d114610e41bd80b083a7074c196805d004a02fc02d8cc711223c546b3931883a70094030933f065a017402c935102a2052c12e8d9280c3008c03080170bde08ba058c0b100c217b493485210b0102c6030832d124a02c426c85f1127102c6478832d124a074405f8025016207bc02e805903a50186196805d004a018405f80b100b21de40f789071172074e0e988910d8a097476e48b9804a4d62451c32d00ba016c451814b1e3a09747a148a380b60164717825d1c711de629184eb004a49e419e46c5804a008439c432d865a00942f894488bdf17bc19646c1a12a1c9459745e988c20f4a2eec28922590cb6012833d09d5017602e88b90be2423202ec4eb0d6a0cf4012c05d004a0cb41ad8488865b299402ec0611146234c02e82191216177c2758025065e0184451890d11a6017410c890b042a23041ad89151632188c3128b7f121d0176275802511a60cbc9c080611146017402d832d0d62177c4858acb2862243c31985dc865b17cc090c35b00810096030877911c617a448988d300c2228c27586c50d821b1c030805d00b2009400b812119121334293832d0a823f7c48a8a35041e08649d7890a95fb1b3c57e44898912017402c84e71dce39d2526c5ed0b011de68ac84ea8bd32934275c5e9111613ac66788ff00ba016c02c84e71892043c46a8489099a1de4472869d26c1333e646893889d723fc2758cce82e301642738170999f01640f181708bd304fc47f80590042005c08e81c109be17a2666c05d00b601643bc926a8bbb16642ee4c8d8be223fa643d3550d06494a612c1e5184931fe13d834698af014c7ee46eba4b619ec34282f303961b74375923898a70d143444c4980b205ba621cf170d8e3c724e0c43510951c7e38f89c0837301fc0dc4c418dae0e0a61cc07500f6353261bc50508ea0eb218ac55f062930c622f84350916438c0454c2d80f201d403d8d6c984f1a24610c4a51841308e0f18523034530862518032983f11942484c17824e11dc91c4bf9809a08ba5fac5a104e6183a5e1c275053d2ef623b8d9c976b02047604a5580ee445a18ac45f01be0c548c14a2d94aa3ffa3cac7951396085c10c8a2c86db0bd41b64615817a108c286850f2006) (ReplayFast.packedGroup 6 0x1a7435c88510f42012454c8dd3022e480a024c69d0d72213c7ec88511062012455b85471f5a185c2c68d971fca2acc55f83a5041e20fc47e8527154a1ed46e9840d19d1012634e86b910b61eec42787a910a21e8436692030e3a051493d8f810a92151c7d69294802b136434e86b910b61eec42887a10d9a1a342d38ab51222249c2c68d971fca0bac901871d0a92012410988470222229428b80148d6f25ec2fbc2af09b21a744ec8a8d168e4864a088b48855f0abc58782af133217dc34e86b710a21e841578abb14be4f1c4fe471794224f1c53945f7855e17dc55d46599a4a2f5a2fbc5f70d3a1adc42d87bb10b2204c42887a1055e1c7432c94110bda2f3c5b990571725196634e86b710a21e841578bd706fa27f22fbc2af16990df610c93c0855f0abc1be89570bee258438b865912ed1c5e30d8ac086fb17dc157837d0cb31a54142437d86fa1af4428885b10361e843dd8659143616fc5198a8521d60534182465993aa268c7d789b886fb273453f837d15d917de2fb82af0d6a1c5c30c8afb0a4a196238bc6b5055e17dca0887170a26347432cd20b1a3117de15789cf16160df4540456f8a3e1c521bec58d0c2e08641be4445a00e0ef2157c56f28220aba19dce5b1c56196a157c56f0d2a0a1434e86b710b2204c2b786b5055e0cec1078715144a1494445433b855e1ad419d856f0bbe19644e282550e2a144c28f8a7d0d3a1adc42c881310ae20ac366888b273a18644f48b910b2208f422285f71e91222e552896d156a415c2f68a98855f1ad419d856f055e17b427785df1c8216dc4ec8f4d047a36ac59c42af8d6a0cec2b785df0cb2271412a87150a3e29f415746598d2a3fb432c87dc902308f454942af93b22d2c157823d1e911c562f68d188b87097c694457d9e06244c7e2456f8ade2adc2b785c30d3a1adc42d87bb109e3f6442887a10d6a15f40b6870518422f6c4578fad0be515f6366871d0e2a15f438dc5471a411c563668d1f0afb49ec9df456f8422170c133869d0d6e214440d861710621ad419d8b27153226f42b784df0e2915be34e86b710a220c42be896d0ac22ad434e86b710a2206c418857d18222164409885710560744408856f0a4e163492883bd0e362a9c9398ab10d5a1be42f386f516422aaa38dc3a50866222c77a808f037a07ba133c69d0d6e214440d85bf182220c430b87a10d9a4e749e182668e2f1b345f645c38b862d2238acfab1ba5170e2c686170d3a155e4ec915b151913d64d29085042e2872157cb3d081a2d12133c0492466163436692030426170c1c580f10e2e1c543c5871b09ea155c91582af04cd15462a8889a8afb185c2be858d17ba34fe10783a511f9307e28c85489827037c60940bfa55e02fa070c0e1183d1e5e067879683ef19840fb40f588c603d2699c0df1a651abe35686ae901f00bc4074c3980ee30e269dc0d5226124961f089248267034c09942598a2a096226ec0db09b9172615585c8936701f44d94803836a200a18bc3f3062d08b6366822c83ef1b440fb40278362009a07ac1b101e9323e1538c8e83cf137c0f34d358d224f8a699c4611cd52fa65f48a6090531a9c4144b278b1a30442df8b59074a083c55288fd8efa2c9c47e4be9947a135452c4ba7974e2fa2688c3ab131d1f6e3ed8d1116b5267626d899c8fc31f845e548e586be0d744724d3189be1ba2697c9f70a3227a2696c18724fd0a6614c928e9a572c2426c89749a530aa470f41c780a20682086c6830d0a071c0864d278aa2462a592c69d0d362c92601d3a91805349630e8b929a4706240e5850c8527236c14990d09a432e3c28b8bc09a3f31145e545a78b4e26522b0c56115693476584851915f5346e017849f175529ee53d8a5b0c362f5a1a9c35323e93466a0f80409a2f1e7c3d490229a2b2c1c28b8afa9a23145c5b54d0b89b62652682c51714ad33f672e8cfc8207040c75a4cfd84a60ad414d41819cba060267dcf7b077933c635a804099ab043c6244bb38c3a185c5d949e38c3a36a20f6c1ed13c5333e52089be999b02cc05b8552991b24540658b8191b61c62194c16702ba0ca25b0c35706b2032a29dcb610a762e02644c1471ccd2fe614d8bf9053d319e0798ade96c314ec30c8b6098933e849994c458a322e3a614c6cb20b5309e36586cd182930869a993f906d1166e24f859a9827050477d4bb58e0a14842c44b838c2e363258cc09b0a4a0692567c52b1c692a7638492a68dd307a43744a4f853e40245fc49a78d1e3b0a4b4c39b2025240e32a93aa914f085c9f343df85d60f7a412c6ad0df2229a2fec819104a17f244dc54f0195224610a8217153910de21b888b911610d42198d7691173e3c21f8d7a886f35f47d184371f2110ee356854f08751c769e09203041e043c94593d30fb9181e5278aba8bf7071c268442f850e269a0e9c86706a505c637c8b6f03a61a4c4ef8171153208647f680c312d22b3c5ad417182e2134c1ae89030a4617ea0e9cb6f16ea2a644458b6f0c3e185c51e889b16e505c637c81710d263fb40e9817116de181c061896916b618743f8881d13be2c6438e41d395aa05c63038b6f16ea2e0c4288171085e030c4b4907282e32dbc5ba8b8310a6240c303889112062d6c0b88afd03a62daa5c1cfd706b62bc25b2c693269d2c86311844496334a1c56bc2191531)))) (q (q (ReplayFast.packedGroup 6 0xe0a253c585094e1622549c32b153929ee53d8a7d00292a1635a85f8950318843644a7b8d6a164c2e685f90df229ea53ec6b5069e17e253dc6350c1a0e4c7074a73877a4ab24f0c63512091d2e3a589e094df08545124a69818e414a4cec99d16ed299630e861f145d27b630e861f135126c64d8862113d9297e5f08bdb1402399453147f3a4fa4c0430847798832032a378c28d0fe625f22fec5fd0b7d193637886f30ef1192e326864b0195294628c8a468533013414c4a4ba74e2ee2519c6a3047a36447324a0d842e23f2103c2551d06081c47747818f023dfa4e7c49d2711244e4898b74939b183c308859f084d102e01d840a89c715042718db892eb080c30747318e6225d21f0c3e11d312716019842508b9269633188fc8b8b162c2e243e18d060f824c9c61d0da9263e30e861f149525dea0086251b1e21ca4bacbb10c4229da4b0c6cb0d9e2ffa4abc68f1ff9251e86883628e1b19843864937830e147c25184250a1d19fe064938a874719fc33e83a28e87430c26746e38d421b8c3a18874924f249c30e861f148d244e4898bd8924f296c3108b8e92270eac5ca48fd8d1e4e4a2fdc6810d0e072c2fd48b3883a184a452c4750c21226e21192049117132c20184d08b9727dc29589f487170e2c50b45638b96158a42cc5990b372d9c2cd8032902746b46fa83ef1bf11e061fc83f31ef91d9601783c68e9f14941e044499d06112448244dd89ba2eb238ec05507891c6e7a6814b1c751c5e70d911b019e35f238ac43d120a17ca35bcf4707e63d2a32ccf3507e63cc22fbd17b04ba0fe479545a787820f922c1c3c109090b5e15482d68adf3c841f98f22846316dc11842d781b2097c034c2d7221201a2011c02307f20fcc7a9402380463d6229bc039006e00120ebc0d703ad13761fc83ef1ce1121624288b31bb50e2e4f8840d140d0abe791825d1e95084e46982ba8093098484e401580922c3c1098015055e1ad41c5434588c61372157c0150426099c00a804904260abc27181e31a2a144c29b87050b05084e10983450da601245858a811e82273a2a4cd3f18210d1615782138a92084a157c0490d9a2c2c54086170a7a273a109c0491a3a084c366804915f6186402493c50d364fa2109c0491a3a012410986cd0d6a1a343f888530d722fb434d80570bce2c32109c6170c322bfa024c2af2822084c024801515760abc175869d26ee043c35c88510f42214c0f193330e2e1a347d781dd14a229a4a1a8afc855f05b4109c0490d3a0abc35c885110b61e843dd82130e3a2aea109c049172600541a280490d6a084c1c5865884270d1400a80490d3a1ae442887a10426308c34e86b910a61a3457e818717890d162d3801500921a7435c88510f42084c42787a9157615bc17589470bbe302450683451c66303a2b7c5a7002a012434e86b910a21e84109884f1fb21ad449b83450ade2f949898bc48b4f01245c98049179e012432c85190d3a4f148a1930d14dd0e8628f818707410abe5a680498d6a01241dd82ae8a8f0ef424e8f12855f0054024854700920abc34e86b910b61eec42887a10e3a2adc30b86b910a220c440d858d1b2e34fc2df45498d6a0eea157c2af009200542a3c26702d90abe35a82af00920eee2928714855f012434e86b910a22d2440d93a51821099e27182ae8093099c02480150e0a1a7435c884f1fb2214c27181e30a4618f42c185270a6e20fc3468bc924f62bf45cb438b8d2a40d4532804084cf012435a85231a32012453280148093005409f804904ce1a7435c88530d6a1a345c6861915fa15bc5df4267802a04fc133804909aa0e2c2f68b5a87171b3430c8c1e80931b341c593a90a9215840248bca87171b3493d85490ac20124622426782da00541338fd710a21e84366869d0d6a17b468c80410a26431430c8aa5144a480c107810f20620d12133c6cd24f615242b082671a3d0d16433835f06ba0cdc11382250d2a236c48a80cb0606023c2ca93bb03420d1414f4337a062236c89280ca855f078c5da414581b601aa00ac015161e00540a2899884271e0455d4145855e136400a84d3169a2f3c2918ad1039a49a200ac145002a25d20a2c2af09b600546958af1028a3eb4589814f0bc62c320a7c6250f61051600a82af1a563eb45898b0b0c2e1b245858a811596273a00ac01502da50440a28995009225b20a2c2af002a134c35a816d0a46053c0a2863d0081051615780150d3a1ae44278fd902da148c0a782130c361b349e285230d3a1ae442787a910a21e8415784d30a8e18f40a283bb0eca40642034145866e4a5490181451f01084e2698bfd0c7a298c9a986250bc629720a7c2af0d3a00542fb8a7b02da1b349e2821307160abc34e86b910b61eec42887a103ba2adc1b5814f24050e2e38d8faf066f2a9428b85471565084e7018a5b03ba151c088cd05148d012634e86b910a21e849018a2505d6044200ac01512da1adc00a869d0d7221443d0920305d64f0408889950d2a374c0244111808a1ae442888310d9a1a342c692331b2e084c42380f107161d3c63c404992da1a7435c885b0f7621443d086cd0e3a263c30c85490a32264a00ac0150d2a0abc35b869d0d72214c42887a1109e1ea442d87bb1ba613643468ab524061c740a288a51f02186457e8bd3261a2efa00ac2af0d6e1ad419b801509b6) (q (ReplayFast.packedGroup 6 0x2b6453a4b699bc640046664b678daa50549e24b598d420c2c73e883e967308f49e382cd1f05230629188c0965309d41708aff90fa2f0c5fc8e5704720134100901f08ba305c57f9316964308e453745a98b522fe229bc3f30a6d196632c8a9d87fa3daa528c5eb0bf114de29b806a8e471c8c09e410b8d12402408589e6949b0aa412d8dfe948303f41cb879a86f70dec8428a91042a28e2516ca5b27de2ada303c59d0c0d28861088014931f08ac2f691a9131e05b45108a2d008216d468c86f90c6a0d3c306851f20c2109c32f8e7e945b0d0c4c7816d235237ec028804d0572068436c8a2d23d6196a516c6330be528861158525235234624c7c523235234641154759931e1d62506d261083927f60c3932f13db19ec1a3417d82fa34b2435c851109e1fe47ec8a9c81a7034c5c3448d88be10cc43543eb87d61232236d0a1212611b486984ec93c700f40358fe101ae3b92378c2cd0de1272e8188ad28ecb006c3b249c3a5da109a4a9c68f12a51dde0678d370eed26de7a3846d1e9d257e46a82a28b2f3eec1f983f91f6908962cb82250b710bde17b928092a71a444e1424b8d222ada0fdc1fb0495243634789e290b30e947ae483b8a2a27d23c3c21928611de604980e88e23333c5208217144516be2d789530432257a37dc59f1459172e5288a588b5f087c2d744f58d6a25741408ab8882b024420a445988322d82156c2ad03b90dee2d284f4848b09cc1224363893e00ca125d0891cb2196a106c01900560f1c22c41c98422005429281c901362f0c07982db23a23dc4589868524710726108801503921c148b98dd30cee1ccc44a867f06c6072c52641c984221ad400a85a5039217cc77984190df6149421e827b0c660c44573833f06860e3c48482bb0cb61b5c42c41c9841a084400a86fb0bce084400a82ad0392169411586b504220cd457382c1071e3b6c4db85cb10dd08362d286b50422005437d8311049617cc10880150df60c4412585810419092e2cc843d0c663bcc1bd8dc108322452106c5a504560844188801504960c0c48582c104191bf635a85a50be51bee29286f91cfe4d3c33b91eb11de0d741a186fc86f714941bd4639878e176c521458f8a4a025c8d945818a4a025c8cf44d983060d1a20ec53305590ede5a28515168d0ab62c0868305590dee1bd823709b10de63368ab4848b147c0c28244849710741db859f272d08de0c181190345084611b85250422092c1bc837725821f747f6834303fa0ae4907424b846e092c10845439d6a116a125c09b0a4a0694170834325810846108824b02d913666bc860f04f600ca1bdc11b1485072635a81c91f5e0d364b684d915690b96307860d1b821de2156c525083e4d5479c81871a460dea125c2370e0e409c74c82ad03b6079412542ad8e0e409c156809105ca03a2156c34d1d32092e48782030495084687981e9046e14942d28bb50c72134c15685430d7a084442845438df6150c37989ca855b026c0d49168842308440f486390396099c29390f303d21ad419c890d1e6627b211cc031240108de1a785a5141a1b941078237055a2afa11bc699219a1ec49b48851109e11c440d87a10f5216fc4fe8abb161e2884175878726d64f9c7f285b1061a08e411b804701da163c315883b126a1c42506c5a5141a4a7c59091690c6e243a590c27505bd28362d288e584561b92325c61f1419026613a823b0132024c459807d12164344472864b083218424d9c2751ab208ec459807d0132242c33f89b2962709d44a34b018a4e321a54ecf0b153a4b0a275c41f024e1a0c2754aff84ea305c94b890e95bb1be473f4a8185f208321d6c683075929b60b88b6894bf41246ac470d89aa1c323accba30c4229b2386c61d0eb20eac38649819a22260237dc6fb15b928ce2c58a32841b1684106451b8e0a146a459c59f11651aee31986ba93d7037c68742459582091230ac0b70c2926ce07289b28dcb0d3c37249cb8dce37da42bc64521b11b964e586e510ae29ec4f582ad94022e5c10c82ad17ca16347f2869d06922c4a4f5c6e514f62f6a372ca810dca215c52f82e10e0e43344278fd910a2206c5908d591c2a2bfca098a65173a3cdc4f54aff90362f3c79b89f6955333841308cae95031b9452f82e10e0e29ec5908bcb219a213c7ec8a65178129be0938c17084d288630b861d13de0df45804857957e1b9451090cd10a2206c42b82e113962aec5c186251572179c5528b59153129969e48f0a9397272c3724a5fa6d2149c5d44a2194f62ada4e5c2e11ab126960fb89a527891b961a486e493571ad42f946e594f626ac53d86e513962882372ca7b0dca299486688510f422ce486688510f42299452d8a8115511b963728a7b135728044fc89ab15c626f2510cadb165229bc53b46e58dca29ec5ed89cb94c63ebc55f46e594f64334428881b139628845718d31154a1b9454c4a21a19a21443d08b0b278e2ada4e5d0cd10a21e8452d8a5f1e8228824dbc9b7142a3ebc4e54aa995524f1c57f4b3994be1b22593c21704322882590d1610f8d2c3657a886894cb347c565856094bf187c532861d14bd0f7e10c83de94bf0df450f49ed90364da452f49b193da26c2576c42307792b0603f80830a19146e28d8e7694f717b453d835b19e12aae06a8c30953b188c6d043ad875a18322c2c32b03c2) (ReplayFast.packedGroup 6 0x3d141938f252012279a013c3991e8e3d3c0858f4b01ca038c79e8ee1004e3d2403d816b1ea20aac4f5416b9e920e340718ee101ca3cf47a58f4f0216188c18a816b1e890c56231803d091a10cc7d987e70fca0c5413087c30faa0a9c1d985fd116905ae7a4838d01c63b840d880e51e7a3d2c231810b019a05ac79d908f170d05ae0278f4901ca3d2c0b5840b052e37f2205cedb08163c320b5c38d1e96118c0858884804f038c77081b101ca3cf47a584630216033401387250e5e42ec84987ed170e05ac24580e11e760e142188bbd1ea1009e7a5846302160334013849082d7042c7a5846307a5009e0718ee11e96118c08587e70fc642bc0b58e3d004d05ae0728f3d1e9602dc65d82ab054e3d4479d860902d610a41c292ed109a1bbc2dd91f482d7039479e82a71e760aac7a8816b1e950e667a58f4f08c612f42b08f49073214cc6b180e51e7a0aac153828d1ea23cec3f38bbd217605ae049844f0efe3d1476d816a8a673d3c7a584630a661cec3f6828c8a673d3c25e85611e923d2c23185631e7a039c29945638732042c15582a7051a3d4479d87e7177a42ec218880d0592212a299c5611e92029c7a584630216033429987250e5e20043f687408a673b8401b810b0a6515867a58463021615843f387e521761f0c3ea85631e7a03940738d631dc200dc299c887064a14ca2b1c2ab054e3d440858f4b0a6a3d1401e843302d60e2445a83b304c217f22b0c10b1e96033424584351ac6039465a8f3c897b3d2c7a784630266358c071828d1dc23d2c08580cd097a054c299c56909eb12d47a644bd8fce1f8c85d8027000201aa146c10b1e96033424841339e963d3c231810b019a01d41468e3b036e04ca146cf4b1e9e118c08580cd016e02d4057828d1dc2306c79e8037076e3d241cc853314aa3a4c25e8a8b00d912f601b8f3d02163d2c06680af1db612f444387270e5e41ac3f684f5011112f60828cbb027e2b3435984b5097a3d343cd81511ba114ce0858f4b019a1f8c24584f581c210fc7a884c98a6a3d121dbc0371e7a3d2c231810b019a10d4555848b05061f8c79d8a5506863a4a146cf4f036201d47a5846302160334099c815015a1f8c278848b086210d4099410b9e96042c1fe8f4c82673fc47a4410b8d6e02dc08585d10519042e35b8f4b019a02dc65d83b71e9e112c7a28e3f0722274c2dd85630baa12d42548e3b036e042c79e80e71dc215a42af856d1ba2014c057890a821702bc0858d63009e242a085cf4b1ea20aac1638f4f036e119406680b7197601d497788090c5617d419f8f3b257204cc716810b1db5112e1fc8f4a876f12b435b439f87f60fd47a283798a6a3d1a1a6c4c11e8d0b663bf8f3a852312c42b4428d9e961adc1fc8e3f1e8909be7708569029a46246e8410984de09fc0b6839f021214cc14841098522144c1468307073e2d9408481c9283e1f82148c39f051a0c1c137827f0a262ff414887e1039249e40844291873e3c3c2fc428d851a0d341cf428d85224ffc08482d9076e0e7c218826f051a0de2148cf0f073d0a3610a86d3059a112c35c93cd0cce4f843d290cf0f26098c14682911c4600dc3bb444b859a0854369885110b61e3c3d08bf905210e7e1378d2f073e08542b0439f8ac209bc16c8b3b1a5e3854369839f1a3a0bcc0c3834704ca1bc21cfc26f05b22cec69782cd1e7d0b661cf82d9069b09bc13f8bfc85b34ffc28982d923ce042216cc37904de0854512834924b909be264826f0212112c1dd85b10fc109be0c385130896172c1a68b19184a13d430382d904de4b02303c1f31f8913d6289924a89930d3428991e688970d341cfc51324f213241a482111a3a347c53d820f144a15821a6c92b0b960d342648e1508960d6c5a193690a4e490c1cf858688970d3470a892b0992172c2898015083b061c45c434d92560d342e58b4f17fe29c21a6c41d1256172c538809b0776144c0e4929f069a112c10787dd09ea16c6369885888971b4c2ce844b0cd90d36369834d06f23d0441d434d87764a7c04d8513069a083c3ee84f588ae105c53c88da869b1b4c2ce93e709ea0d32225c6bd1fc616c220ec92b0b9629c430381c916222d3c0848a71083a061c9388abd181a2c64087844b039a480c10787a10fba1edc77646079256172c538860717fe2d3a303c92b0b96181c538485986f23d049ff460785e6181c13a809b0a26216410787dd05c6115c1de81cb08ea23c242cc6d30b3a2ad2303c6d30efa0d1c10781870b3a0de22d8c6d30b62216430344f5893a04dc27a4a7187762d245ec8c0907761f840c3835b16322f6c0e68a7098130eec5ec87e1083a00525ffcabd099204240c392711632043c0e6836b0f6e1e84182821913fd172e8738bfd0b95178e2f1804097fb10740b64b3b96762d1a122c2a3053602541224bf9a7c20c1417687bb21d6053407d4be582861d2a1ddc5eb077522e637592508b1f395c8e8858f11712f76342833f11dd0776138827b03b90e7e1cf8ee2938b09bc14f45818b0215f20c5c18b13892efe34a887e97731b2c7f74bb58b6e0f022d3c5a702e12eb62f5817096631a8c34f8b30974717ac1e04b9d8072449a5bbc5071c192b663638e7284971a3c1254a7580f247120d4c8c500fa06a2401c0ef09ee200a515c1e5019526d64da8a7515b24a645154a759426))) (q (ReplayFast.packedGroup 6 0x29e0b58ee101ce041c6b1828d1e9e0de40538133076e3d1c069c0d31e910de60668f4b02160a347a784630a62201c3f4849082d70a347a781b11e96157c0e681071ac603341bc81d50ad236947a684b502d63d1a1bcc28d1e9e3d2c0858b0c820f3d2c1468f4f08c6009c06680b301c63b842af834d020e06c4190813d0a6204fc405876f03a90d367a5828d1e9e038c770855f01ca3cf408580cd016e38ec2b4846f0ed61d9c3b790bb08da1fb44f18f4701c23d1471f85d11ea10b6601386850d021a1c65d828305b10a367a5828d1e8a0d347f08725212642844568f4709820f6471d434d827e009c1a68107064247521a6c28d1e8a3d2c1a68f47016e02cc05a856911aa358c21f83ea869b12b4260871a851b3d2c146846508c20de47a842d998a63cea146c0271e960a347a684ad09623d1c71d82d91a861d5c1a642d9827e009c0a18dd102023ad2146c02709a60a340a9871b02a23b84190907d1ba10a360138f4b051a3b842208e3b09823d1c6a1876d1d0e06b416c44419e960a3477083d90eb61fb470443d9869a009a146c027021602dc05980b511aa358c443872521420a3471d834da30e0b661a08e92851b009c190810703be4752134c3250e561db47b740a9895a12f47a340279e96009c16c8d6301523d141348cbb08ca118422f8f511e8e3d2425c84bf089e4b92134c2d91ac609a47a680e31dc2054c7a58565224e02a47a282d91ac6038c77080271e9602bc65d803900763744786828d1ea20d347a38f051c76130c25d8a40869b02a4264428d8006001c00082691e9a0b646b180e31dc2054c7a5856501ca3cf4013810b0556038446587e71c7642bc26083d31e8d02a61348f4d05b2358c0718ee102a63d2c2b280e51e7a009c08584b313c61cac397876d0fda03847a8828d0152075c1b286f31b0e2b9a16cc2691e9a009c7a582d91e8a0f6438d8c5d06990f6616c8f45088202bc05b8027016a0f6477088ff1e7a09a47a6810b1e96221c3ba87250e5e09fc14382830f7a1fb47868f3b231e48d47a885f50c1222d47a442d9888202bc05b8027016a0f6477088ff1e7a042c22182d90ee9110e22080af016e009c05a83d91dc223fc1348f4d1e9632ec38d81511ba203f426184c109760e5c3cd840b1e8d110605780b7004e02d41ec8ee111fe3cf4293810b1e9632e421884350882110c21f8f491e8a0e4c72f8ebf0bea15847a884650556154c44387250fa618b4431862a8aa709a47a680af197604fc38d81511ba2014c2a980fd0381158621880271e9610d47a4843f1e8a0e4c72f85f5015e02dc05a83d91dc223fc79e83151e760a9c141826b0f0a34ec7d88eda8aa702cc057805301fa1c8a1ecc03704d23d34013810b1e96159419281530e4e1cac835876d01a23a4c2a98f4507b210c421a85608aa709a47a6803702160c943938533a0d6120c7a543d9819a0222134c5331ac63d2c1348f47004e042c05b80b3016a02bc2b68ee10aee23fc1ec840b07d63d1420285b10b6e3d240b8855309e222da1f5cf4b019a0fac3f390af1159102e79e8f0d081643b41e845b1872610142db940887b302bc05b8027016a09a47a385330ada3b8447f8d631e9610c421a843f1e923d141c985b121760f6420545b18862009c2998d631e9610d47a4843f1e8a0e4c5bb8e931cbe30dc05780b7016a09a47a3856d1dc223fc79e8461197612bc25886891c7618140d98f751ea115b625e8f4a8ac73a4c2b0cecb1e9114ce7a5802704d23d1c0718ee1097b12c47828e3a89673d1c08580cd007a01ac3928f4b064f424c4564269895a009e7a580b719763d3c013855b1e9a004c7a380f5880612cc2548968802702cc05a80b71e963d3c2af8ee111aa358c01b80e71e7a156c7a6810b01ea3d241348431087e004c7a28f5107260aac1938e1f1db60f662db8399880a1c72193cf4b087e3d1479e82d984fe0a1c1418f0d1e7601546fe426981ea3d2405980b5016e3d2c2af8ee111aa358c03a80e71e7a118c085826904fe0a1c1418f0d1e761dfc91a8f510bea0aac2e487cb0a5a466c3f54269816602d405b8f4b0abe3b8446a8d6308c6042c066911f109503d67a5855f1dc2039c79e80b3016a02dc46a8d6308c6042c1c680f51eee270207acf4b086a042c06680b504fe0a1c1418f0d1e7648d42fa8880804f3d2c7a7846302160e647a380271ac605ac77080e71e7a00dc0698f49086a0edc55582c91f65034e01b80e71e7a03d47a5846302160334009848b1f661f9476d906b109609fc14182d88027039c79e80751e96118c08580cd016e02cc0578cbb086210fc18a92e11e8a3cec1c992f9054e10a42fa80130f12428c3c590bb0e7e4bbc443840b036a38ec09f80551d260414391401385060a9c134929303e2004c78689e7211e034c0da81b71d26041471d4315886210fc5de83931e8905ae0d88f4b08c6042c06680b702d61f9c402848b086210d421f8f491e8a0f6497c416b839a042c7a590af2176221c09f8569029a374407e88ad1d6a3d1207acf5102d63cf40738ee102163d2c18a88690fce1f8c19388010c5203d2193c10b215e31ea18acee100ea3d2c08589ea82d701d47a584630216033405b80b319760b1c15580e10fce1f943f190bb20d6205452a840b036e3a4c1db8e3b006e221c7a48105011204fc218843f027a) (q (ReplayFast.packedGroup 6 0x3d2c00380a9020e38ec06b846108023d1a083c05301d703f407540d78152040c7a380d70366041a081c02f1e8a100400340d780ae3d347a5800707d2009c80b80d70e4a051206bd09321420f4c008812881533d2c77080a91e9e00bc7a280571e9a001c1f4802701fe358c0c98e93035a3a1c3b5875501ae040a07fc0df004e00dc44387270e5641ac3b6808912360344218856281af02a47a780571e9a3d2c01381931d2606b4743876d0982350c7a340a980ae3d347a580070152035c77040a9815238ec07e802f1e8a014c075c1550239035e1f48b0d1b4902a67a580571e9a001c1f48027036e02a485080d702523b84001837281530fa405440d7804e035a054c0db08c6156c89a402f80ae3d340548f4f005e0dd4770402f805e3d2a066d211230d02a60038057074a02a477083b51c763d2c01380cd1fc1035e850810a81530e9402b800701520ed471d40a9835e3d2c02b8f4d004e3a1c3b4906b0906358c0c98a0b1d25015e00384e71e96015c01380d71e8a3f84395876d1dc2037c7848d6303263a4c0d681d50abe02a47a740d79dc2035c0538e3a81af001c1ff8f051e8d015e7a5800707d200bc7a283ff1e96036c7a38027033206346b18e93006e221c39287270eba41ac044891b08623d2475a80a701d638ec0d9846d02f63b1c7a7402f804e066406b4007805e001c7a280271e96015c06bcf091ac5015e0cf9278805f00bc0038f45004e3fe477080d7007a03fc035872f0fda015c7a540ff800e112c7a24057815221a47a7402f9e9a3b240038f4507f600bc0b8892f021e03fc02b895d05d6345c90140ff9d923d3450783da805f3b247a6895d021e001c7648f451e9a0fec65e802f01fe2fa430d804102c6173431a898f0e29058e4b58b8481ff001c7a28f4d07f63b241ed827f004e34644328e131ac503360c6872523623a4a017c3db021240e451482e91faa015a003c16b1e8e001c017816302b23b840fe8e3a805f03fc75a400782d63d1c0138f4d07ea00bc2188f4b08c207fc06d8ee1000e1f440664007886205ac7a380271b5a0f4c7a4800724ee01ac8ed8d6283ff11841fa8d330fce42bc85d83d3000e0c92017c16b1e8e0fd40138ae107263d240178dad1ac61f340cc81930eda3b8474981ad1d0e3d2a07fc16b1e8e009c07e80ff1c763a4c8c38757004e350c7a541fd9e0a3d2a0e7d2b9131105ae029917507220eec1e14133804e350c78287571dc2042e8c38107831a3a4a081d1871c7504067f084330712224c39340d3850e1d2a066c72f110e06646b1402f87ea0e342338885110d009e7a5802f004e3b8409f8013197606646e881431c7606ec066919503dd033601780271dc206646e881511e9a067465d9192805f009c770802f027e32ec02c402f827e034c7a681511ba235940138ee1027e00bc7a280d31e9a05446e8871b20fa1acc02980fd07fa358c01b80cd08023d1c4418f4901060bd408180831e8e014c65d84c70f36073c20584311cbd033606685da81a7034c71d8101096a1ada080cd63006e3cf40808f0d1db6457c8768cca820300bc7a281011e920e4c02a84050b6e08ac1e28c9b258104066b18037086a117c04540d3805e3d140138ee1028637440c68e930366358c01b840501a63d1c35b8461019a0f04218808a81a73cf403a853514623d447868edb1559033679e8d630b6e3c3476d82a3085d029e07e8eb48117035488f8088805f0fe40138ee1027e32ec02c8f3d1ac600bc21f87350fae1f9c42583d1117e09fc1418f0d1ea23cec0fe877f057e09f47a485f5109100be79e843f00ea04fc85790bb101a3b6c0458dd100a204746e8802f01fa03fc71d871b1d2606cc2e48f510e7a22b47a3408b82a2050c7a68e3b115a12d47a34087864e1efa021c43f0085009e0e681530ad23d3425a81cd02a63d34148814d1ba215a407e813f004e50146b14027936e3d1c07e8eb5004e3d148de85330f91009e07e8eb5096a4af2009c0871ac6039479e828d1e9e004c7708f4b0abe118c085802716f61dba013c0871ac60d341468f4f00263b840d88f4b0abe009c06680b303aa04fc190826e810f0a347a780131dc23d2c2af846302160334043848b0fca41ac7e540879e9610fc7a280871e9602dc218843525f23d22009c28d1e9e02dc05980b511aa039c6b18f3d014e3744009876101160b6474981b5228d022e0098735016602d405b88d51ac600dc0438f4b019a47ec4e0808b1e8a3d2421892f88027029c6e880b3016a02dc46a8d63051a3d3c08590af2176221c0a181511c763d3425a8f47002636b406940a7816602d405b88d51ac600dc1468f4f004e1a04343810b1e9602bc65d8101031a3a4c0da80a7020e07fc3cd8385045e08a42d285b704fe3d1421f91fb1d1e0eca083c0b3016a02dc46a8d6300ea00dc0738f3d1e960a347a784630216033476d8f0d101a1c5c143872705560a9c8358f511e76270404583151e91029e0738f3d016602d405b88d51ac6042c7a5805100a63b6c7868f45101a0a1c87691fa810f13c47a5828d1e9e118c08580cd020e358c0b58ee101ce3cf4053855b00263d347a38133096a38ec0438ecf06f23a4a043c03700ea1d843b190bb0e6e452440682c9010d0de60738f3d02160b640c6886502863742099c28d00263d1c7a78f4b0ab63d340db84b51c75) (ReplayFast.packedGroup 6 0x4634d8b30800f001c7a2805308020042003c01107d2001c6e88039005e3d2401381011e9500460088f45089600447a2802f1e92004c2198f4a8027009c00380111ba23d140178f4900263d3c1c48039007e3b841d887bf0f8a1ef43978323110e0334749401380223d140298007004e1304256816f12ca3d32008c0071ba2014c01f8ee1005e3d2401380130a6a3d442358f4b01b6004425684b51e9e38ec06280ed036e1d4c3aa887114ea41ac15282ab1e763cf41bb82e704fe0a544e08d628023015c0088f4b005e3d2402983911e9a0ff402c8f4f0ab6035c5af40599e963d341fe805700a60e440178f49000e009c260816f01ae25fa02bcf4b01b600bc7a480530a6a3d442358391000e374401c803f1dc2009c009843100ae3d341fe806b0e5e1fb445f848b1e7a156c7a781bf098211e48f7816f120e48340e740579e9600bc7a480071ba2014c01f8ee1004e004c25684b51e9e38ec07681b710e20a941558f3d06ee3f1417340118022001c2aa802f1e92014c29a8f5108d600fc7708dd11976465c0c785791d26200c7a740538d6e3d2c06d802f1e923d1c6d687d10e5e001c6e880272221010e23e86f323e900fe013803f03623d2c06f855f03aa1dac02b8f4b00a63d1402c8043005e3d241c880d680b300fc7a5855f01be00bc7a484690362009c2478af503a9015e7a386b7005e3d241c690af0bd23d2a029c03f1e96157c0178f49004e033a021c03f1e96157c06f802f1e9211a40038dd107d2010c7a28047071210cc24587e70f860ec2021c0531e8e0fa401f8f4b0abe06c40038dd107fe010c7a6405387d200fc7a581b1005e3d24013838d00a63d142028f4d0bd21f343b68e8680a700bc7a4838d007e3d2c2af80df08d210cc24587e7215e17a2021c03904d100fe0178f49000e37447a7803f1e9a010c233846b1e8e3d440298039064a1c9485084c101fd014e1cf8f4c808700fc7a680071ba2009c7a58565173900fe7a784ad0d6e3d3c2568f47005e3d240038dd1096236b401f8e3a802300446b1403fa02a3782017cf4b00863d14013802f0e4a3f82017c0431e8a00fc84990a1115a00bc7a34043807e022402c8d62807f00fc0218f4e807f015c02985010a0a00fc0088d63000e374400980471e8a113c72a8e5f124a1baa02bc0071ba200fc74980ef004e1d3402984f1000e374401f8e9301de05e2029c475007e3a4c0088d631e9a001c6e8802700264bec7a2804700ae3b840f98053203210ac7a38f4b0862021c1f6405781de1d348b740538bea001c6e880111ac611d497d8f45008e00fc74980ef0106009c00982a504f23cec08a87490f0a015c13581f103ea09fc4628f0d120a410a01fcf4b1e9a00446b1803f1e9e11d428392fb1e8a001c6e8804700a638ec0c78ee10aca304a02bc5f5054a09e41368f3a80a700fc7a784750022358c0418007002604140c78b611f0d00fe7a580111ac63d34013855b031e3b840d880df03aa1dbc3f680531e8a00fc434405381be156c01381b103aa1dbc3f683f710d1010e7a680071ba200e401382211e9500fe1f880531e8d00be25680c51e9d00467a580d5000e374401f802701c23d340178f4507ee120c021873500222512017c0e11e9a3d2c0038dd1007e00bc7a4843508be0ff4045402f81c23d347a580071ba200fc013802f04423d3a017c0d100a603847a68f4b005e3b842b280a8805f034402983910106001c6e8803f004e221c01784311fe22ddc27880571d2503460708f4d1e9603540038dd1007e02140138f4707e211840458431086a3d24041839301a23b840758b771d7e3a4c27880570a6d03ae7a58f4708c23d340138f4f0ab6449a068c461000e374401f83f1011610d47a4843101aa009c2b280f90fd21db40ea80d103623a4c5bb8f4e81c33d2c0038dd1007e009c7848f4501c200bc21a80591e9103867a580271e123d1406a86b700a612b47a48f4f12361cd43aa80c5800e374401384b501d5022693b804f089e0e4c2f683c880b310140038dd1004e016402984ad096a3d3c71d81b711421d5c395888680b33d2c06a86b71e8e11840038dd1007e0e4c0138d4300d61d8c392872f21261fb41e98011011238ec2588f4f018a3b8402c8e93036a05da062c55f015101661c98f470d6e035401380071ba200fc035872f0fda1184392909307a600440448e3b09623d3c255808300260574566805908ee031202ccf4708c23d4401380071ba200fc06a806b0e5e1fb485d8cbb00b246e479e85b301c23dd40b8852d131902260138d430eae11848c384ed1d263d3c8978b7680a7040c7a7808907d249f40298106819b063c6b1405388e610c42278f4b1ac6035423180cd00a638ea066c075000e3744013801301da06dc84088a1054a1d4c0dc906b1b3e3b82044c3e9000e374401c80271d26042c218844f1e96014c6b180d51c760334044410ba4fa041e2ef83c0820712b47a683fd1e95015e0038dd101de1c94393875d20d605ec00981b51e9e11d448488e300ad03fe6f08e3a81d736cc71d40d7886210d41e1804f1ac5033e7f091150919001e65d8dd3000d02a60678027110e03fc395856b1e9d015e79d87971e79014e7a583fd09ea1ada017c887019e476a003cf4b00ae3d340178f4500a6001c2b28ee101d638ec7a5810302663d1a003c02f1e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x28f4097820516e10b9e084870c85b30b64173812f0bce0ba2097c61d04222884164868d279a214c0978a6300a62bf45e442e985d20b9c16c8be10212022430e84c515710ba616c821116a2084434c82e70c3a179c5a5858b0422155a173c08905b2072416485e705ce2c145db93cd10a21e84558837d13e50b9e10881c9148e28849b4852b00a62e2a16cc1c914420b64172c32d10490b660e482c905b2287c5178a25043226a216cc5e701120b2452e861d05b21b3c9868a5685b314642f742c982120b2430f8faf0d922afa164cfaf02120b24546861f05b21af45f686cd1576216c3dd904915b90b6616c885102122cb4367930d15650b6604485a509aa05c49e68ac485930d4410842a784f208ba152ca4f053509a6433826885234404151428d917a03144754283866a2f7c21b89f1018a2c0a13cc0310b4209e2100c22f040209e6139826a84df00cc4858f7284db0d6c528426b8c1e2a84309426991b60a8a12dc03b062d094636c82b8848f162c325423187ba37641b184cc80373c3c2f885e5003649e209ec2eb0d461ea43d98d35061e171c24a811f1fb5006e1189343003637cc1b88df680371a4c1238285069e223c11886a726861c0c09e802d0036060c49f8371216e196a09ec5230a3e1a9c9a18331208e2eac34182510c1a3ba409e874284a31a9c5d586870d0617fc4228a68848f223c291851f04621a9c2f593430662411c349834f165208d47748247027a133c8619168848f00b400d85a3127d08d66f9916884631a9c2f593430662411c349849f1a3608e41ce839b04620a1419f887c846349f434990b2845b395c39c42298d2648a40778e888443300c9d4861d174908560a6802683ff248406582b70cb5034e13080d283fb1abc1f141f98d8e04120fac6f705b6190c32d41d585d628d499c825b16b1037e0c380de839f16fc55d41058a4618f2030c105039e2dbc02081d5020a0cf44c5895912f2073c5b78061131227842ef8e5d130e001c34d825f0a5107560ea8105039e2dbc1a8804083ab256408281cf16de01844c489710672177c22480c5130d041608281cf83aa073c4c580c312da07d44b1861f125612820fac1d5039e262c37f869300c2262406182050dba261c289858b1e1e25fc30e88fc839f073c0eac1d512d9073e2d28171131a4334428881b0f4225b4571896303f20bfc4bf866f274a16b2082c5eb16dd018603081cf03ea05c44c6862503f901860308985039e1bfc34986dd0a2607d40b8898d16de185c34780c3045a20d4430826510e64d4c4b882f3068e05d4370911d130501860e786ff0d261b7428981f516de17d403091df020a3ef20fec5e5130d07d62f581cf839e25b20eac21912b1073e4c581cf03aa030c0b88b6f131a07c630b83a683ab262c06185df130e1a6c9e28619077625fa0e7c5131a32262c5b78acb12b106e630e85190a79045608a8cfa836b166437d41b388ea2bb20d6ce9912e9003e323800e831708d42fb4049807601220c4c5450c9905ee02a823082f3138437441778d1a2d9a0b7d41116dd05ae01d86c11499058e13a867b1f9a2c4a0aecd45164505661a78a5082ab0424896414f85c615420a2c619106904ce30c90a8825f0424364412d85b62712094cfed0cee0b92091c7a106f90456075844482170d2410841079d06419c14d410593062624206897e81ff1a7c99b40f98cbe37ba077c57b0ae61922075c0ef0e0a03ac5fe40ef81d603bc07f80f88207286c4dc89a3043e2752080c795142a29dc10a8ada814f056405340278b5e009a07fc51d083e0f84091824704a2184c308818b03121a0c1018509011a2da207cc18713da0a12077c51d01de107c07580f90dba19ec9248277077a072c41c40f98a0e0ef2077c51d0dba19e45a940eb81d6026c6f140eb81d6105c28380830a3a0eec04d8b19037e236c3ee82b9220503ae28e8ac109d6151a070c51f1ee20d6c37c80f30f8e3c0432d40df89120d1a06dc20f0bf9035e14f80d586860692068c7650279033e31185fc818b08f400340a990ce236a045c095053d022604480a91795022604580c506b601645b685e5179a1bfc349810917a61b2c3298088819b3f4c72d829a818b01642f280a917962c244fb80c50f561e841be8ab4818b2c2455a82eb179a237c29f40a98bd60162045c5f100b327dc02c8bcb17a2015c0e48b8d0c3a3d0455a405997a20eec53d820f00ae022c584405780ae01645e78bd102121b2448885df029e2f3202ccbd106922d1c02c8a59125204241ad827517a6433436487b110b6188c3dd8b7f0c220da45e582c70c3a2f0c5c6809381261162044cfed1719016608489f701122f2c30f821700b226945e8405980b22d1c0548349161102a60448bcb13ee2ad410b861f278e1e9440f85e5250e2f32044c5eb00b22d1c1a485df0111022e5128ab4811327dc5e88b09179a022c9e6405980b22c240448bd10d3a27dc35c808b90a21e84097408993ee0b3402c8b0904fe17ac2f28bcb179a237c10b92bb26f5021e348812c80b301644fb835b17a61b2c55a82150212021c25085eb1795021e37f861f0c422f2c9e88b8c80b30d6c5e980590c3e2f2c2f686df008101665e881090d92015e1ad8bd280a7147c20e403fa50e208c3d382ff0cd61282017c3fd1e35009e4b3896f042a256a009c66b0acd) (ReplayFast.packedGroup 6 0x402588510d721a6c498809710ae01342f3817080bb00040258851013d0136000804d0096214435e84d50d6a015a026c04b10a200048ee804d0096214404388ec809b025c02e8001009621449e689310c8a1aac35a8365066a1664039807700ea1be477f835d087a1f0421d8d2706860cfc478827b0d76352c641808d0b35012e03c800100960d6c04f404b812e0294107804d1ab201741b280d700a6031c412805d058e012c31193371281035e04b805d06ca02644d940a58f42029446b93c111cd031e000869d11cd029603c87a100020d6c86686b927f6238204fd0cd128101ee0c181c080f3025c039809f009a245c2758079077624b203cc04d10b61eec49188d70ff21e84000807700f601e410782ff0b3a19c436984fe80f3025c52f805c809b0294026820f0f1e017403a8079118e0a2c16688a8814b1e3c02e8075125a231c95f88a8813f027c218878f012e00044968a7b041e02941dc88c6814b01d403c828e8097025c02e836504ea014c025409f90b61eec04b805d06ca01d403c809f00a63124463810f0f22235a04fc0010c3a214c3468afd1245025e04b8001126a48cc4198853219a029404f8940814b01ec03c81092049025e04b80a514a2253204bc0a50002031c4198853219a1ae44a8869b012d031e05280c7126224b400086b50bc5031e03d80790b22180c30089510c320eec48f40a5800201741b280a386b6005204fc0010d7a134c08240978bbe24c2043c0010d321ae4000405d91e60174000810b1259017e28083bc80bb29f4000404d80020eec53d404b8cfe2732006c68f1325002613a925b0a064a8c3084005904a1be44518fec800324ec06b8ad5223a248c00088d711ce001402f8b650112145436788c7122e188404388a8800b022402f88f3223a000400488e7000a2502004c8c911d2236417587731155001603b807b1e32432c9894001800a017c0b680090c161824063805f02da0024002860b01461a4c17986a925da4474025827b00e600cc0008a43138601bc07c400180ba0002002c0090002012c02f807b00ea00340028d7b065e01346ab805d832249e2026c07b00ea263c2f582151ab900360bc800180960024183809f014a01dc03d80011b6a30e475d8319063643f474b8e170cba3a32000c04b05e61aa488e869300ee01d400081a71a960684292832f1cda270a000c0a30d260bcc35492ed223a017c0b6800904f601cc019804b012e013c02688cd1fe21734a1986d900020c6c02e4001801a000403b8e8b1d72121475e92b1062e224446140a38096060c17b404b80be05b4004827b0096028c421832f1b821aa43498201021e01dc03d8193280a43dc7568e8d1cde09842c981e8814701dc03d80751d76064c6bd404b80be05b4004827b05e61aa4349807300ee01d4976860b1cde00cc02580a30686352a051c05f02da002413d80730d260bcc35492ed0c1639bc019811b21820bcc354911d1e1e017634992ed1fe2383436384ce80130bcc88e809f001201d403c834706b6065418d805d032606346168d391aa621146b981490d8e35c202ec05f223a05b402e90610456164c787826a80bb0bcc02f911d032a0c641a381830d5205b43498073150201740e0803325da184a02ec2f300be44740ca831b065e0d641a386a9060e05b43498009014601d403c8179000a34e46ad82e70bae35a40a1805c85cf30b403a800500f2290c6a989c3028211dc4828026832b0bcc1a3835b00f601d403c8f671ad621140c78f6d00f2065404441e980ea01e444c889d0f2222c20cac9e51ed1031e37f865b0e6643da02fcf0f05ce031c02f807500f630e493c8195032200146ab85f10012028c03d807509d217ac6c58d8907820d9c6c140c7a23a07a413a92d5018d07a602f911d05ce217c0bf82e9068207a4a1b867e85d301d403c832f1ad507a6349842b13862f0c35486a509f1017e88e82e70d260ba402f86a5286e50e44e182750682217a02fc2e903d24474173869300ea01e417a805f061e217c6b98341062a10ac4e18bc30d5213e218ac2e700ea01e47368d6f1aa6157c044430f868609d40d08e6d0855031e216842b018e20a217ac07700ea01e496a8d8504ea351a174c2e700ea01ec03c8d6d068630e20f4c2e703d2080661c819524f107a688e82e705d2031c23a81e904760ee4210805104010ba6215823b04f20ee490f42e782f20b9c047809b00e601dc03d807901c22094a1c8ea3052a0d7c3a842e782f244744a085eb125a0224491807700f63c6429587fd0ffe20bc43c9233126a20fc92d82f311cd07a6414842c82f3065c93c40d785ce05e417482e70a4607a438482e101ae023c96781a91bed0ba645d88cf05ce2efc4a785230e12085c03b80790dba08ac64f834318f90b9e04482e71276248c03d807705d23c641a7894085d31c0c34987fb0ffa20743ef82e9126217c44808fed122e193c2f5892c85d3006c17484e512010ba6381869300f601d47f68917090e111c1d585e112590b9e173851f069e01dc03d816d030e0d2c612924d127a32140e5847511110b9e49b8a0d030e147c039807700f601d403c8707249a1f1c6408c85185611d44878bbd01ca37da091c123011104be50f8053154d048e16c81c9025e2d6c57d84d51fae214457d8aa5024627a2097c2e705b2288416485a502e2)) (q (ReplayFast.packedGroup 6 0x3ac08a83bd25da1ab4422409785c6413a02dc3bb04da17ac0ac83350bbe033453d85ed0bd6177ca08805b000e057404b88bd00820a8c37c86551a4e09a204bc00717be08f457c8b03090e4d2202dc10d14f617b42f585df2822001c0ae80411a32408493b819d033e147c6bf80971f0e016c12e912b07163e8a086c5ed02f2177c2f58a7b17be089412a81590b72165419a828d0cfa01040478d19012a1be40cb819f0066043449086f50a9e07fa0bcc2250b9a16e42ca85df04aa29ec2f58159022a0a0a062d353107e11c417587bb0f4e1c841b4836b2782408c06e81b102f102fe36791c6812727640fa8b490bd600260048ae913b207d45a4818916962d3c19a801508920312004c35b03fa2d3c0048a5103f100260498b5101120804293852b168a081c10780091692089c05f4207812602245a882010a562d1429381fd169e23d4103820b16924de453d420b83122d445a681fd169e1a34365809302122d2c9e6939910a1081e122851f14f2226c46d420183fa2d3c9b48b5083fb27642f58b4903eb07f4004ca8d03122d2c0048ae927821e7c3d489d90d4640da004c1891696162c0048b4d0c2e07d49f28b4e83eb17c40fa40098d1e024c0848189169627640048a370c3e399440f8e9f06b62d42004c189169608045a786ff0d26162c0498089040e2cf430e85ab10323f64179835b0dba2d4434f8b1f00122d12103c2011e1e2d3a100c1891696162c34d804906fe213c59e8fd9012602240c48b4b06b603ac5a88b1f1689024e4ec94111692024c0fec2191519024e56a8b4f04022ba40248851103650445a48189169607f42c588f50b5616b42df861d074a2d3459e8ff7012647c2100cad5169e50445a4818916960f7c54641fda82207e456a8b4e83f32d2451b861f03122d2c45389d8831317945468b4f03f250445a488f513b208640fe8a3703122d448668851040a206c2df8b4c8313062477f41fd8bca2d3c0fc941116922a3457188af16a107e60fc835b0bbe2d2409185e5169d07e60fe8b4d0bca2d3c1028a37059207e20fecb51151a08042ef8b490b1a17940fe90bf169d080630b81f883fb08644ec41f98bbe2d220fac6ff09022ccc4bd806713b107a64088a7e83cb005414141e393c2164c0f1898f0b71078e6bf93b10c6a27842c987f50df21a543568e0f077e09ec49f41d38092214434688350d921b3c5e4419589aa0222024c19503a61ae434d90cd0091065635e81d3219a06544ce84d30e0a078c2e741d3832a504435e84d30d721a6c34b86610cc60d5410588af1f5a22542a084e302e21d7c68584db269626045d989a6832b0d6c35e86b90d36433435a892f0093179c5f04001800201220c8c001210d01c60008070815b0004056418d8002422a0c5c001059505e60008d3c82ef0004465414980024dd2082c00125dd03ee000908081eb00043a340e58002205206bc001216102ae0008fe6814700044364097a68205a44cd402f805e2b5c4ef402f805e148c382813f0dba0d2421c402f8dfa083c38285a5005e10f43198b35045500be09f85a502e200bc42890cd133a1af2017c81b0b7e2dca009c5a5012e08ac2f287110026281404b8013135a028c2c580d706b62742009c6df00f2004c2b786c70cb1004e0098097069e197c36f8079005e0fa437b8af307ce00c490b80ab0d8e062c78a40ab9fea12b448140a380260b1c04b86df00f21bdc5618a230c3e4a1c4118783137e3f445418067090225b2017c013058e0d3c04b86df00f20fa437b85a509a63fd42f2865504562b4c32f8adf275607fc47180e5153a2bcc1f3927d098203e41ce84550626183405180ab1046043c3c187a7060a2b0c4df8fd11505004e1a780970dbe01e42d28013151e288c1158711005e26fa009c0f50b160d3c04b8711020a187c94388230f4e0d6c0a4813f1d9a004c2b381f905d60bb41828b1515d6274412181b901f61c2a0a4c35b012e1c4407a81050c3e4a1c41187a70b4a08ac1a7833327863c5c57582cd13a1041604b8a5681f31bdc352869303f903d62f28ac3069e025c36f80790b4a2d54533821f04562814017c2cd005e310a06bc61f043e48749e040c783963bfa04bcb65012d02963638484812f025c06381f90149031e04b809f0451025e37b85a510ce4a7c0fa8097122a0d7c5c081fe812f169494f8867018e02cc1b081d3012d031e2d2929f0dee07fc46d808f01d207941ad8096814b3fd436f807907d216941e0886709d2138404b8ff50d26121417980f4814708cc94380a307562e6a051cd75250e2fda04fc6c70035025e559808913222c1c5a28ac90f420df44fa408d803620f2009c6d1002501e65e48079012e05c404f85f10bce0d3c1ad82070119027e5e48079012e05c42f88bf317f650947d68a070c2e042429e8ac6812f17b45d68b7c811b2f7c5038335018a2c6a03cc34f00f1021e52b82c9178101e603c83bb00f205c405186b50bce0d6c10381c9066a021a03cc079011a030c54d8171147e2d74a088a7b0c422de4107851902ed02362f6835b002a1ad42f3822b066a081c043871105b2328c6e94087962e2fbc0628a0280f3209405140778582031203ac31f093501ce2a688fe80bb3004504823d1639013662f814b188d012e29283bb25821df4079858e8003000402588510d721a6c49885df00ba) (q (ReplayFast.packedGroup 6 0x19d433c84c7080a04e46738ce519ae0e1c01e831704c2097c6519157000d04ae349807519d5048602e86d70cb605740ad80390256343427384b502be0482095c05d0dae196c0ae815b026e3e9409a824f007219d433c817d005e139c2638fab02ae04ac0f58c4082fb017436b865b02ba056c01c86750cf20fe40b88535098e057c08e417199f212d40b7415b8cea19e4639888b129200bc29a83f918d9055e6898463027e056c0ab8c9918be124488a911082df33cc1f98cf682c7017466f80a119b9057608f805d0dae196c34a86750d2619e44458949027b17442f9411380ba2aa201cc6750cf2134c01c811f099500e602e8113049e00e2089cc730226045c62d411381fa04f475a8112827b055c675411380ba1b6c34a86930e7250146758cad08b60a8c19e86e5136900e60ae83fd0072156c09e87e70fd242ec3b68113027e3f8476888872222058c0b7817102c2055c63141719896056c623416f8362075a0b1c69519ca328c61a822b0472026c619411387fa00bc269805d0cea19e426584c70272335c0898feb01fa1ce401e8111194504e6349807586360ce201cc05d07fa1b5c269865b0cea1a4c33c8ce318ee00e467784c70672045c03a830702723184664873902d632c201cc3fd005e179c0b18cef027e017467186d702ae0cac630833b00720b5c66441638d26058a0aec69306ca057463b816399de0c6c19a415d8dae1b6c269857f0ab6022209ec55b08c60ff424841298252098412f8c9c82530174650825d196d048608e802e8223098444640f380ba328406c8693165e01ac64e813f0296328c19c831f18c9030e01e803b194d0176061834900b9035609f8695029a051c623822d18c9030e02e837100ba1a54079822b0d26328c4da82111459017602e80f318ce1a4c19a86950456328c4da800509f1017663382b701e640cc061867900ba04dc14080d5005e1a541158307058e1a4c0888c8b192e26d41bd83fd000a43e408041118cf20174140802f0d2a08ac87b8111195a30bc63283fd07f223ec6578ca70ea605941e0906b189a10c46cf41118cf20174140802f20661dec569865f0d2a19d434989b5032a24e408d81651a1a13341fc917519f10356017869519d60fe41f98ce519ce0f041c8863881871a5411586db0d260cf421c8c9106f60354013405d80ba030c34980f30db61a541158439067a009c1bd838f01ce324406ac14702a607446358ced0e3e12c48fe40c381e61a5411580c306e2328a061c0f30186265c53540c381e61a54516405d8d2a1a4c2f9869501e6044411580d51f4a0b7406186db0d26139c0f6865500ba2f7c4da8c9d195a32cc657815d0b8215942ad8ca9191632c41ee88fe80bb1b6c0f6869501e608ac1088121025207845168695193a322c2b2805c82531a541158a2d195904861b88cec8223035406180f3058e044208ac115005d0476675811587e6339a088c6950d2608ac19a85f3000e33ac65184e7136a040c01d825d06f63eac00283452672040206ac0c301e61a5433a867b0d2619e409b8fd5065647ac15b838f21ee1dec2f9888b0db60d6c5c48ccc8187030c72e80c509be03cc33b86550c1e05b2062c6950d2617ca061c2b501e6095c129801d005a0c64089811d23d6389a030c8350daa21cc062402f93be2a6401786ff0d263fb401785eb16de0184061853d0c3a2d6a03dc68f0daa1e9c41a88730f561a7c2c5845126a6480c7c0912d177203c43148627028205da030c92b005d0106047809505e62d8492d807b182d00be5ba802f008201840b7868d01861694510804910a220d4094853a80c32a645ba80d500c22dba06ad411008303545b7812116ea00bc5b78115008103560178b750d1a030c510804910a604243f8861716e5027e0848834805f03545b7817116ea00bc1088123013e19e433d8163022205f451e80c315e22a645b5851717d5044610881c901862bbc51d8a970fb62faa030cacb13bd00be5ba80d5022200bc292820d147a012e13a804a805f2dd406a802f022201244278fd910a62dbc34680c3021228f43f8861d14da2d7c085820500a62d8c58f8b5c805f04445b7802f00c204a451e8dd30cee03cc5498d5900a62c82094cb6f005e099c0304111809221445b784b71531035607d8040817f1a449e1902f017d00363d3800c813f2dbc6e9812280f301dc00288c117b101de0028bd900f2024c03b835b06662c2c08489f9156e092c35684e90bca2f5411e8b3914b62d941728b8f17ae18643668591027a218203cc077000a027c5ec4077800a2f641ad85e5161627e403b8bd480e70be463f40058d5a1be41ad81150c6a1bd40e58ea706ba00140c3872901962b7428f80730d8900161a7835b022a0014356835d0df218d437a81cb1d4e044403c85251fda2b7409480910cee039c06a88ee80f30444091811501f61ab437c86350dea1aec5928078800b014c002417991b630143a840798d1a1ae403c885082230d6c0bc407990361b7c4938111106a1b3c3348bc100f24b345c5411185aa348425b811082f3225408ac34f002903ee02d81e280bf06dc07d405b8d2a016c2da83b914a23dc408a805f139e0d0428841158bd60ee4528835b00b6177c7208159066a00545ef828d077616dc1af886711b610ac3a8808f03c904360f489ba81d72a1c11e89c8819b) (ReplayFast.packedGroup 6 0x4934a038513008600d45f8404380062ca4926403d8006374a01dc0031fd900e600191de806f01ec03040358d921864524805b1731005e06e81b10155000e02e86d700ea000c00b84df0cb6101c162885503cd005e02e86d70cb600e40e5801700ea179c36d867908fa1bcc0218e2522c610947268bbd13d9005e00b80350e1e00e42838475038a01fc001807500ba1b5c20384df1b0a2b740ff905525a900d601c80170a0e11d402e86db0d2a00d415182910472395c21389e708b500d601c80170a0e11d403f80750cee1b5c01a8d8503ce1ccc910403580ea01747d68add02d9005e01c803d000601d41f4852700ba1b5c00b80370252030c32d824f0c4601b439787ed01a609fc01d80a10f3200d4654403b80ea013400b803d006e04a406183e900ba093c036872f0fda034c01c81c50dae196c15f847d0c46000c20388d504fe00f409480750072149c25884e712b200d406a8c8a806f1a541158677024e00e403a805d0dae196c2f38042802f013436d869500d600f409483a5009a099403a85e70072017436b865b0c4611f400b8069000a452a00bc05d0dae01d432d8623007a04a400183e90072149c00b8cdb198232a4154803b1c3e09fc01a401780ba00e40e2804d0dae196c00b824f006e02440274037807a04a403a83e901421e6401b803b185d028601e812900ea0fa402e8cdd198632ac61d82a900760a1c70f404f80ba01d456e85f50072071402686d70cb6005c202803d02520fa436d8695009e063c1e48589070a333427880a11a0e096c65540a188ce104a035c23921fa115c61940698d2a1a4c50b87cf1425013603a86770bce00e4309804300ba1b5c32d403d80ea00e4293805d0dae196c2f391570c460cec72e829b006a0c6465140358d2a1a4c4da80050145000e03a803900ba1b5c32d85e7080610040018cf91a1a00f401a8caf022602840798d08806b017467080750bce0fa434a86d7045607ec13f85c3198d000e03a805d0802100c36b865b00721a54001804d006a030c881811104550136001811700ea017420084030bce093c36b865b018a00e434a80690e4a4284035822b03f609fc074804d0222014488141118106026c04783d5138e152c101404d80ba01346288c5b153e313a035c00300ea017436b865b0bce00e403580f38086017436b865b0c4600e429386950d2618d4304829b136a028e6a0810080d7000c08b80750802031401c86db189a31940a5918718fa4bac0c9845a80d301d41f4805d0d2a01ac09f814b009a31a4116811101e5000e02e86d70cb6188c03a84010806179c12780c5007211e41f486db0d2a19dc3498453022a000c8ab8e5d0586028c061861305361f9c32890bb000a26d40794003822e017403a824f07d21a5403487e72176000c035806d027e013411681288007000c061411580ea00e429386db0d26042428d824d0cad028e03a805d0802179c36b865b007211e41f486950cee1a4c8ab8e5d0586184c09d829b25b642d400289b5195a18bc653406980ba01d412783e90d2a01a4115827f000603a4051807507d2017466f87d919b903a603a83e900ba03a2001c11700ba1a5401a8003007a440c66c8cf7197e33d46368c550332117c154814b02ee324a069c07507d2017406980e999b2170c65f40d380ba093c03a83e902c6028e2e18cc30fb23312034c05d00ea093c1f48693018604a40368725214201a40b180a30fb2034c6628c7302a623ec16b830722f233aa051c07507d204a4036872d0f3a1c948508c711956330c0a59187191e32141a18cd080d301d41f4805d018604a43458cd9183a33dc65f8ca719ea31b422f82a90b86052c05185dd00d1034e03a83e900ba093c094806d0e5e1fb434a869302c61f646628cad18e60aa42e1816b029601a413f8ad113690316260803880eb031403a802f07ea0ff468040c580ea00bc02e86d70cb614d482e40758072017434a80c508f2034c0748ce119f20f047df8391232213042188c3f0bb6502463a8c5f023a01d465740e9895a00e2069c0c5005e0fe401c84ad1a19031601780c501d200bc34a83c102dd031601780c501a603a61fc913a81a705bc01740c5818a340c02e8cdb0d2a1b6c10680390dae1a4c32d8d0101d213bc258813f18de034c22b8cff009e117c1e3803122aa33040a481af118a038c64a40d39a02017436b865b00721c3c08a900501a503a602e86d70cb61a5436d820d007215dc09080e919fd048601c85551a02017436b865b19b6036434a86db041a10c4204845f1ff618c43f283850faa103c20884f10bea105446240c58d2a1b6c106802f0072017436b83f31a1a03142bb865b192e04843188d0700620e142338135195a04ac0a384b118e504d634a82388257017466f824f086200e41308e210e4a1cb43de879d118a0b1420882d30ef217d413e8cd28243017401c80e98e1e034e07488c4818b1a5401783f31a1a10c401c805d0d2613bc258813f19be31cc0628d0707261c3ca048c3d01a632b2062c02f07e6017466f86d70cb604fc34a86db041a10242338457018a174c0908cc503560522090c03908fa18fc04880ca823b1764094406981b201a203ac28717c900e60ae803900ba1b5c32d869502b60484095807507d20fe40b887650a6a430408e40758d2600bc09a840300ea33b209ac02f00ba)))) (q (q (ReplayFast.packedGroup 6 0x1fc75582e102b22bfa006d16905c21c1c01c838312e60b14755800d016602dc646400d8bea179c01c82e10e0e0e0c1958159000a188c0d68d8f104e3aac1a986410022171400680ea80731c1c170862302b2001408e829f03b2099406d400d82b20134755804906920454021803900421b340ac8005001a0df2026c04d025d034e3c380d2800b00145ec40eb800a03aa0dcc005133506b60028bde835700144da419d800a44aa0ccc0051495065e0028912832b00144b04193800a294a0c2c005183105f60028b9e82d7001448e4145800a252a097c0051729049e0028aae824700145a0411b800a2a5208cc005157904560028b108227001450c410f800a2982085c00517cd035e0028ae481a700144f8409f800a277202bc00513ad012600289fe804300145f14015830a004a007c2f3018500160028a85002a01240c986b500420cd4115800f00ae0b0476d4049802a064c010801515be13e200ac021002a09d402482db05c20b8c4a3831100a6012c3428127035a01ae7f885fa809309d494e92c11ab2022c0a482a6804300f403580150042012442887f9013e012442d87bb00420d2402b8a5b12fa024a04fcf2d05e60d2402982750082496c0098359178605d40c188db0c6e2fd4308858108122e9c27e8bdb0a560222035ccf11356003e00785df0042179c035400f85e600540078275087a0052007c015013e166408986b10186125406b808901a6003c2cc8e99016a2d82069c0150a4218cc382865b094e034c81940d7802a166400980050092177c010886b17b5027e00a859902261ac40618495007a027c2ef80050026012400a859902fa1d644358730813f00542cc8113022a00542cc8a6e810f046c0d04015800a294401e80050042021c04f801500fe147c009923117b5027e002816d010e027c024884f1fb2035c4cf80130a3e061c931893c81af0084084804910a2309c3468c15028a2ec2043c16d010e027e026801505e6000a043c0050442008460390cd10a2309c346809e80af035c02b855502da042c5428086821703ec04340d780b6021e01089f880af00f404440218042021a01cc51301ae0422012c3a10225008601e86b50092214440d8021041e16fc0fb8123004a015c486800512322e5c5c992310292004a010c03d000a042401086c900723d045004039800a2afa010c123004a00140859031004200e430b861d09e209fc08c81f5021e04bc55d4119829227ba087c04910b61eec66a8e048073185c30e81491775008609180252062012442985a50d1a004c0be80210c2e048c0348b92804b048c0e4802505e600e4001402582d600940e4804910a2083c24983a51e06048a012c10f0246169408c85250136113401241198232048a055cf2d040a09d45b080ab11661fcc20c863708fd04663be802504e6046408d857c821f05ac0e4804910a2206c091810f004a083c78183a50491043e091816b039201244288195021e046408d8f07041e1df40ee857c832b05ac0e4804910b61eec42881230a4a026c0cb810f1e0e083c3ee8199032a2c620ccc5250306150a0cbc5250136012442d87bb2516069c0ca818301360a442c04195839a0b1c069836f012505ae01e8195039202240b58abf06b607220cac1c900922144418881b02462aec0e786170b1a15220b5c049109e3f643d890512462188c0b54193809a23920c4c5090025048e01e80050b4a1ad409182c90212015c53186c9124e0ab4918801282fb0014009804910a61a3457e81d31a420b5456589e882e306f4471895e82df00bc256848482d72c04009416389d20fa45b285a682bb2a8c14f400380063f120adc6cb0a2a14ac56788610cca1fdc27d41578d2221820a4c1870a3e09d402982df0c2a243a09dcf951f1e13dc75b40cd87ca101c01740038006033209cc003054904de0019166826b000c997412b80062a22094c00306d904860018570823b000c8cb411780060a1208ac0031655044e0018a448223000c73740f380062552074c003269d03760018d6681af000c91440d580060e6a069c0030701031600183968187000c34440ab9e5a09d45b088c51149028e3398a2c8143014c0094087807a048a03ac63511ed01ae035802f010e024c55b813f000a028403a885b161600145ed919905d61eec8c0884110de3a541b48471055606c406e8dd501ad02860018dd30329024606e80aa810f01ac0178d0b156e021c4ca800500ea216c3dd884f0f5221443d0809316163e041b581412405021e0028bda80ff000c926407b80062bda03ad24f075101ae001940711ca0844035807480ef061c0094075869e2f6a035c02f00da0654036924f109e3f64035808880db000c43f406b80061c1c1708a65265e004a02ec485005d013e0208bc28027004c55940378d961a4401b403580061b72009c04f00ba022401a80130d9627d40dc8f0f171501a6020823a80c3135c017404f95aa00d2009c003006a2f2437b8013009e503c03b405d9782013e2f58035806a2f240028bc6806b013c02d80031ba62f0401a8bc70d9604240f8404f8006013a01ac003006a013e5e386df1ba617e40434035806a024c02d804f253e012c5e2404f80b62f1413c8bc70d3209d42d44035978e042c01a404d8006501a01ac34f0bf2000c5e38035280e239201ac00304fe250c5e3834f1792) (q (ReplayFast.packedGroup 6 0xdc01a8009000605b4008800f009e0214029847d175d00466e083470d0a0e52007c037000605b40268073001e068c15d890b00660d1c00a803901fa08dc0e580530372182c08884af024a04c2007c037001e02140df9162801f000c0b6808b122a00dc026807300a2023405980e7002200cc57391c90072182c00740118212000c0b68c57057217340028193002206b42c5833d03560082008c5e7067a06ac008408d837a032a045c1db14550136020804d00a5021e015801280fb01f47d1408580ee00dc02a40819302265203ecfa909ee3af2007c6b3001d01ee1f483d2805f0f3c017407987de00ba03ac3f3005d01ae1fa802e80d30fe4017406380c600ba032c065005d019e1fd802e80b7019c0174059875e00ba02bc3fd005d004e285801280ab143400940538a1e004a028c41f0025013e2118012809b1094009404b8836004a021c5390025010625180128073129400940378a3e004a015c49d0025009603e8040803f01e45ed400181b20002006ca51001300ac2f8802f0bd600941b2800906b603a41ae83c1006e0034199886706be0cdc11c83e7090900361ad8037005617ac94f86a506ba007c9d592c9001a195448a8718803f0d6c00f8037005617ac94f835d011e154200fc02b0bd617c401780090072007c8f7816280730d6c01585eb006e4a7c1ae814f0e8900de01586a506ba03a400482c10bd600941b2803d0df208ac0b686351d4e01d45ee8a81223a0eb406180c10b3e0d0c01b8add21ee40cc0438302806f002401585f1007a05b45ee80f90d4a17ac07483c1005e0294046402b80061be401e80e902da0d6c07d8005032604d400980890232045405f810e804b0d3c0494021994a23f200cc3ab005d003637c86f506be2482004c34f0bbe00242f280028013179c00685e5035603a41158009007a004601785e51e4615bc0ce85d91db500362f2835b066900262f3863b0df21f0443380090bbe1794605800501d200f40be80130d9e00bc16380c711b61b9c0c981ab201e0eac01c4009805e03a401e80190056020c7538ea9002617942ef8145004205ac00283c5090e3522001c003004a0b94012800920620524008802500120a6c16d82a12062000c006803700d2025422e894700d613e2012c00d0022002414d82a105b60b8c8188003007a016c0cc80430096004c5d08095009a0d6401291c8809b004c4a3867f09f20cd43428341166e17ec4858391272e065c09d404b8096251c27c8341039629ca025cb610366037a021c01100120a6c818835f01510026008800906be016c94f886702f100260018011007a002402d800d00960014021861d025d012e02981948087042c08c843d035a042400681571fb2016458f80a08013016c0088009030e27f480f8251045d002601e800300b606640098009004b05d401240399fde048a012d1770112056c0854009802200241a38025012a071a01bc2fb09b1009602d82f9045d000e01e800900b62c6494f83410005008e04b8099015626ca008c00906862c640088295058e09d401086cd06860024006805b0332069428981190412024a008c023002600e400883430012147c01b81a4804709d401c805b007a00440178271001213c40be80050042099401182a3010a0094069812680730d0c0048b18806f09d402d833f04e20d0c15e8081007a00341d080e10a3e203c0478095127a09bc09583c10396222423a8479074500962c68617081a04cc1d583ca8023016c13880090022008e14b822f00a20572008c5e71cba06b400682750042016c0028617057a00f4151808f002204240118359066a001c0758edb00ae027c01b8112804704242f381ad00b600140108337004604dc0258527077a0f7423f40238db2147c32d80130c462e0c43b8059163e042a008c35f0045002600681bd0022002427c82db05c6016c94f88670195002601e8009037a004416d82e31e5a032c1ad800d01ba073402d8025000a302c08d8021030a185c0aa4009837a004416d82e31e5a032c1ad800d01ba0b1c01e8009004b0bcc7968275040610f45fa925b182e01a43089217030619f44f3847306520332004c05b000a003401081850c2e0424104800880230094006833d004a0044151829f068600e41ab929d00b605840b38915034e440c36c80550cb611ec066401180720d5c008835b004a0c6c18e800d253a016c0de808f11aa01040c78095013607bc01091c902ce09c41188109000a065c4104039801a0cd4012c039253a00440de800d008607bc73680e302e20a7c5e1820f04ca008401286f900b6196c0678004804b2f0c14f833f253a0034573805b000604bc0268025199901361de86b3086e015406283c880874a740de800d03be2454011867f009e004494e81bd03be008c02d800d122a19fc179800300420424021804d0b0e004c03d83dd26dd01ee0cb83c11f1e1034097404d800a149c23c804b0b0600ba025c5e7035a25dc06b87870225010e0f987b48007012c001403980b60af4096829b0116063c8f44023a53a1d42008c70501de00d2006c2e10e0e00440f08383001a1614083815900760f0403d813f005e196c38c8039035217cc0b2815f0c66174440984dd23ca1e04011859701da036415487a300bd00e632d813d0199004600681b9005e019c024400d801a008413a800d0042) (ReplayFast.packedGroup 6 0x13cc00a4049835e431c6ea8070808b1a7c3148627000216f412080391f020bac34886cb0f7221d41b58369107e06c4167818b0eae01143f8828905fe1e7c3f780f710b901160d882eb0d22156402292030f3e1fbc27980ac808b05040c8403985d61a4436587ab0e421eb43d0884710f61ee49e0920301e220fc1b58369043a06c416782890316063441a8807092e1564298401185d61a4418386cb204600445ac87ab0f5a06c43d087b927820da41678289106a1564007813f0321000617583070c4a189c3148623007208f4007813f008a075471980110f561eb40d887a10f724f040008368808b003418386df011a02540308043a47209d402180af0d061a1433e82930271010e6ac923904ea02d434290d0807300e400680928073026417586910c4e18a434f86cb002e408c7c085bd0482047c0198527036e00c43db87a1108e0c049e08495008a088c2658771013a42840728063114100c61b5803106d100ce8089339006306bc04840178e421eb443d87b9207a0dac00b8368800f0bac34f801106162d640d887ab0f5a1e843dc837d01220da2001c003000d00b618f80068057027c00340298632001a010c07d000d004e18d8006801f0204003400b800e01f4066400780e6002c0218007096a12a404d82f30241002e0068043013a017402a8082800f010c04e8043001e010c00384b5000e010c0058acd096212ac0068021014e00a400580210e9e0684009878d006500a60dd80d0800f01cc021809d00da01fc004800d000e254c50086cb005200b44d880490212394c41a8f1f10e61c7c081883f0056013a016c00d012e09fc03b83c11ca600b40cd819f1d0a225c6bb402d9cc637a40a18959112e05a408e8d768053001c03f800d008608ac11c8e5704fe0e647298e6300520a646bb8897027e050c39c8de88053025c01c400780da01fc0068029000e00b411c8e57006100e602e93010cb500c6021800d0732010c005805d24fa12b498083e7001e029439c934100d100b603f800d078201fc00680291db6002c32a80b3001201740578043095a49f41f3839d010a183408b88db02fe00e2014c25704aa03240188f6300a500760168029003a070413d860e81733cd40358f2e80970f5c2d9804a804700245004005800a008a05bc005021902d600284f880072b6400140b3800a272a058c005162502be002867e815700141bd40a9800a197a052c0051cd9028600288d0813f0cbc001409d89ca000a04dc6a9000502663538002812f1bfc0014095800a2d5a049c00513b5023e0028092811b001447c408b800a26ea043c00515210206002833280fb1b1c001406f800a2872030c005147101563618002806f00dc001405180061bfc2f58b0b0c3a00ec57d4037806e49e2023c04d00c1002e00185f10015003e27480028017000c76680031d92000c2f580551f22011c007808100e6002c292927d095a014422a4055810e000a028c18f00a1011e001804700aa003c03e806f12b2022c01d83c1176a4e3c2f09349053a001a045c003001e05ec79185eb004d01f6023800300aa003c361807d1e46022c01d83c1271e17844ac8cfd055d022e00185eb001e009a03ecbb50b6e4a2c8269042808f3bdc02a8ded001e3e44023800b096a205c7334055800601f400780551f2201cc93e85eb02e6020203ec05d00ab3ad41eb80030d7e16cc088405180fa0152007c00300a23bdc04581c3001e066c36180348117000c026870101163e9c03080888117000c02684b50016021e361800d010700ec1e04051809a054c0a68c891f4e37b4053805080eb01d4798407f8a4a01de93c80028037000c2f589f8800b000c00d86c7000901ce2f2800280db1c04001406980ca01a47788f8f1cc63e5c7ca846b035e0ac42af819080a70f9c02e4051896a0172002c0031e1e000c02685eb078201440028053045608e411a805c80a70f040368f1e800b000c02885eb009a0f04004801b041e014c080800502de01cc2958ba90e3d01ce1e08f9500db016c729405380061c0c0364051800617ac02683c10e060144040895900a63c7c013806d9d1204740ec4053800617942f5822b20c60b846d340519cf2000a015c52b0055013e00186a70a4e14ac268803724fa0622026c5f10005012e0888eb480932e8c00140439d92000a00cc61d0032255a020c23d0dc500e6034813a806701f403a8f9f1d7213dc7cc402180d201d47c6401580ee004a008c2eb0d421572007ce6702963e9a005cf9100f23e6a002c03700fd000e0048003021e002c3678049007a17e40078109000a091c0d6400f8012042c001810f00161b3c08b803d0bf23bcc0848089000a302c204852b0c3e046410f86d5126602c2005c077001200dc0058083015e02e405d80bd062202140368888801700dc01a8009001e01b4008800b00e6013400a868700720d1c01982bd0425005601b8015009a01cc001801300a615d42bc8051034a068c15d809d00662b9c07e8237025204c40dc40158d061a1424c80528017000c00586830d0a19f4079400b806e002c01580528017003c008806d006e00d400480030016004c0e58579034a0aec00a8347167e242c05a804b0139005676c902b11e1002e0078011006e000c3438041068e4074924842904ee077481588d3000a069400585b8802300dc0218086801f))) (q (ReplayFast.packedGroup 5 0x145c6144011812e00ec0028023043200245cb861d001f00f4084803e8017000411e800a800f096401b4005800a001a005d3530dc621d4337852e800f003455b400580122afc0398ab9009a1b2c04b8003003200ec5524003812e144c01a4001809a0034312800100062c3c0018001000e008400583c1001626bc00281030172015c03a40078b76013431186250002000c36f8b0f24fa025c30686110cb61a1415980b10025000e2dd86230056003c001804d001a005400380270456008402b80b8800f188c2dd800f009a000c00a800d045600ac003815100ce01ac6e483d71e51001e00380a31379001e5938a2c800701340078007005600842dd862300060034013822b00223cc400ac2f30025004601085bb0c4617040088f148007016c311800f0b760bcc0018013812e026406a865b01520f9a001c063001e003401580990042000431386290d3e00a400980030b8201e47218f570286012c6eb400384563cc47ad8003015637fc0a3907106d604143764011803a00b40da8180801f188c003804d004216ec91c80130df5001e3128007009a00ac02d8998800f025c365804d001a284401a8513003201fc4f74001809a001c00086251576188c006808701420c1c2dd86df011602dc007804300dd003e00683070b7609fc5198217045601e403580211e2a3cac8268254800f013400080070c4e18a4183800f027e26f462c897d047a1ee43d68e3306120194178805e800f00043128623000e0c1c36f8abb001a23740218a26800f00043128623000e169418386df1576227c02189a0800f001c11e801506121a3c2c5801105e208f431386290d3e00bc2e3882d0f760da400b836a805f047c01083cd099e149c8089339002f051c0bb40158d1e162c003801105e20bbc11e86270c521a7c3d587af0e421eb440d882b10f61ee411f883f06d20dac16881b101ea1f4400a802f031a086c02c85ac802b01ec1c382610b59004634f86cb108e1eac71940078132008431386290d3e12543388007047a38cc5ac87af0a4e20ac17e823e800f19c434f8007002e0c32003c4950132008408f90c90065000631386290d3e1b2c34882eb0002162c00880210132023c003823d002e3e0408f80330062149c3db8847092a132a008c0012786187c10f93448003188c0008011001a025c13f82eb0156024c17f823d0f4a433c9e582628023000417586910c4e18a434f86cb002216f412080391f02011481788372782480c10e8015267201240db80f70e2501260a19202802b000434f86290c4e0044022902f278216f412080391f021b2c1758691106e125490182890092404489685270a26) (q (ReplayFast.packedGroup 2 0x4e005801e800f002c0068013007a007c34f800101120744023800680270034005899480230bac020400f8036002e00285a500fe004c10c800b124e003a005c08f00220004009800b00fe005430b861d00a22e4c0128bc3058e03fa00ac00500260864007401380fe0044000869f000a1a444f4861d006e) (ReplayFast.packedGroup 1 0x68073000200245f086cb17aa00144fd82190006128430e807f17210006047800d000e00ac002800f0016004c00080111615)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37970 : (runProg 6 (evenMask 217) (s37970,get4 s37970 0) p37970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 54] [57] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h42 h64 h78 h84 h90 h93 h95 h104 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37970 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),Z5838,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2744,(R Z7158 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3978 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R (R Z5317 u42 42) u90 90) u106 106),Z1077,Z1077⟩,⟨Z2031,Z6246,Z2031,Z2031⟩,⟨(R u121 Z2957 121),Z7289,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4475 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5460,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2323,(R Z6634 u104 104),Z2323,Z2323⟩,⟨(R u126 Z3302 126),(R Z7463 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4839 u42 42) u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1652,Z5694,Z1652,Z1652⟩,⟨(R Z2502 u104 104),Z7009,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3512,(R Z7713 u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R (R Z5198 u42 42) u90 90) u106 106),Z885,Z885⟩,⟨Z1909,Z6030,Z1909,Z1909⟩,⟨(R u62 Z2792 62),(R Z7192 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5361 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6358,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z3031 57),Z7332,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z496,(R (R Z4558 u42 42) u106 106),Z496,Z496⟩,⟨(R u95 Z1379 95),Z5490,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u126 Z2388 126),Z6889,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3339,(R Z7524 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5057 u84 84) u90 90),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u65 Z1704 65),Z5731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7047,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7753 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5252,Z932,Z932⟩,⟨Z1939,Z6090,Z1939,Z1939⟩,⟨(R u120 Z2859 120),(R Z7222 u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4206,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z5391 u90 90),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u107 Z2233 107),Z6422,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u116 Z3106 116),Z7379,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z547,(R (R Z4587 u42 42) u106 106),Z547,Z547⟩,⟨(R u95 (R u93 Z1485 93) 95),Z5606,(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u107 Z2433 107),(R Z6912 u104 104),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3385,(R Z7583 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5081 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u106 106),(R (R Z5762 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2632,Z7078,Z2632,Z2632⟩,⟨Z3633,Z7820,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3873,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z982 4),(R (R Z5275 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u7 Z1984 7),Z6158,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z7247,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4311 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u120 Z1223 120),(R Z5413 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2274 107),Z6518,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3232 u64 64),(R Z7413 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z584,Z4769,Z584,Z584⟩,⟨(R u95 Z1598 95),Z5657,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2467,Z6956,Z2467,Z2467⟩,⟨Z3445,(R Z7624 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z796 78),(R Z5131 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u107 Z1802 107),(R (R Z5782 u42 42) u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u116 Z2694 116),Z7121,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z5172 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z5843,Z1871,Z1871⟩,⟨Z2761,(R Z7164 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R Z269 u14 14),Z4002,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1089,(R Z5326 u90 90),Z1089,Z1089⟩,⟨Z2048,(R Z6275 u104 104),Z2048,Z2048⟩,⟨(R (R u121 Z2964 121) u125 125),Z7309,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4487,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5466 u42 42) u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R Z2342 u125 125),Z6658,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),(R Z7474 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4845,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1666 1),Z5707,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u104 104),(R Z7022 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3521,Z7727,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5204 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1920,Z6035,Z1920,Z1920⟩,⟨Z2843,Z7199,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R Z5367 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2217 107),Z6374,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3048 121),Z7342,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),(R (R Z4564 u42 42) u106 106),(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1391,Z5498,Z1391,Z1391⟩,⟨Z2403,Z6894,Z2403,Z2403⟩,⟨Z3353,Z7539,Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5062 u84 84),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1718,Z5737,Z1718,Z1718⟩,⟨(R Z2581 u52 52),Z7052,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3572,(R (R Z7760 u28 28) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u3 3),Z5260,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1948,Z6103,Z1948,Z1948⟩,⟨Z2864,Z7227,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1183,(R Z5396 u90 90),Z1183,Z1183⟩,⟨(R u107 Z2237 107),Z6438,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3120,Z7387,Z3120,Z3120⟩⟩,⟨⟨Z553,Z4666,Z553,Z553⟩,⟨(R u95 (R u93 Z1580 93) 95),(R (R Z5611 u42 42) u106 106),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R u107 Z2439 107),Z6921,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3412,(R Z7591 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5086 u84 84) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u106 106),(R (R Z5767 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2640 116),Z7088,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3644,Z7827,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3877,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z6190,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),(R Z7253 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4339,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1235,(R (R Z5433 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u107 Z2278 107),(R Z6546 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u95 Z3244 95),(R Z7424 u28 28),(R u95 Z3244 95),(R u95 Z3244 95)⟩⟩,⟨⟨(R Z593 u68 68),Z4782,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5662,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2477 u64 64),Z6971,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,(R (R Z7647 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u78 Z800 78),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1818,Z5817,Z1818,Z1818⟩,⟨(R u116 Z2700 116),(R Z7129 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z869,(R Z5179 u84 84),Z869,Z869⟩,⟨Z1894,Z5852,Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),Z7176,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z288 78),Z4026,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1102 u30 30),(R Z5346 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2055 u56 56),(R Z6310 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7321,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z443,Z4500,Z443,Z443⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5471 u42 42) u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2347 u125 125),(R Z6686 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,Z7494,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4860 u42 42) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1689 65),(R (R Z5712 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z7038,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R (R Z7743 u28 28) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R Z5212 u42 42) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z2851,Z7208,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z319 71),(R Z4167 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R Z5372 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2222 107),Z6390,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3059 121),Z7349,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,(R (R Z4571 u42 42) u106 106),Z522,Z522⟩,⟨Z1439,Z5508,Z1439,Z1439⟩,⟨(R Z2423 u43 43),Z6898,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3372,Z7548,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z5067 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u42 42),Z5742,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2586 u52 52),Z7057,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3579,(R Z7798 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z5264,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,Z6126,Z1968,Z1968⟩,⟨Z2877,Z7234,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z336 7),(R Z4264 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R Z5401 u90 90),Z1199,Z1199⟩,⟨(R u107 Z2241 107),Z6470,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3181 62),Z7394,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u4 Z561 4),Z4691,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u95 Z1586 95),(R (R Z5616 u42 42) u106 106),(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R u107 Z2446 107),Z6931,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3422,(R Z7596 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z777,(R Z5094 u84 84),Z777,Z777⟩,⟨Z1771,(R (R Z5772 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u116 Z2645 116),(R Z7097 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3881,(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u93 Z1054 93),Z5296,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1997 7),Z6210,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R Z7273 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4430 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1251 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,(R Z6566 u28 28),Z2295,Z2295⟩,⟨(R u95 Z3256 95),(R Z7445 u28 28),(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z597 u68 68),Z4801,(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R u95 Z1637 95),(R (R Z5667 u42 42) u106 106),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨Z2481,Z6978,Z2481,Z2481⟩,⟨Z3488,Z7669,Z3488,Z3488⟩⟩,⟨⟨Z811,(R Z5146 u84 84),Z811,Z811⟩,⟨Z1823,Z5824,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7134 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z879,(R Z5192 u84 84),Z879,Z879⟩,⟨Z1900,Z5871,Z1900,Z1900⟩,⟨(R u62 Z2780 62),Z7184,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z292,(R Z4123 u84 84),Z292,Z292⟩,⟨Z1114,(R (R (R Z5353 u42 42) u90 90) u106 106),Z1114,Z1114⟩,⟨(R u57 Z2102 57),Z6334,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),(R Z7327 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4516 u42 42) u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u95 Z1372 95),Z5484,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R u62 Z2362 62),Z6885,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3326,Z7515,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4864 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1698 65),Z5726,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7042,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3546,(R Z7748 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3820,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z922,Z5241,Z922,Z922⟩,⟨Z1934,Z6074,Z1934,Z1934⟩,⟨(R u120 Z2855 120),Z7216,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4182 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2226 107),(R Z6409 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7355 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4582 u42 42) u106 106),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5593,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2429,Z6905,Z2429,Z2429⟩,⟨Z3378,Z7563,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5073 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1744,Z5748,Z1744,Z1744⟩,⟨(R Z2611 u118 118),Z7064,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3616,(R Z7808 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R (R Z5270 u42 42) u106 106),Z969,Z969⟩,⟨(R Z1975 u118 118),(R Z6149 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7242,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4283 u90 90),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1210,(R Z5406 u90 90),Z1210,Z1210⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,⟨(R u126 Z3202 126),Z7404,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z576,(R (R (R Z4758 u42 42) u84 84) u106 106),Z576,Z576⟩,⟨(R u95 (R u93 Z1591 93) 95),Z5642,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨Z2458,(R Z6941 u104 104),Z2458,Z2458⟩,⟨Z3428,(R Z7613 u104 104),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R Z5777 u42 42) u106 106),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u116 Z2649 116),Z7107,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3885,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1064 93),Z5308,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2021 71),Z6229,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7279,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4448,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5452,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2316,Z6614,Z2316,Z2316⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7449 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),Z4826,(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u95 Z1642 95),Z5680,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2490,(R Z6994 u28 28),Z2490,Z2490⟩,⟨Z3501,(R Z7693 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1831 4),Z5830,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2735,(R Z7153 u104 104),Z2735,Z2735⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5166 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1852 116),Z5839,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2745,Z7159,Z2745,Z2745⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3986 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5319 u90 90),Z1079,Z1079⟩,⟨Z2032,(R Z6254 u28 28),Z2032,Z2032⟩,⟨(R u121 Z2961 121),Z7293,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4476 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1312 u28 28),Z5462,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2330,Z6638,Z2330,Z2330⟩,⟨(R u126 Z3303 126),(R Z7469 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4841,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R Z1658 u94 94),Z5696,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2503,Z7010,Z2503,Z2503⟩,⟨Z3515,Z7714,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5200 u90 90),Z887,Z887⟩,⟨Z1911,Z6031,Z1911,Z1911⟩,⟨Z2825,Z7195,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R Z4142 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5362 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2126 121),(R Z6362 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3033 57),Z7337,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z499,(R (R Z4559 u42 42) u106 106),Z499,Z499⟩,⟨Z1381,Z5492,Z1381,Z1381⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6890,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3341,(R (R Z7526 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5058 u84 84),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1706,Z5732,Z1706,Z1706⟩,⟨Z2556,(R Z7048 u104 104),Z2556,Z2556⟩,⟨Z3566,(R (R Z7754 u28 28) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5254,Z935,Z935⟩,⟨Z1940,Z6098,Z1940,Z1940⟩,⟨(R u120 Z2860 120),Z7223,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4207,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R Z5392 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2234 107),Z6426,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u116 Z3114 116),(R Z7383 u104 104),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u4 Z548 4),Z4628,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u95 (R u93 Z1487 93) 95),Z5607,(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨Z2435,Z6916,Z2435,Z2435⟩,⟨Z3386,Z7584,Z3386,Z3386⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z5082 u84 84) u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1760 u106 106),(R (R Z5763 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2633,Z7082,Z2633,Z2633⟩,⟨Z3635,(R Z7823 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3874,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5276 u42 42) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z6174,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R Z5414 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2275 107),Z6522,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3233 u31 31) u64 64),Z7416,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z585,Z4772,Z585,Z585⟩,⟨(R u95 Z1604 95),Z5658,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨Z2469,(R Z6961 u28 28),Z2469,Z2469⟩,⟨Z3446,Z7627,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z797 78),(R Z5132 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1805 107),(R (R Z5784 u42 42) u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u116 Z2695 116),(R Z7123 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5173 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z5845,Z1876,Z1876⟩,⟨Z2764,(R Z7166 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z270,(R (R Z4010 u42 42) u106 106),Z270,Z270⟩,⟨(R Z1097 u30 30),(R Z5341 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2052,Z6294,Z2052,Z2052⟩,⟨Z2965,(R Z7310 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5467 u42 42) u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2344 u125 125),Z6670,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3317,Z7483,Z3317,Z3317⟩⟩,⟨⟨(R u93 Z644 93),Z4847,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1668 1),(R (R Z5709 u42 42) u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),Z7023,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7729,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5206 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1921,Z6038,Z1921,Z1921⟩,⟨(R Z2848 u56 56),Z7202,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4159 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z5368 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),Z6378,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3055 121),Z7345,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4566 u42 42) u106 106),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1426,Z5501,Z1426,Z1426⟩,⟨Z2404,Z6895,Z2404,Z2404⟩,⟨Z3355,Z7542,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R (R Z5063 u42 42) u84 84) u106 106),Z705,Z705⟩,⟨Z1724,Z5738,Z1724,Z1724⟩,⟨(R Z2582 u52 52),Z7054,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3574,(R Z7763 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3841,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u3 3),Z5261,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1949,Z6110,Z1949,Z1949⟩,⟨Z2865,Z7230,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z333 71),Z4230,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1184,(R Z5397 u90 90),Z1184,Z1184⟩,⟨(R u107 Z2238 107),Z6446,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7389 u104 104),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u4 Z555 4),Z4668,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z5612 u42 42) u106 106),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R u107 Z2440 107),(R Z6922 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3413,(R (R Z7592 u28 28) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z5087 u84 84) u90 90),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R Z1764 u106 106),(R (R Z5768 u42 42) u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2642 116),(R Z7090 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3645,(R Z7834 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3878,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1047 u29 29),Z5291,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2944 57),(R Z7254 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R u57 Z1239 57),Z5435,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2286,(R (R Z6550 u28 28) u104 104),Z2286,Z2286⟩,⟨(R u95 Z3246 95),(R Z7434 u28 28),(R u95 Z3246 95),(R u95 Z3246 95)⟩⟩,⟨⟨(R Z594 u68 68),(R Z4787 u90 90),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5664 u42 42) u106 106),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2478 u64 64),(R Z6972 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3471,(R Z7648 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z801,(R Z5140 u84 84),Z801,Z801⟩,⟨Z1819,Z5821,Z1819,Z1819⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7130 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z5181 u84 84),Z873,Z873⟩,⟨Z1897,Z5858,Z1897,Z1897⟩,⟨(R (R Z2770 u118 118) u125 125),Z7177,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z289,Z4030,Z289,Z289⟩,⟨Z1103,(R Z5347 u90 90),Z1103,Z1103⟩,⟨(R Z2056 u56 56),Z6318,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4506,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u95 Z1368 95),(R (R Z5472 u42 42) u106 106),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2348,Z6690,Z2348,Z2348⟩,⟨Z3322,(R Z7496 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4861 u42 42) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1692 65),(R (R Z5713 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7039,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,(R Z7744 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5216,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨(R u120 Z2852 120),(R Z7210 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4170 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2223 107),Z6398,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7350,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4574 u42 42) u106 106),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5588 u42 42) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2426 u43 43),Z6900,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3373,Z7549,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z5069 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z5743,Z1735,Z1735⟩,⟨(R u116 Z2589 116),Z7061,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3613,Z7799,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z5266,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6130 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7237,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4266 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1205 u56 56),(R Z5402 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,(R Z6474 u104 104),Z2242,Z2242⟩,⟨(R u62 Z3191 62),Z7398,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4751 u84 84),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u95 Z1588 95),Z5626,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2451,Z6934,Z2451,Z2451⟩,⟨Z3424,Z7605,Z3424,Z3424⟩⟩,⟨⟨(R Z779 u14 14),(R Z5095 u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5773 u42 42) u106 106),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R u116 Z2646 116),Z7100,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3661⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1056,Z5299,Z1056,Z1056⟩,⟨(R u71 Z2016 71),(R Z6214 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),Z7274,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4431 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5447,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2296,Z6602,Z2296,Z2296⟩,⟨(R u95 Z3257 95),(R Z7446 u28 28),(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨(R Z598 u68 68),Z4802,(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R u95 Z1638 95),(R (R Z5668 u42 42) u106 106),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2484,Z6979,Z2484,Z2484⟩,⟨Z3489,(R Z7689 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z5147 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1825 4),Z5826,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7145,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,(R Z5193 u90 90),Z880,Z880⟩,⟨Z1902,(R Z5915 u28 28),Z1902,Z1902⟩,⟨(R u62 Z2781 62),Z7185,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4126 u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5355 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2105 u42 42) u43 43),Z6338,(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,⟨(R u57 Z3020 57),Z7328,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4540,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u95 Z1373 95),Z5486,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R u126 Z2377 126),Z6886,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,(R Z7517 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4866 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),Z5727,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R (R Z7749 u28 28) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3821,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z924,Z5247,Z924,Z924⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨(R u120 Z2856 120),(R Z7217 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4183 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2228 107),(R Z6410 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7356 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4583 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1445 u84 84),Z5597,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2430,Z6906,Z2430,Z2430⟩,⟨Z3380,(R Z7568 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5075 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z5749,Z1750,Z1750⟩,⟨Z2613,Z7065,Z2613,Z2613⟩,⟨Z3619,(R Z7809 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R (R Z5271 u42 42) u106 106),Z971,Z971⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6150 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7243 u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4290 u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u120 Z1212 120),(R Z5407 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2262,Z6506,Z2262,Z2262⟩,⟨(R u126 Z3205 126),(R Z7406 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z578,(R Z4762 u84 84),Z578,Z578⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z5653 u42 42) u106 106),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨Z2459,Z6947,Z2459,Z2459⟩,⟨Z3430,Z7614,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z787 78),(R Z5121 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u107 Z1793 107),(R (R Z5778 u42 42) u106 106),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2658,Z7111,Z2658,Z2658⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3886,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1067 93),Z5309,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2022 71),Z6230,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),(R Z7283 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4456,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5454 u42 42) u106 106),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2318,Z6618,Z2318,Z2318⟩,⟨(R u126 Z3293 126),(R Z7450 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4828 u42 42) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,Z5683,Z1649,Z1649⟩,⟨Z2493,(R Z6995 u28 28),Z2493,Z2493⟩,⟨Z3503,(R Z7694 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1833 4),Z5833,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2740,Z7154,Z2740,Z2740⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5167 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),Z5841,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2757,Z7162,Z2757,Z2757⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨Z1082,(R Z5321 u90 90),Z1082,Z1082⟩,⟨Z2035,Z6270,Z2035,Z2035⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4482,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5463,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2332,Z6650,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7470,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4842,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1659,Z5703,Z1659,Z1659⟩,⟨(R Z2504 u104 104),(R Z7017 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3517,Z7715,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5201 u90 90),Z897,Z897⟩,⟨Z1914,Z6033,Z1914,Z1914⟩,⟨Z2836,(R Z7197 u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z309 7),(R Z4146 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R (R Z5363 u42 42) u90 90) u106 106),Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z6363 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3045 121),(R Z7338 u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z505,(R (R Z4562 u42 42) u106 106),Z505,Z505⟩,⟨(R u95 Z1384 95),Z5494,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6891 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3351,(R Z7527 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5060 u84 84),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1712,Z5734,Z1712,Z1712⟩,⟨Z2560,Z7049,Z2560,Z2560⟩,⟨Z3568,(R Z7755 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u3 3),Z5257,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1945,Z6101,Z1945,Z1945⟩,⟨Z2862,Z7224,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4214 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5393 u90 90),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u107 Z2235 107),(R Z6430 u104 104),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u116 Z3115 116),Z7384,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z550,Z4636,Z550,Z550⟩,⟨(R u93 Z1490 93),(R (R Z5609 u42 42) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,Z6919,Z2437,Z2437⟩,⟨Z3388,(R Z7589 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5083 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,(R (R Z5764 u42 42) u106 106),Z1761,Z1761⟩,⟨(R Z2635 u52 52),Z7084,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3641,(R Z7824 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3875,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1023,Z5286,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6178,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4330 u42 42) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),(R Z5417 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2276 107),(R Z6538 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7418 u104 104),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z588,(R (R Z4774 u42 42) u106 106),Z588,Z588⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨Z2472,Z6964,Z2472,Z2472⟩,⟨Z3449,Z7639,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z798 78),(R Z5136 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1808 107),(R (R Z5785 u42 42) u106 106),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7124,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R Z5174 u84 84),Z859,Z859⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨(R (R Z2766 u118 118) u125 125),Z7167,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z286,Z4018,Z286,Z286⟩,⟨(R Z1098 u30 30),(R (R (R Z5342 u42 42) u90 90) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2053 u56 56),Z6298,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7314,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,Z4494,Z436,Z436⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5468 u42 42) u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2345 u125 125),(R Z6674 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,(R Z7491 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z679 78),Z4848,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u1 Z1672 1),(R (R Z5710 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),Z7031,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,(R Z7741 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3792,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R Z5207 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1922,Z6042,Z1922,Z1922⟩,⟨(R Z2849 u56 56),Z7203,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4162 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u7 Z1141 7),(R Z5369 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),(R Z6382 u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7347,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),(R (R Z4567 u42 42) u106 106),(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1427,Z5502,Z1427,Z1427⟩,⟨Z2411,(R Z6896 u104 104),Z2411,Z2411⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),(R Z5065 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1725,Z5739,Z1725,Z1725⟩,⟨(R Z2584 u52 52),Z7055,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3575,(R Z7765 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z943 u3 3),Z5262,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨Z2866,Z7232,Z2866,Z2866⟩⟩,⟨⟨Z334,Z4240,Z334,Z334⟩,⟨Z1193,(R Z5398 u90 90),Z1193,Z1193⟩,⟨(R u107 Z2239 107),(R Z6454 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7391 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u4 Z557 4),Z4679,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R (R Z5613 u42 42) u106 106),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2441,Z6926,Z2441,Z2441⟩,⟨Z3415,(R Z7593 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z5089 u84 84),Z758,Z758⟩,⟨Z1765,(R (R Z5769 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u116 Z2643 116),Z7091,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3647,(R Z7843 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3879,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1049 u29 29),Z5292,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),Z7265,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4367,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),Z5437,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2287,(R Z6554 u28 28),Z2287,Z2287⟩,⟨(R u95 Z3247 95),Z7437,(R u95 Z3247 95),(R u95 Z3247 95)⟩⟩,⟨⟨Z595,(R (R (R Z4789 u42 42) u90 90) u106 106),Z595,Z595⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5665 u42 42) u106 106),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2479 u64 64),Z6976,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3472,(R Z7649 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z803,(R Z5142 u84 84),Z803,Z803⟩,⟨Z1820,Z5822,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7132 u28 28) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3763,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z875,(R Z5182 u84 84),Z875,Z875⟩,⟨Z1898,Z5859,Z1898,Z1898⟩,⟨(R Z2771 u125 125),Z7181,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u78 Z290 78),Z4042,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1105,(R Z5350 u90 90),Z1105,Z1105⟩,⟨Z2083,Z6322,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7324,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4510,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1369,Z5481,Z1369,Z1369⟩,⟨(R u62 Z2351 62),Z6706,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z7497,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4862 u42 42) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1694 65),(R (R Z5715 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7040,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7745 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z35,Z35⟩,⟨Z917,Z5236,Z917,Z917⟩,⟨Z1928,(R Z6062 u28 28),Z1928,Z1928⟩,⟨(R u120 Z2853 120),Z7211,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2224 107),Z6402,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3071,Z7352,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4575 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5590,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),Z6901,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3375,(R Z7557 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z720 7),(R Z5071 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1736 u42 42),Z5745,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2590 116),Z7062,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3614,Z7800,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z5267,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6138,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7240,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4274 u42 42) u90 90) u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1206 u56 56),(R Z5403 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2259,Z6490,Z2259,Z2259⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7400,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4752 u84 84) u90 90),Z573,Z573⟩,⟨(R u95 Z1589 95),Z5627,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨Z2454,Z6939,Z2454,Z2454⟩,⟨Z3425,(R Z7607 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R Z780 u14 14),(R Z5096 u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1788 u3 3),(R (R Z5774 u42 42) u106 106),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u116 Z2647 116),(R Z7102 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3883,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1058 93),Z5301,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2018 71),Z6218,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4432 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),Z5448,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2300,Z6606,Z2300,Z2300⟩,⟨(R Z3258 u125 125),(R Z7447 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z599,(R (R Z4803 u42 42) u106 106),Z599,Z599⟩,⟨(R u95 Z1639 95),(R (R Z5670 u42 42) u106 106),(R u95 Z1639 95),(R u95 Z1639 95)⟩,⟨Z2486,Z6981,Z2486,Z2486⟩,⟨Z3498,(R Z7690 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5149 u42 42) u84 84) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1827 4),Z5827,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2719,(R Z7147 u104 104),Z2719,Z2719⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z881,(R Z5195 u90 90),Z881,Z881⟩,⟨Z1903,Z5923,Z1903,Z1903⟩,⟨(R u62 Z2789 62),Z7187,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,(R (R Z4127 u84 84) u90 90),Z296,Z296⟩,⟨(R Z1125 u118 118),(R Z5357 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6350,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3022 57),Z7329,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4548,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u95 Z1374 95),Z5488,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R u126 Z2382 126),Z6887,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3328,Z7518,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4867 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1701 65),Z5728,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7045,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7750 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3823,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z926,(R (R Z5248 u42 42) u106 106),Z926,Z926⟩,⟨Z1936,(R Z6082 u104 104),Z1936,Z1936⟩,⟨(R u120 Z2857 120),Z7220,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4184 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u107 Z2230 107),(R Z6411 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7357 u28 28) u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z540,(R (R Z4584 u42 42) u106 106),Z540,Z540⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5598 u42 42) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2431,Z6910,Z2431,Z2431⟩,⟨Z3382,(R Z7578 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1751,Z5752,Z1751,Z1751⟩,⟨Z2626,(R Z7072 u28 28),Z2626,Z2626⟩,⟨Z3620,Z7812,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z973 4),(R (R Z5272 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1977,(R Z6151 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z7244,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4292 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1217 120),(R Z5410 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2266 u42 42) u43 43),Z6510,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),Z7407,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩,⟨⟨Z579,(R Z4766 u84 84),Z579,Z579⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5655,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨Z2461,Z6953,Z2461,Z2461⟩,⟨Z3441,Z7615,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z788 78),(R Z5125 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u107 Z1796 107),(R (R Z5779 u42 42) u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2665,(R Z7113 u104 104),Z2665,Z2665⟩,Z3671⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z5312,Z1072,Z1072⟩,⟨(R u71 Z2023 71),Z6238,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),(R Z7284 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5456,Z1296,Z1296⟩,⟨Z2319,Z6626,Z2319,Z2319⟩,⟨(R u126 Z3294 126),(R Z7452 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4836,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1650,Z5685,Z1650,Z1650⟩,⟨Z2499,(R (R Z6996 u28 28) u104 104),Z2499,Z2499⟩,⟨Z3505,Z7705,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2741,Z7155,Z2741,Z2741⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5170 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5842,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2758,(R Z7163 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R Z268 u14 14),Z3998,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1088,(R Z5325 u90 90),Z1088,Z1088⟩,⟨Z2041,(R Z6273 u104 104),Z2041,Z2041⟩,⟨(R u121 Z2963 121),Z7304,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4486,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R (R Z5465 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2336,(R Z6654 u104 104),Z2336,Z2336⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7471,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4844,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u1 Z1663 1),Z5704,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2505 u104 104),Z7018,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3519,(R Z7723 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5202 u90 90),Z909,Z909⟩,⟨Z1919,Z6034,Z1919,Z1919⟩,⟨Z2842,Z7198,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4150 u42 42) u84 84) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5365 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2216 107),Z6370,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7339,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4563 u42 42) u106 106),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u95 Z1386 95),Z5495,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,⟨Z3352,(R Z7528 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5061 u84 84),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1713,Z5736,Z1713,Z1713⟩,⟨Z2579,Z7050,Z2579,Z2579⟩,⟨Z3570,(R (R Z7759 u28 28) u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u3 3),(R (R Z5258 u42 42) u106 106),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1946,Z6102,Z1946,Z1946⟩,⟨Z2863,Z7226,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4215 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R Z5395 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2236 107),Z6434,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u116 Z3117 116),Z7385,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u4 Z551 4),Z4660,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5610 u42 42) u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2438 107),Z6920,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3390,(R Z7590 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z5084 u84 84) u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R Z1762 u106 106),(R (R Z5766 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2637 u52 52),(R Z7085 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3642,(R Z7826 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3876,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1044 u29 29),Z5287,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),Z6182,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4331 u42 42) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),Z5432,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2277 107),(R Z6542 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3235 u31 31) u64 64),Z7419,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z591,Z4778,Z591,Z591⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z5661,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩,⟨(R Z2475 u64 64),(R Z6966 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3469,(R Z7646 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z799 78),(R Z5137 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1814,(R (R Z5788 u42 42) u106 106),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7127,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨Z1893,Z5849,Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),Z7174,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z287 78),Z4022,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1101 u30 30),(R Z5344 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2054 u56 56),Z6302,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7316,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,Z4498,Z440,Z440⟩,⟨(R Z1365 u28 28),(R (R Z5469 u42 42) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R Z6678 u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,Z7493,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4849 u42 42) u106 106),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u1 Z1677 1),(R (R Z5711 u42 42) u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2515 57),Z7037,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,(R Z7742 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5211,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1923,Z6046,Z1923,Z1923⟩,⟨(R Z2850 u56 56),Z7204,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4166 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5371 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2221 107),Z6386,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7348 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z4570 u42 42) u106 106),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨Z2417,Z6897,Z2417,Z2417⟩,⟨Z3359,(R Z7547 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),(R Z5066 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1728,Z5741,Z1728,Z1728⟩,⟨Z2585,Z7056,Z2585,Z2585⟩,⟨Z3577,(R Z7767 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z5263,Z954,Z954⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨Z2868,(R Z7233 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4247,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1196,(R Z5399 u90 90),Z1196,Z1196⟩,⟨(R u107 Z2240 107),Z6462,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7392,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z559,Z4687,Z559,Z559⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5615 u42 42) u106 106),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u107 Z2444 107),(R Z6927 u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3417,(R Z7594 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z768,(R (R (R Z5092 u42 42) u84 84) u106 106),Z768,Z768⟩,⟨Z1768,(R (R Z5770 u42 42) u106 106),Z1768,Z1768⟩,⟨(R u116 Z2644 116),Z7096,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3649,(R Z7845 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z3880,(R u4 (R Z165 u3 3) 4),(R u4 (R Z165 u3 3) 4)⟩,⟨(R u93 Z1051 93),Z5294,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),Z6206,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R Z7267 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4422,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z5443,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2294 u106 106),(R Z6558 u28 28),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u95 Z3255 95),(R Z7439 u104 104),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R Z596 u68 68),(R Z4793 u90 90),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5666 u42 42) u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2480 u64 64),(R Z6977 u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3475,(R Z7668 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z809,(R Z5144 u84 84),Z809,Z809⟩,⟨(R u4 Z1822 4),Z5823,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u116 Z2706 116),(R Z7133 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,(R Z5188 u84 84),Z877,Z877⟩,⟨Z1899,Z5868,Z1899,Z1899⟩,⟨(R u62 Z2777 62),Z7182,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u78 Z291 78),Z4046,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1108,(R Z5352 u90 90),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R Z6330 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,Z7326,Z3018,Z3018⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4515 u42 42) u106 106),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1370,Z5482,Z1370,Z1370⟩,⟨(R u62 Z2356 62),Z6884,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3325,(R Z7512 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4863 u42 42) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1695 65),(R (R Z5716 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7041,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7747 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3818,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z919,(R (R Z5237 u42 42) u106 106),Z919,Z919⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u120 Z2854 120),Z7215,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2225 107),Z6406,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7354 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4576 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1443 u90 90),Z5591,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u107 Z2428 107),Z6904,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3376,(R Z7558 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z723 7),(R Z5072 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1739,Z5746,Z1739,Z1739⟩,⟨(R u116 Z2602 116),(R Z7063 u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3615,(R Z7803 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3862,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z968 u84 84),(R (R Z5269 u42 42) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6142,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u120 Z2913 120),Z7241,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4275 u42 42) u90 90) u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1207 u56 56),(R Z5404 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2260,(R Z6494 u28 28),Z2260,Z2260⟩,⟨(R u126 Z3200 126),(R Z7401 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z575,(R Z4753 u84 84),Z575,Z575⟩,⟨(R u95 (R u93 Z1590 93) 95),Z5639,(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨Z2455,Z6940,Z2455,Z2455⟩,⟨Z3427,Z7608,Z3427,Z3427⟩⟩,⟨⟨Z783,(R Z5100 u84 84),Z783,Z783⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5775 u42 42) u106 106),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u116 Z2648 116),Z7103,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3884,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),Z5302,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2019 71),Z6222,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),(R Z7278 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4442,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),Z5450,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z6610 u104 104),Z2310,Z2310⟩,⟨(R u126 Z3291 126),(R (R Z7448 u28 28) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4807,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u95 Z1640 95),(R (R Z5671 u42 42) u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2487,(R Z6993 u28 28),Z2487,Z2487⟩,⟨Z3500,(R (R Z7692 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5828,Z1829,Z1829⟩,⟨Z2722,Z7152,Z2722,Z2722⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R Z5197 u90 90),Z882,Z882⟩,⟨Z1905,Z6029,Z1905,Z1905⟩,⟨(R u62 Z2790 62),Z7188,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4128 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5359 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6354,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z3029 57),Z7331,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4551,Z493,Z493⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6888,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3333,(R Z7523 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z696 78),Z4887,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1703 65),Z5730,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7751 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z5250,Z930,Z930⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨(R u120 Z2858 120),Z7221,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4190 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5381 u42 42) u90 90) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2232 107),Z6418,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u116 Z3105 116),(R Z7358 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z546,(R (R Z4586 u42 42) u106 106),Z546,Z546⟩,⟨(R u95 (R u93 Z1484 93) 95),Z5602,(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u107 Z2432 107),Z6911,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3384,Z7581,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5080 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1757,(R (R Z5761 u42 42) u106 106),Z1757,Z1757⟩,⟨Z2629,Z7075,Z2629,Z2629⟩,⟨Z3632,(R Z7818 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z976 4),(R (R Z5273 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z7245,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4300 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1222,(R Z5411 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2273 107),(R Z6514 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3211,Z7412,Z3211,Z3211⟩⟩,⟨⟨Z582,(R Z4768 u90 90),Z582,Z582⟩,⟨(R u95 (R u93 Z1595 93) 95),Z5656,(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨Z2463,(R Z6954 u104 104),Z2463,Z2463⟩,⟨Z3443,(R Z7623 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z795 78),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u107 Z1799 107),(R (R Z5781 u42 42) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7117,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3927,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5314 u90 90),Z1076,Z1076⟩,⟨(R Z2024 u104 104),Z6242,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7286 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4474 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5458,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,Z6630,Z2320,Z2320⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7461,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),Z4838,(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1651,Z5689,Z1651,Z1651⟩,⟨(R Z2501 u104 104),(R Z6997 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3506,(R Z7707 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,Z5837,Z1846,Z1846⟩,⟨Z2743,Z7157,Z2743,Z2743⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37970 ok37970)
