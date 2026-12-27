import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s24586 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85769423388683) (lf 90117) (lf 90117)) (node (lf 90067113590792198824411146) (lf 8412724198492798189612) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 7453223278585886048278) (lf 44535388921869) (lf 44535388921869)) (lf 66527500738633)) (node (node (lf 1400971) (lf 109960491827272) (lf 1400971) (lf 1400971)) (node (lf 1532083) (lf 8486421118188385828936) (lf 1532083) (lf 1532083)) (node (lf 5839167571) (lf 1044942878038360132) (lf 5839167571) (lf 5839167571)) (lf 958565)) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 12819292319) (lf 9150593986731289870426) (lf 12819292319) (lf 12819292319)) (lf 122610245066907) (lf 3211543)) (node (node (lf 4228128799) (lf 125357748158536) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1044912086343385100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153045214564843680) (lf 3375445))) (node (node (node (lf 1597575) (lf 14630469639) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 8265060179407863906358) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 7453223280784909303834) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15235375275)) (node (node (lf 7526974222789667537028) (lf 1008923970718318603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503578662) (lf 981894677446475848) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 120960574963908) (lf 16577650871)) (node (node (lf 963870386419851398) (lf 918820093407363100) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4765294659) (lf 855758700151996424) (lf 4765294659) (lf 4765294659)) (lf 6241820701) (lf 3260711)) (node (node (lf 14966579351) (lf 14227996756) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 7453223273088327909388) (lf 44535120453701) (lf 44535120453701)) (lf 107598678076773038304280644) (lf 3408231))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 7896107285733515526202) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7453277327278972731424) (lf 7449862223) (lf 7449862223)) (lf 15906676941)) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651826838) (lf 9150548943038434689100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135804116066455) (lf 7449862207)) (node (node (lf 85232590831888008332066826) (lf 1008892085954936860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 7453178234893030866952) (lf 55531042054213) (lf 55531042054213)) (lf 6510338079) (lf 3359031)) (node (node (lf 2886000675) (lf 15301738596) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 693636807732150292) (lf 7047094345) (lf 7047094345)) (lf 61029942616103) (lf 3424627))) (node (node (node (lf 1630343) (lf 94565516541963) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 9150539925943575281722) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192777) (lf 909828291207708714) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510992464)) (node (node (lf 5436219409) (lf 9150359765465805717532) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454618) (lf 9150566961834990714964) (lf 104466155454618) (lf 104466155454618)) (lf 8120868937) (lf 3383707)) (node (node (lf 18143888236557) (lf 126456051843126) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 8560181037701221892104) (lf 125908377247941) (lf 125908377247941)) (lf 1843297) (lf 3227975)) (node (node (lf 15369347237) (lf 8412616112101741101100) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 909820588183601172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 135805726941351) (lf 3539325)))) (node (node (node (node (lf 155659) (lf 12214951990) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 9150611975841031946284) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 909828289865531414) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136904835916005)) (node (node (lf 80999653353768227677749252) (lf 1026932874555457612) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 8043735289215570313288) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 936859785516154954) (lf 14430150867) (lf 14430150867)) (lf 8121147479)) (node (node (lf 14161240211) (lf 8043681221830785957916) (lf 14161240211) (lf 14161240211)) (node (lf 17248542905) (lf 111058526748692) (lf 17248542905) (lf 17248542905)) (lf 999920078253801626) (lf 3326231)) (node (node (lf 6375596059) (lf 116561923440716) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 8191029985643268849676) (lf 118210990497987) (lf 118210990497987)) (lf 6913024067) (lf 3391835))) (node (node (node (lf 1335443) (lf 15033171979) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307602444) (lf 8265096208204882935862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 828755800259641370) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 129757540335786)) (node (node (lf 253969) (lf 119854284357643) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 1008916275210747976) (lf 105015777091751) (lf 105015777091751)) (lf 14765695172) (lf 140754200477928)) (node (node (lf 188437) (lf 8412670146501176623132) (lf 188437) (lf 188437)) (node (lf 13624713411) (lf 936823494652624904) (lf 13624713411) (lf 13624713411)) (lf 14832853197) (lf 3195179)) (node (node (lf 2214830097) (lf 125358687682646) (lf 2214830097) (lf 2214830097)) (node (lf 5436416071) (lf 855785093665898508) (lf 5436416071) (lf 5436416071)) (lf 128108474425509) (lf 3342697))) (node (node (node (lf 11074117765) (lf 900814492802809900) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 9150485882748046737466) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 7453340377673756033056) (lf 16040730831) (lf 16040730831)) (lf 7584211047)) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 8486511192379956658252) (lf 1531963) (lf 1531963)) (lf 1108003719927611542) (lf 17249018081)) (node (node (lf 102814874558611) (lf 109962706092076) (lf 102814874558611) (lf 102814874558611)) (node (lf 112713432342723) (lf 7453250292487068925960) (lf 112713432342723) (lf 112713432342723)) (lf 123710025195735) (lf 3391803)) (node (node (lf 15235063971) (lf 16643981424) (lf 15235063971) (lf 15235063971)) (node (lf 114912455614661) (lf 909809593067159572) (lf 114912455614661) (lf 114912455614661)) (lf 108203214782563847118798886) (lf 3424633))) (node (node (node (lf 900799099506311300) (lf 963870385144250422) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583343) (lf 8486484160886587736122) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 7453376411968333201450) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947)) (node (node (lf 14026940557) (lf 8043600157037493141532) (lf 14026940557) (lf 14026940557)) (node (lf 4094124077) (lf 9150593983432754987092) (lf 4094124077) (lf 4094124077)) (lf 794697) (lf 3293449)) (node (node (lf 85837127663781805736280076) (lf 116560715481146) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172896167502018) (lf 720652908340871180) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 53332689952801) (lf 3162443)) (node (node (lf 56628540203047) (lf 918828889500385324) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500821782538) (lf 909831583300042772) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 9076870068535266394278) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 13422911560) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 8264979114614571089974) (lf 12550758563) (lf 12550758563)) (node (lf 114912724082829) (lf 6125039693076896153626) (lf 114912724082829) (lf 114912724082829)) (lf 136355080093924)) (node (node (lf 95118293082253) (lf 1008922873824018516) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416606373) (lf 954873079682203720) (lf 12416606373) (lf 12416606373)) (node (lf 14698602707) (lf 7674755366246876266558) (lf 14698602707) (lf 14698602707)) (lf 974903)) (node (node (lf 3691241495) (lf 900805694897848348) (lf 3691241495) (lf 3691241495)) (node (lf 17248493729) (lf 7453115184498247565320) (lf 17248493729) (lf 17248493729)) (lf 6510321755) (lf 3326235)) (node (node (lf 10805829787) (lf 126457528238156) (lf 10805829787) (lf 10805829787)) (node (lf 127008023044291) (lf 6493947545257412608012) (lf 127008023044291) (lf 127008023044291)) (lf 15369789603) (lf 3318163))) (node (node (node (lf 1089541) (lf 15435874315) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 8265105215404137693238) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 7453277323980437848090) (lf 5436465223) (lf 5436465223)) (lf 7584194637)) (node (node (lf 1187979) (lf 123152819290123) (lf 1187979) (lf 1187979)) (node (lf 135802102669463) (lf 9150620998433449492552) (lf 135802102669463) (lf 135802102669463)) (lf 5839052823) (lf 893021)) (node (node (lf 2214764553) (lf 8265105201110486532124) (lf 2214764553) (lf 2214764553)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (lf 15101304989) (lf 3391789)) (node (node (lf 15100813471) (lf 125358956118106) (lf 15100813471) (lf 15100813471)) (node (lf 4899528713) (lf 999900281742016524) (lf 4899528713) (lf 4899528713)) (lf 130307497435301) (lf 3309935))) (node (node (node (lf 1105927) (lf 954857688331354156) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 8486421110491804434490) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 909828290805055524) (lf 14966972615) (lf 14966972615)) (lf 16040911055)) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 11584834534455804051498) (lf 9150611993433217990732) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8120885333) (lf 3227907)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (node (lf 125907840311491) (lf 909828288926007304) (lf 125907840311491) (lf 125907840311491)) (lf 123710025162911) (lf 3244351)) (node (node (lf 12013887651) (lf 819749697698054188) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614601) (lf 855768595756695572) (lf 114912455614601) (lf 114912455614601)) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 109960827576452) (lf 100063074762763) (lf 109960827576452) (lf 109960827576452)) (node (lf 1369121227842879504) (lf 1008908578629353530) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 114912724066449) (lf 8781559999676346351658) (lf 114912724066449) (lf 114912724066449)) (lf 2023651)) (node (node (lf 11879587985) (lf 9150404801462079504412) (lf 11879587985) (lf 11879587985)) (node (lf 4228341815) (lf 9150566962934502342742) (lf 4228341815) (lf 4228341815)) (lf 52232909840411) (lf 3260685)) (node (node (lf 87971467575436) (lf 125356808634426) (lf 87971467575436) (lf 87971467575436)) (node (lf 8412670172895966150788) (lf 792710503452540940) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 141302345490641) (lf 3391821)) (node (node (lf 88859811120685952352403462) (lf 8412670155297269645356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 5903651740395191353366) (lf 120410282221763) (lf 120410282221763)) (lf 9076870067985174806694) (lf 10470121500)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 8265042165009354391606) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 7453205266386399789082) (lf 130306155323589) (lf 130306155323589)) (lf 136355080077512)) (node (node (lf 112710479093893) (lf 1117009264881107028) (lf 112710479093893) (lf 112710479093893)) (node (lf 1507492) (lf 963880278936961096) (lf 1507492) (lf 1507492)) (node (lf 14698569875) (lf 8560226107782356140102) (lf 14698569875) (lf 14698569875)) (lf 16712130775)) (node (node (lf 118209782145171) (lf 8043699236229295472668) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750240546976) (lf 738665108095533064) (lf 140750240546976) (lf 140750240546976)) (lf 6510321749) (lf 3227941)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (node (lf 8486466154191170060422) (lf 6272613637970259607564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859779) (lf 3375461))) (node (node (node (lf 4630585349) (lf 917515) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 8412724203990356328502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 7453340374375221149722) (lf 6375989323) (lf 6375989323)) (lf 7315497005)) (node (node (lf 1695889) (lf 1117018061242564708) (lf 1695889) (lf 1695889)) (node (lf 135801968320663) (lf 8412670172889455689804) (lf 135801968320663) (lf 135801968320663)) (lf 118211661586583) (lf 2105581)) (node (node (lf 1269787) (lf 981870488190664732) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 7674521149379438624776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1826911) (lf 3211569)) (node (node (lf 1008894837821505680) (lf 125359358771296) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120437257) (lf 7453376395475658784780) (lf 44535120437257) (lf 44535120437257)) (lf 1062975421309026468) (lf 3441009))) (node (node (node (lf 581639) (lf 1008900880973791243) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 8265096210403906191418) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 909828290939273254) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913457)) (node (node (lf 3288473609) (lf 7379472334386467536924) (lf 3288473609) (lf 3288473609)) (node (lf 105015911276699) (lf 9150548947436481200212) (lf 105015911276699) (lf 105015911276699)) (lf 991319) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 136350985551916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342661) (lf 7305793433487435923464) (lf 112713432342661) (lf 112713432342661)) (lf 1008928926708973726) (lf 3195205)) (node (node (lf 11611185315) (lf 8264979109117012951084) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 909815090625380372) (lf 128106595131529) (lf 128106595131529)) (lf 131407143526599) (lf 3416479))) (node (node (node (lf 352267) (lf 102262098051083) (lf 352267) (lf 352267)) (node (lf 11879686289) (lf 1116994970223247418) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 909831590682116158) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 1859763)) (node (node (lf 1204243) (lf 7896044218846057807900) (lf 1204243) (lf 1204243)) (node (lf 12819325111) (lf 9150611998930776129622) (lf 12819325111) (lf 12819325111)) (lf 12765570287955624935450) (lf 3244303)) (node (node (lf 120957017759884) (lf 112163608428616) (lf 120957017759884) (lf 120957017759884)) (node (lf 56630151028807) (lf 891789696731086860) (lf 56630151028807) (lf 56630151028807)) (lf 1153045214564942032) (lf 3211601)) (node (node (lf 1035927981061849222) (lf 8265105209906579554348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698504387) (lf 7453205264187376533526) (lf 14698504387) (lf 14698504387)) (lf 66528037642343) (lf 954848892238331932))))) (node (node (node (node (node (lf 155653) (lf 85771236016156) (lf 155653) (lf 155653)) (node (lf 10994466657705893576714) (lf 1008900882047959084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 42336231399437) (lf 7453232285785140805654) (lf 42336231399437) (lf 42336231399437)) (lf 66528037642313)) (node (node (lf 1663115) (lf 954875280517398604) (lf 1663115) (lf 1663115)) (node (lf 1466531) (lf 918844282663174216) (lf 1466531) (lf 1466531)) (node (lf 6107603027) (lf 909835988728627270) (lf 6107603027) (lf 6107603027)) (lf 958549)) (node (node (lf 12013723795) (lf 7527172387765978988572) (lf 12013723795) (lf 12013723795)) (node (lf 860289795624386718) (lf 9150612001129799385178) (lf 860289795624386718) (lf 860289795624386718)) (lf 122610245001371) (lf 3227927)) (node (node (lf 6375612447) (lf 126457259802696) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 1071933684510261260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153045214430625952) (lf 3391829))) (node (node (node (lf 1204363) (lf 14630469643) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 918834387058524214) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 6272640667264605274138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130857723248842)) (node (node (lf 7527046280383705464964) (lf 1117010364392734806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578646) (lf 9150566955237920948296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 14765695186) (lf 1117028512710705334)) (node (node (lf 7896026205551422750854) (lf 9150503880653881835548) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033730115) (lf 882780298318872584) (lf 5033730115) (lf 5033730115)) (lf 6241755165) (lf 3309863)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (node (lf 4899528773) (lf 7453232280287582666764) (lf 4899528773) (lf 4899528773)) (lf 107598678076773038304280612) (lf 3424615))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 9463472261) (lf 9463472261)) (node (lf 3288719403) (lf 8265042167208377647162) (lf 3288719403) (lf 3288719403)) (node (lf 14027448523) (lf 909828290536620064) (lf 14027448523) (lf 14027448523)) (lf 15906676909)) (node (node (lf 1695879) (lf 102265050841116) (lf 1695879) (lf 1695879)) (node (lf 1515703) (lf 8265123241897275113548) (lf 1515703) (lf 1515703)) (lf 1108007568553951430) (lf 210014640652382)) (node (node (lf 85232590957989897410068490) (lf 9150593952646429409308) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 7453205256490795139080) (lf 55531042086981) (lf 55531042086981)) (lf 6376087639) (lf 3424567)) (node (node (lf 11208532131) (lf 136354743648356) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 720658405899026452) (lf 5436416009) (lf 5436416009)) (lf 57731273252903) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 8265105217603160948794) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 936849888971980842) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488510992432)) (node (node (lf 9731940489) (lf 7379517370382741323804) (lf 9731940489) (lf 9731940489)) (node (lf 104466155389082) (lf 8412724220483030745172) (lf 104466155389082) (lf 104466155389082)) (lf 696393) (lf 3178761)) (node (node (lf 15944730714125) (lf 12214730806) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8560226073697495678984) (lf 117111747289221) (lf 117111747289221)) (lf 6510338141) (lf 3260743)) (node (node (lf 15369281669) (lf 900814490990870572) (lf 15369281669) (lf 15369281669)) (node (lf 1044949476249747592) (lf 909823886718533652) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 131407143297191) (lf 3359103)))) (node (node (node (node (lf 286731) (lf 12482723851) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 1116987273641852972) (lf 11611234467) (lf 11611234467)) (node (lf 100344827939107644646129676) (lf 936849887629803542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 128108608659657)) (node (node (lf 81000833945388945089052676) (lf 112157702848523) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 8265096218100487585864) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 1044949475108126800) (lf 14698586323) (lf 14698586323)) (lf 8121147447)) (node (node (lf 945853788618670227) (lf 8265042150715703230492) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819243169) (lf 765696606900404250) (lf 12819243169) (lf 12819243169)) (lf 990912328639266970) (lf 3195163)) (node (node (lf 4228112407) (lf 119860458373196) (lf 4228112407) (lf 4228112407)) (node (lf 118211393167559) (lf 6051225687487578062860) (lf 118211393167559) (lf 118211393167559)) (lf 15504023779) (lf 3440987))) (node (node (node (lf 1597587) (lf 15301640203) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 8412670160794827784246) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 7010528444612839030810) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 130857051963562)) (node (node (lf 647199) (lf 119856096477274) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 9150593976835685220424) (lf 105015777091735) (lf 105015777091735)) (lf 1761367) (lf 1153058410315186360)) (node (node (lf 2214780937) (lf 8486457122796149047324) (lf 2214780937) (lf 2214780937)) (node (lf 14161584323) (lf 999873890375335944) (lf 14161584323) (lf 14161584323)) (lf 14832853149) (lf 3244331)) (node (node (lf 6509830173) (lf 14362214486) (lf 6509830173) (lf 6509830173)) (node (lf 57729796874311) (lf 882806691430170636) (lf 57729796874311) (lf 57729796874311)) (lf 130307766132933) (lf 3162479))) (node (node (node (lf 13221601413) (lf 918828887084204043) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 7822338323837052616762) (lf 3154468903) (lf 3154468903)) (node (lf 13893198023) (lf 7453376406470775062560) (lf 13893198023) (lf 13893198023)) (lf 62129856897103)) (node (node (lf 7600842271574581133446) (lf 117658213859356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638710399003) (lf 1008918474234003532) (lf 34638710399003) (lf 34638710399003)) (lf 1108007568553853078) (lf 2105593)) (node (node (lf 120407060603027) (lf 112161729380396) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853827) (lf 7453277314084833198088) (lf 117111478853827) (lf 117111478853827)) (lf 123710025195727) (lf 3506491)) (node (node (lf 11476983971) (lf 7822239236948668891180) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147973) (lf 1044917583901540372) (lf 128106595147973) (lf 128106595147973)) (lf 108203214782563847118569510) (lf 3449251))) (node (node (node (lf 900799099506311300) (lf 981884783653765174) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715651750) (lf 9150566947541339553850) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 7674755355251759988778) (lf 114912858317001) (lf 114912858317001)) (lf 974931)) (node (node (lf 10805715081) (lf 8264961085922410414108) (lf 10805715081) (lf 10805715081)) (node (lf 4094124061) (lf 1026937270790029396) (lf 4094124061) (lf 4094124061)) (lf 991329) (lf 3326217)) (node (node (lf 85837127663780156267462668) (lf 117660227125306) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 738667307118788620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6510223393) (lf 3195211)) (node (node (lf 10846928735012479320070) (lf 9150503889449974857772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 909835981346619412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8781695141208057757862) (lf 3539327)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13690830859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 9150422830154240180278) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793849541) (lf 6272613645666841002010) (lf 121509793849541) (lf 121509793849541)) (lf 128108541542600)) (node (node (lf 112710479126669) (lf 1008922874092453972) (lf 112710479126669) (lf 112710479126669)) (node (lf 12349489316) (lf 9150539933640156676168) (lf 12349489316) (lf 12349489316)) (node (lf 14430134467) (lf 7674737355146901635140) (lf 14430134467) (lf 14430134467)) (lf 7986798647)) (node (node (lf 5838921751) (lf 9150485866255372320796) (lf 5838921751) (lf 5838921751)) (node (lf 17248428193) (lf 675614712372822024) (lf 17248428193) (lf 17248428193)) (lf 6241869909) (lf 3490077)) (node (node (lf 10805829783) (lf 13691125836) (lf 10805829783) (lf 10805829783)) (node (lf 127008023109831) (lf 828747003226963980) (lf 127008023109831) (lf 127008023109831)) (lf 1892579) (lf 3342687))) (node (node (node (lf 872488965) (lf 15436177510) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 9150548930943806783542) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 909828290133966874) (lf 6376005711) (lf 6376005711)) (lf 7584194605)) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 1117002666804641864) (lf 105015642841239) (lf 105015642841239)) (lf 52232641372183) (lf 892989)) (node (node (lf 270357) (lf 9150548916650155622428) (lf 270357) (lf 270357)) (node (lf 15235342531) (lf 7231799291609604079624) (lf 15235342531) (lf 15235342531)) (lf 14832804045) (lf 3457325)) (node (node (lf 10805813393) (lf 126458467762266) (lf 10805813393) (lf 10805813393)) (node (lf 57729259986953) (lf 7231979437793722482700) (lf 57729259986953) (lf 57729259986953)) (lf 1062977070778040516) (lf 3342703))) (node (node (node (lf 73735) (lf 963864887586111532) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 918836586081779770) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 7453340379872779288612) (lf 16040714439) (lf 16040714439)) (lf 16040911023)) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051482) (lf 1117004865827897420) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 712789) (lf 3252619)) (node (node (lf 6862900449933387776138) (lf 125355869110316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377182403) (lf 936849886690279432) (lf 125908377182403) (lf 125908377182403)) (lf 122610245099679) (lf 3277119)) (node (node (lf 15235113123) (lf 7379535393577343860780) (lf 15235113123) (lf 15235113123)) (node (lf 128106595147913) (lf 909811792090447892) (lf 128106595147913) (lf 128106595147913)) (lf 131407277777063) (lf 3219847))) (node (node (node (lf 1138699) (lf 918836587893719098) (lf 1138699) (lf 1138699)) (node (lf 11216124826914795126800) (lf 9150593969139103825978) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085524113) (lf 909828291610361904) (lf 123709085524113) (lf 123709085524113)) (lf 2023635)) (node (node (lf 14027071633) (lf 7379535384781250838556) (lf 14027071633) (lf 14027071633)) (node (lf 4228341791) (lf 8486511197877514797142) (lf 4228341791) (lf 4228341791)) (lf 50033349713947) (lf 3293453)) (node (node (lf 120957017759898) (lf 126456320278586) (lf 120957017759898) (lf 120957017759898)) (node (lf 8412670172896167501956) (lf 101164465160204) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 123710025113761) (lf 3457357)) (node (node (lf 127005875364007) (lf 954857686519414828) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 6272586621870053474326) (lf 13758980291) (lf 13758980291)) (lf 1908841) (lf 774704907143184412)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 9150485880549023481910) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8191075029336124031002) (lf 114912724033677) (lf 114912724033677)) (lf 16040878283)) (node (node (lf 112711552835717) (lf 1117009265149542484) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 9150548940839411433544) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 8560289160376162697290) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130743)) (node (node (lf 819742003734659206) (lf 8265060165114212745244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140750240481440) (lf 747672307484491784) (lf 140750240481440) (lf 140750240481440)) (lf 6510321741) (lf 3162407)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (node (lf 8486466157489772093574) (lf 7010483400919983849484) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1859747) (lf 3391845))) (node (node (node (lf 1409392645) (lf 1138800) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 9150593966940080570422) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 8191210137324945391642) (lf 7449731147) (lf 7449731147)) (lf 1941733)) (node (node (lf 1302667) (lf 126453166243942) (lf 1302667) (lf 1302667)) (node (lf 7010591510958326464662) (lf 954875278705459276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804653068487) (lf 2105565)) (node (node (lf 50031738724379) (lf 9150566931048665137180) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 8191029983444245594120) (lf 1613893) (lf 1613893)) (lf 6510338139) (lf 3244337)) (node (node (lf 1335331) (lf 15033303136) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 7674755338759085572108) (lf 7047028805) (lf 7047028805)) (lf 1062977070777794724) (lf 3457393))) (node (node (node (lf 1122439) (lf 1008900883859898412) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 8412670162993851039802) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 936849888703545382) (lf 53331750395977) (lf 53331750395977)) (lf 62129856716849)) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 5435957257) (lf 5435957257)) (node (lf 105015911211163) (lf 8265123246295321624660) (lf 105015911211163) (lf 105015911211163)) (lf 6510256201) (lf 3449251)) (node (node (lf 8043618172539877081226) (lf 119858981978166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377215173) (lf 7674728314962298044424) (lf 125908377215173) (lf 125908377215173)) (lf 1008928926708908190) (lf 3227973)) (node (node (lf 125905692565667) (lf 8486340038001930223660) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 1044923081459761172) (lf 128107132035209) (lf 128107132035209)) (lf 131407143526567) (lf 3441021))) (node (node (node (lf 614411) (lf 963880280480464968) (lf 614411) (lf 614411)) (node (lf 97318457409680) (lf 7822338331533634011208) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322158224) (lf 936853188446388286) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1728691)) (node (node (lf 1543675923) (lf 8043618171436002656284) (lf 1543675923) (lf 1543675923)) (node (lf 12819325103) (lf 8412724223781565628506) (lf 12819325103) (lf 12819325103)) (lf 12765561280206010400794) (lf 3260687)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (node (lf 47834057990211) (lf 909804095509004300) (lf 47834057990211) (lf 47834057990211)) (lf 1013431976714698912) (lf 3244369)) (node (node (lf 1035927981531652230) (lf 8412679162496524402732) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043708269824413548682) (lf 7674566193072293806102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66527500755017) (lf 981870490002604060))))) (node (node (node (node (node (lf 286725) (lf 1116978478823964700) (lf 286725) (lf 286725)) (node (lf 10994520702001000833034) (lf 9150593961442522431532) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 44535388872717) (lf 7453250300183650320406) (lf 44535388872717) (lf 44535388872717)) (lf 13282160193960349040712)) (node (node (lf 1155085) (lf 981896878281670732) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 9150503904843137646664) (lf 1466515) (lf 1466515)) (node (lf 5704933443) (lf 936857586492899398) (lf 5704933443) (lf 5704933443)) (lf 991351)) (node (node (lf 14161207443) (lf 7822320292945868685340) (lf 14161207443) (lf 14161207443)) (node (lf 12819308721) (lf 9150612004428334268512) (lf 12819308721) (lf 12819308721)) (lf 999920078253867210) (lf 3277079)) (node (node (lf 2080595991) (lf 13422690376) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 5682272791614206427148) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 1859683) (lf 3490133))) (node (node (node (lf 1335435) (lf 14630871130) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 9150503894947532996662) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 828753601236353050) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 130857723248810)) (node (node (lf 7527046286980976582794) (lf 1008926172627337306) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101717107957927) (lf 8412724213885960978504) (lf 101717107957927) (lf 101717107957927)) (lf 14295908548) (lf 2039929)) (node (node (lf 2214780949) (lf 7896161312436369653788) (lf 2214780949) (lf 2214780949)) (node (lf 5033746499) (lf 891787497707831304) (lf 5033746499) (lf 5033746499)) (lf 15101305051) (lf 3326247)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259987013) (lf 7453250294686092181516) (lf 57729259987013) (lf 57729259987013)) (lf 107598678076773038304034852) (lf 3457383))) (node (node (node (lf 11074084997) (lf 819749693805658123) (lf 11074084997) (lf 11074084997)) (node (lf 3288719399) (lf 8412616119798322495546) (lf 3288719399) (lf 3288719399)) (node (lf 14027448519) (lf 936849888300892192) (lf 14027448519) (lf 14027448519)) (lf 15906480301)) (node (node (lf 1433759) (lf 109961632350236) (lf 1433759) (lf 1433759)) (node (lf 16711622839) (lf 9150566957436944203852) (lf 16711622839) (lf 16711622839)) (lf 999917328870719638) (lf 210014640652350)) (node (node (lf 102815008792731) (lf 9150611967044938924060) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926681079912863791333380) (lf 8560009900915381501960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6376087631) (lf 3522871)) (node (node (lf 11476967587) (lf 15435956326) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874249) (lf 101165136265236) (lf 57729796874249) (lf 57729796874249)) (lf 61029808136231) (lf 3375481))) (node (node (node (lf 110510650499205) (lf 918834388870463542) (lf 110510650499205) (lf 110510650499205)) (node (lf 12819226791) (lf 9150548933142830039098) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 7453340383171314171946) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13577312604388730732592)) (node (node (lf 10805715085) (lf 7527091322972686172188) (lf 10805715085) (lf 10805715085)) (node (lf 102816283967642) (lf 8486511196778003169364) (lf 102816283967642) (lf 102816283967642)) (lf 991317) (lf 3211529)) (node (node (lf 18143888187405) (lf 136351656640566) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 675616911396077580) (lf 125907840311429) (lf 125907840311429)) (lf 6510338129) (lf 3293511)) (node (node (lf 1026915284114751620) (lf 9150485875051465343020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 111063023042580) (lf 1663051) (lf 1663051)) (lf 135805189808295) (lf 3383707)))) (node (node (node (node (lf 548875) (lf 12483387450) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 7379535399074901999670) (lf 12550774955) (lf 12550774955)) (node (lf 100344827939109294114897932) (lf 7453340372176197894166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136904835899593)) (node (node (lf 81000834017446539126980612) (lf 1117004867103031372) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 8412670170690432434248) (lf 12550824099) (lf 12550824099)) (node (lf 14295916739) (lf 7453367415764194721854) (lf 14295916739) (lf 14295916739)) (lf 974951)) (node (node (lf 5704491029) (lf 8412616103305648078876) (lf 5704491029) (lf 5704491029)) (node (lf 12416589985) (lf 999883787524096026) (lf 12416589985) (lf 12416589985)) (lf 999919527894007962) (lf 3277083)) (node (node (lf 6375596055) (lf 123158993305676) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 6125012663782550487052) (lf 127007486189767) (lf 127007486189767)) (lf 1876195) (lf 3490139))) (node (node (node (lf 1597603) (lf 15301959780) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 954863184077553718) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7453250302382673575962) (lf 1695823) (lf 1695823)) (lf 1941613)) (node (node (lf 647215) (lf 1117012563684425818) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 1026930673720262728) (lf 135802505339063) (lf 135802505339063)) (lf 6376054855) (lf 140754200477880)) (node (node (lf 270359) (lf 9150539909450900865052) (lf 270359) (lf 270359)) (node (lf 15235326147) (lf 1044909887320129544) (lf 15235326147) (lf 15235326147)) (lf 15101305045) (lf 3260715)) (node (node (lf 10625756950164884652048) (lf 136353804124246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535120453641) (lf 909828289194442764) (lf 44535120453641) (lf 44535120453641)) (lf 130307766132901) (lf 3244399))) (node (node (node (lf 13221798021) (lf 918828891312324652) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 8043699252721969889338) (lf 4228243499) (lf 4228243499)) (node (lf 14966972619) (lf 7453232293481722200100) (lf 14966972619) (lf 14966972619)) (lf 7584210991)) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 33539064422427) (lf 9150593979034708475980) (lf 33539064422427) (lf 33539064422427)) (lf 9076798001593970114710) (lf 2105569)) (node (node (lf 120409073885339) (lf 116559775957036) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907571876035) (lf 882806691161735176) (lf 125907571876035) (lf 125907571876035)) (lf 123710025195679) (lf 3522875)) (node (node (lf 12013854883) (lf 8043600165833586163756) (lf 12013854883) (lf 12013854883)) (node (lf 110514274869385) (lf 747682203089190932) (lf 110514274869385) (lf 110514274869385)) (lf 128108608643271) (lf 3473785))) (node (node (node (lf 109960357789828) (lf 1008906381418037302) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 8412724206189379584058) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 8191264189316566958122) (lf 123709085573321) (lf 123709085573321)) (lf 679987)) (node (node (lf 11879456905) (lf 8486322014807327686684) (lf 11879456905) (lf 11879456905)) (node (lf 4094009373) (lf 9150611997831264501844) (lf 4094009373) (lf 4094009373)) (lf 991305) (lf 3178765)) (node (node (lf 85837127663781805736230924) (lf 119859250413626) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412634141899923931268) (lf 747674506507747340) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 12986944728738600452128) (lf 3244363)) (node (node (lf 10847144907794593103878) (lf 7896161321232462676012) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 936859778536783892) (lf 120410416455883) (lf 120410416455883)) (lf 9076843046387410583718) (lf 1105931)))) (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 7822320307239519846454) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 828750302701420570) (lf 130305886871749) (lf 130305886871749)) (lf 1117020816129425608)) (node (node (lf 112711552868493) (lf 1026937272601968724) (lf 112711552868493) (lf 112711552868493)) (node (lf 1507506) (lf 8265105225299742343240) (lf 1507506) (lf 1507506)) (node (lf 14430134419) (lf 8560181070686570725444) (lf 14430134419) (lf 14430134419)) (lf 7986667575)) (node (node (lf 84023517546408279781031942) (lf 7822338307344378200092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465954111648) (lf 693629111150739464) (lf 104465954111648) (lf 104465954111648)) (lf 6241869901) (lf 3522845)) (node (node (lf 12819112095) (lf 136353133035596) (lf 12819112095) (lf 12819112095)) (node (lf 7896134315035445444742) (lf 7010456379322219577356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15504007363) (lf 3490145))) (node (node (node (lf 1409359877) (lf 917511) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 8265123229802647207990) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 936849887898239002) (lf 7449747535) (lf 7449747535)) (lf 7315693645)) (node (node (lf 1302673) (lf 1117015862219309152) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 8043735291414593568844) (lf 105015642742935) (lf 105015642742935)) (lf 122609976631495) (lf 761917)) (node (node (lf 172041) (lf 8265123215508996046876) (lf 172041) (lf 172041)) (node (lf 14161633475) (lf 7305586267904576503816) (lf 14161633475) (lf 14161633475)) (lf 14832803997) (lf 3506477)) (node (node (lf 15100813469) (lf 14630649946) (lf 15100813469) (lf 15100813469)) (node (lf 5436416069) (lf 7453340366678639755276) (lf 5436416069) (lf 5436416069)) (lf 1062977070778040484) (lf 3375473))) (node (node (node (lf 188423) (lf 981879282806915083) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 9150503897146556252218) (lf 7449600047) (lf 7449600047)) (node (lf 16040845519) (lf 7453250308979743342630) (lf 16040845519) (lf 16040845519)) (lf 131407076245678)) (node (node (lf 5435957261) (lf 10469900316) (lf 5435957261) (lf 5435957261)) (node (lf 11584825526706189451290) (lf 8265105231896812109908) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 794711) (lf 3293443)) (node (node (lf 8043492070650799079562) (lf 126455380754476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1044936277747367944) (lf 117111747322053) (lf 117111747322053)) (lf 1008928926708973774) (lf 3350935)) (node (node (lf 1351717) (lf 7822257251347178405932) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 765699900402040852) (lf 128107132035269) (lf 128107132035269)) (lf 135805324288199) (lf 3375485))) (node (node (node (lf 106507) (lf 1008908577555300359) (lf 106507) (lf 106507)) (node (lf 1369155862660497424) (lf 1026922977138868282) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1008921229322191048) (lf 936849889374634032) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2023603)) (node (node (lf 14027202705) (lf 7527109337371195686940) (lf 14027202705) (lf 14027202705)) (node (lf 4228309039) (lf 1008923971792142422) (lf 4228309039) (lf 4228309039)) (lf 12765570287955625001034) (lf 3162383)) (node (node (lf 990879889489084556) (lf 12483166266) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630279) (lf 855760899175251980) (lf 1630279) (lf 1630279)) (lf 123709890896033) (lf 3490125)) (node (node (lf 819750800901554310) (lf 9150539918246993887276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520779) (lf 828747003898052630) (lf 14698520779) (lf 14698520779)) (lf 62129454243941) (lf 819740903416971292)))) (node (node (node (node (lf 1597573) (lf 14362001419) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 7822338321638029361206) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323533) (lf 6272631660065350516762) (lf 130306155323533) (lf 130306155323533)) (lf 16040878251)) (node (node (lf 112711552966797) (lf 981902375839809622) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638307680295) (lf 8265123239698251857992) (lf 34638307680295) (lf 34638307680295)) (lf 1744981) (lf 16577781975)) (node (node (lf 963857191810515078) (lf 8412634117704157593628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 140749837828256) (lf 792708304429285384) (lf 140749837828256) (lf 140749837828256)) (lf 6510321693) (lf 3211559)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (node (lf 8486466157489704943750) (lf 7453205258689818394636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1876069) (lf 3424613))) (node (node (node (lf 2483134469) (lf 16643981319) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 9150611981338590085174) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 7453232291282698944544) (lf 6375989319) (lf 6375989319)) (lf 1941709)) (node (node (lf 1433739) (lf 1117019160754192486) (lf 1433739) (lf 1433739)) (node (lf 9076653869361651925142) (lf 9150539935839179931724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 122609976533143) (lf 1941725)) (node (node (lf 50031738740763) (lf 8412724189696705167388) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 8559964864919107715080) (lf 46734412161093) (lf 46734412161093)) (lf 6510338135) (lf 3309873)) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (node (lf 4899512329) (lf 8781559983183671934988) (lf 4899512329) (lf 4899512329)) (lf 1892455) (lf 3482023))) (node (node (node (lf 1237127) (lf 1026915279751708683) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 8486457139288823463994) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 7453340380972290916390) (lf 62127843418185) (lf 62127843418185)) (lf 62129722695729)) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 3288604689) (lf 3288604689)) (node (lf 102816351084699) (lf 8412697198885266473044) (lf 102816351084699) (lf 102816351084699)) (lf 8120967253) (lf 3482023)) (node (node (lf 1286173) (lf 123157516910646) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 8560172030501967134728) (lf 117111478853765) (lf 117111478853765)) (lf 1008928926440472734) (lf 3162439)) (node (node (lf 15369281699) (lf 9150422824656682041388) (lf 15369281699) (lf 15369281699)) (node (lf 1044949476249747652) (lf 909817289648668692) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 127008828350631) (lf 3473789))) (node (node (node (lf 1155211) (lf 981894679258415176) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 8265060189303468556360) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 909834889216999492) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 135255098540210)) (node (node (lf 1812111379) (lf 8486340029205837201436) (lf 1812111379) (lf 1812111379)) (node (lf 12819325087) (lf 8486511200076538052698) (lf 12819325087) (lf 12819325087)) (lf 122610379350171) (lf 3293455)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (node (lf 56630151012419) (lf 936825693675880460) (lf 56630151012419) (lf 56630151012419)) (lf 1153045214564941984) (lf 3293521)) (node (node (lf 8486322024707295297670) (lf 9150548925446248644652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8191075027137100775446) (lf 1679437) (lf 1679437)) (lf 66528037642341) (lf 1008892087766876188))))) (node (node (node (node (node (lf 548869) (lf 11543863340) (lf 548869) (lf 548869)) (node (lf 10994520702000933650442) (lf 1026915280557473836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114947140) (lf 7453277321781414592534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13282196222757368004680)) (node (node (lf 42334217805837) (lf 1008918476045942860) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 7896161336625625464904) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 1044943977549987910) (lf 6107619411) (lf 6107619411)) (lf 8121147495)) (node (node (lf 12013756563) (lf 7896107269240841109532) (lf 12013756563) (lf 12013756563)) (node (lf 12819308705) (lf 1117018059967430756) (lf 12819308705) (lf 12819308705)) (lf 999920078253867162) (lf 3293463)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 7453160222693544607756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 6913040483) (lf 3359067))) (node (node (node (lf 1597579) (lf 15033491552) (lf 1597579) (lf 1597579)) (node (lf 90673421238057828838834188) (lf 8043735279319965663286) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 7453232287984164061210) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130857723052202)) (node (node (lf 7527046286980775231620) (lf 1026940571136852058) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101717107957911) (lf 8486511190180933402696) (lf 101717107957911) (lf 101717107957911)) (lf 120960574963908) (lf 1693419988264583272)) (node (node (lf 1543675913) (lf 8265096193911231774748) (lf 1543675913) (lf 1543675913)) (node (lf 13356277955) (lf 909801896485748744) (lf 13356277955) (lf 13356277955)) (lf 14832853205) (lf 3162411)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 7453277316283856453644) (lf 40136939708425) (lf 40136939708425)) (lf 128108474425541) (lf 3309929))) (node (node (node (lf 13221568645) (lf 819749699509993516) (lf 13221568645) (lf 13221568645)) (node (lf 4228259887) (lf 900822187572265018) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1044936279357980704) (lf 14966989007) (lf 14966989007)) (lf 1957999)) (node (node (lf 1695903) (lf 112160655638556) (lf 1695903) (lf 1695903)) (node (lf 2039993) (lf 8412724216084984234060) (lf 2039993) (lf 2039993)) (lf 1108007568553951382) (lf 210014640521278)) (node (node (lf 120407194837147) (lf 102266124582956) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681115941660810297348) (lf 7453232278088559411208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 105784551419033653416149022) (lf 3359035)) (node (node (lf 12013838499) (lf 136354877866086) (lf 12013838499) (lf 12013838499)) (node (lf 7047028745) (lf 891795194289242132) (lf 7047028745) (lf 7047028745)) (lf 108203214782563847118798918) (lf 3408249))) (node (node (node (lf 79174032212100) (lf 954863185889493046) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 8265123232001670463546) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 7453367404769078444074) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 958547)) (node (node (lf 11879456909) (lf 7822239228152575868956) (lf 11879456909) (lf 11879456909)) (node (lf 855786745484361882) (lf 1008922872280514644) (lf 855786745484361882) (lf 855786745484361882)) (lf 8120967241) (lf 3227913)) (node (node (lf 85837127663781805736280084) (lf 109963645616186) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377182341) (lf 693631310173995020) (lf 125908377182341) (lf 125908377182341)) (lf 6510338081) (lf 3342663)) (node (node (lf 1368103) (lf 8412634126500250615852) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 114361557975060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 9076870068535266394310) (lf 3408255)))) (node (node (node (node (lf 286739) (lf 13422878792) (lf 286739) (lf 286739)) (node (lf 12550791339) (lf 7822257256844736544822) (lf 12550791339) (lf 12550791339)) (node (lf 114912724082885) (lf 8191291199919214952470) (lf 114912724082885) (lf 114912724082885)) (lf 1117020816129425608)) (node (node (lf 81000834017453136398098442) (lf 981901276328181844) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 8486457146985404858440) (lf 12550824083) (lf 12550824083)) (node (lf 14295916691) (lf 7453376422963449479230) (lf 14295916691) (lf 14295916691)) (lf 974935)) (node (node (lf 1237015) (lf 8486403079600620503068) (lf 1237015) (lf 1237015)) (node (lf 17248493745) (lf 630578715964833800) (lf 17248493745) (lf 17248493745)) (lf 1810525) (lf 3293467)) (node (node (lf 6375858207) (lf 125358016593996) (lf 6375858207) (lf 6375858207)) (node (lf 127008023060679) (lf 6272586616372495335436) (lf 127008023060679) (lf 127008023060679)) (lf 15369789635) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 15436144742) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 9150539923744552026166) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 828759098794573850) (lf 5436465227) (lf 5436465227)) (lf 7584194661)) (node (node (lf 81605370723245044590002182) (lf 1026943869671735392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 9150611991234194735176) (lf 101717107859607) (lf 101717107859607)) (lf 6376054807) (lf 140754200363192)) (node (node (lf 188425) (lf 8043744272225569259548) (lf 188425) (lf 188425)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (lf 15101305037) (lf 3309867)) (node (node (lf 10805829789) (lf 123159932829786) (lf 10805829789) (lf 10805829789)) (node (lf 7047028807) (lf 936849886958714892) (lf 7047028807) (lf 7047028807)) (lf 128108474179749) (lf 3285391))) (node (node (node (lf 882795696314450053) (lf 954857684640038923) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 7449468971) (lf 8265060181606887161914) (lf 7449468971) (lf 7449468971)) (node (lf 16040714443) (lf 7453250307880231714852) (lf 16040714443) (lf 16040714443)) (lf 13503521126143398363182)) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 1026932872743518284) (lf 34638576050203) (lf 34638576050203)) (lf 6510272597) (lf 3187075)) (node (node (lf 120409073901723) (lf 119858310889516) (lf 120409073901723) (lf 120409073901723)) (node (lf 117111747289283) (lf 891813890416492552) (lf 117111747289283) (lf 117111747289283)) (lf 123710025162959) (lf 3211583)) (node (node (lf 15235080355) (lf 8264961094718503436332) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035271) (lf 765696601867108372) (lf 128107132035271) (lf 128107132035271)) (lf 128108608643239) (lf 3506553))) (node (node (node (lf 109960827576454) (lf 1026920779927552054) (lf 109960827576454) (lf 109960827576454)) (node (lf 62125695672337) (lf 8486511182484352008250) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556937) (lf 8560199070791429079082) (lf 123709085556937) (lf 123709085556937)) (lf 13651122103079349665842)) (node (node (lf 14026940553) (lf 819740901605031964) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 8486484176279750525014) (lf 1564735) (lf 1564735)) (lf 1794139) (lf 3244301)) (node (node (lf 88521223397517) (lf 123157785346106) (lf 88521223397517) (lf 88521223397517)) (node (lf 8412670170696942895236) (lf 765688905285664780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 123710025212113) (lf 3342667)) (node (node (lf 10847144912193109417990) (lf 8265096202707324796972) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893214411) (lf 1071967769371164692) (lf 13893214411) (lf 13893214411)) (lf 9076870068535266164902) (lf 10469212171)))) (node (node (node (node (lf 1138821) (lf 14227767307) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 7896107283534492270646) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 7010483408616565243930) (lf 121510062301381) (lf 121510062301381)) (lf 136355080093896)) (node (node (lf 95118293049477) (lf 116555749425163) (lf 95118293049477) (lf 95118293049477)) (node (lf 1458340) (lf 8412679177889687191624) (lf 1458340) (lf 1458340)) (node (lf 14698569923) (lf 8560226106682844512324) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 118208171532435) (lf 7896125283639350624284) (lf 118208171532435) (lf 118208171532435)) (node (lf 140750240546992) (lf 720650709317615624) (lf 140750240546992) (lf 140750240546992)) (lf 6241869853) (lf 3277089)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 7453178237092054122508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15504007331) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1106032) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 9150566945342316298294) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 999900282681540634) (lf 5302214727) (lf 5302214727)) (lf 7315693613)) (node (node (lf 1433745) (lf 125351842578443) (lf 1433745) (lf 1433745)) (node (lf 135802505322647) (lf 8265096220299510841420) (lf 135802505322647) (lf 135802505322647)) (lf 122609976631447) (lf 1711431637323710524)) (node (node (lf 270345) (lf 8486484144393913319452) (lf 270345) (lf 270345)) (node (lf 15235375299) (lf 7453160220494521352200) (lf 15235375299) (lf 15235375299)) (lf 14832738461) (lf 3178801)) (node (node (lf 15100813457) (lf 136354072559706) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 7453367388276404027404) (lf 57729796874309) (lf 57729796874309)) (lf 1044961022799544484) (lf 3408241))) (node (node (node (lf 319495) (lf 981879286095626284) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 7896161328929044070458) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7453277330577507614758) (lf 1712209) (lf 1712209)) (lf 62129856913489)) (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (node (lf 11584834533905444192282) (lf 8412679184486756958292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 712777) (lf 3318163)) (node (node (lf 8043618172539944263818) (lf 11543642156) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840344261) (lf 7453340364479616499720) (lf 125907840344261) (lf 125907840344261)) (lf 8265145767599913156766) (lf 3547567)) (node (node (lf 1315075282931302404) (lf 8043618180232095678508) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912455598217) (lf 855771894291628052) (lf 114912455598217) (lf 114912455598217)) (lf 128108608413863) (lf 3391869))) (node (node (node (lf 221195) (lf 1008908577555300363) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 9150611983537613340730) (lf 11879702701) (lf 11879702701)) (node (lf 941365585509941392) (lf 7453340386469849055280) (lf 941365585509941392) (lf 941365585509941392)) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 7822257242551085383708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11732412989545260630046) (lf 9150593984532266614870) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 120956816408716) (lf 136351925076026) (lf 120956816408716) (lf 120956816408716)) (node (lf 56629748359235) (lf 882782497342128140) (lf 56629748359235) (lf 56629748359235)) (lf 141302345375905) (lf 3178833)) (node (node (lf 1035923583015338118) (lf 8043744281021662281772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698537163) (lf 7453178242589612261398) (lf 14698537163) (lf 14698537163)) (lf 66527500755045) (lf 918820095219302428)))) (node (node (node (node (lf 1204359) (lf 14362435670) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 8043699250522946633782) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 6493992588950267789338) (lf 130305886822541) (lf 130305886822541)) (lf 16040681643)) (node (node (lf 6346382602072256233604) (lf 1008923973335646294) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 8412697192288196706376) (lf 34638307581975) (lf 34638307581975)) (lf 102762974726246480931749908) (lf 16577781943)) (node (node (lf 963870385950048390) (lf 8486421093999130017820) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 101164196724744) (lf 1597507) (lf 1597507)) (lf 6241820749) (lf 3227943)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 8191075021639542636556) (lf 1646665) (lf 1646665)) (lf 57731139018789) (lf 3457381))) (node (node (node (lf 4630618117) (lf 16644104312) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 7822320309438543102010) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 7453250305681208459296) (lf 7449731143) (lf 7449731143)) (lf 1941677)) (node (node (lf 1695883) (lf 136348770959472) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 8412679180088710447180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135804653068439) (lf 17181802716)) (node (node (lf 85231410240267290920763402) (lf 8486511165991677591580) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 828747002958528520) (lf 55530505183301) (lf 55530505183301)) (lf 53332690001951) (lf 3326257)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 8560289126291302236172) (lf 57729259970569) (lf 57729259970569)) (lf 61029942616135) (lf 3359091))) (node (node (node (lf 1368199) (lf 1026915282369413164) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 954865383100809274) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 7453277332776530870314) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665)) (node (node (lf 5436088337) (lf 8486276978811053899804) (lf 5436088337) (lf 5436088337)) (node (lf 104466155454634) (lf 981901274516242516) (lf 104466155454634) (lf 104466155454634)) (lf 794709) (lf 3547567)) (node (node (lf 18143888236565) (lf 125356540198966) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571875973) (lf 7674737322161552801800) (lf 125907571875973) (lf 125907571875973)) (lf 1004422578034032798) (lf 3211591)) (node (node (lf 11611185285) (lf 7822320301741961707564) (lf 11611185285) (lf 11611185285)) (node (lf 936859236700815496) (lf 909818389160312852) (lf 936859236700815496) (lf 936859236700815496)) (lf 135805726941383) (lf 3506557))) (node (node (node (lf 1269899) (lf 1008916276754251848) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 8412634141893413404744) (lf 1499315) (lf 1499315)) (node (lf 1728595) (lf 936856486981271620) (lf 1728595) (lf 1728595)) (lf 991349)) (node (node (lf 1812127763) (lf 837755300114546716) (lf 1812127763) (lf 1812127763)) (node (lf 12819292335) (lf 1008926170815397978) (lf 12819292335) (lf 12819292335)) (lf 122610245066955) (lf 3326223)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 999876089398591500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9445746397716005126304) (lf 3342673)) (node (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 8560009908611962896406) (lf 44535388921925) (lf 44535388921925)) (lf 62129454227529) (lf 1026906486276390940))))))
set_option maxRecDepth 524288 in
private def p24586 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300610c81c11bbe300401e81d69acb02dc32a4d3b853e070403c8057048e34ec5cb82191ac934ee14f81c100f2015c12382cf1a7537e61238c55184e300c5d18079030e0b3c07f8219040a1cbc3c8870f027e058c5ef4b37966e2d5c0978c0c966f37f46fc829f166e04d45e44df99bf22d045fb812717a537f65a3812f18050e76030839c9bf3094402b80771bf20b3c0e08d3b840e1cac3e1871f1a7537e66fc8c049bf71c341034df9825e2d226fbc55b0aba37d6248850a9b2f18fc11d470d9b2e1c323a8c25100ae061c6d187511a7537ce35d83168ea31c7c3e187509be30a7c60449f78a7a27da3b7c7550edd36360098d8d0e4537be03f819d1bad37b602f8193055e046a6f5c0f104b209ea6f4c1930195379e1c784c89a8303b46a04de580b6011403546f5815e196c37a87d10e6e09d237dc6fb015d378e0218cde9bc3010c02d8d6e9bbf011466f4d05808a34126eec0431a09376e1e9806a9bb303d422280ca9baf03d46eac447019537466e8811a9ba7017408e8dd1803234a2038c04700e1373e32d84649b9b1d743714dcb842a09c26e4c3fd08ed371e19283ea9b8b19fc6514d4d9a9a02ba6e1c24b1a751dae3e9876a9b83020412b80ca8ec3014c05786f50fa21b8c03180051a791be605786f50df21f443e186e30ec20dfc0038062998f331c0ba4dbf80be09640654dbd8772118a6dbc18700ee36da6ddc0b9019209ea6dcc7e70d8536de07f829f0e0536d62ce81e49b4f036421b8da69b6310bc02983251b6136ce0298db1875a0e026d6cdad015d36be3bb84649b5b1be46b880628dff1bfc0574dab816a031413d4da98ad2366a6d3c3b30da7014c3694da58dea02ba69ecd3d03d9368e16782f69b4315a42344d4d9a9a07ba3a9c7af0ea5367e3c8872e8eb71f0c3ad47678eaa1d9a6cec6f7015d333e0578ccf08c5366e0578469199f333c37a4201859e0802696c05f1a59366603c82009b0f19fc6c347498fb21d226cbc7af0e5936561018d938112364639787910de5359e03e80e7045e359a36bc6d70efd363e0ea82969b1b1e4436a4d8b84b207d26c4c6a70d6e1f1c3ec87d69a5b09646964d878d0a1a9a6c2c22f02f11e263ec87888f931f2c3e44cff8dfa02ba3c1c7d90f051c9e3938cff04e135966b28d3a9b0706d418d4d818d1e14f43634d7f83360c0a6bec5f7196535ee13e82f105a535e622480ca9aef11542ad4d3f80ba067c69f4d758fa21c9a6b9c7c30e3d35c63e186e69adf038c033470380aa02bc38181148e8f1f943a34d6d818e0c0a6a8c7291aa209ca69bcd3704e532de33786b7196e1efa6b5c7e30d8d35a633f8d210fc71adc65b87e29acf012404f4d6584061c746b1c7d30e5135366a6871e9ac3015c6ab4d4b82fa0584057808b0dea1f4437646d98ece1b5e05786d90dfd1b3e38d87230d9e1b5c37187651a95357e37c80ae8da702bc37a86f90d9e1b4c37187611a97352c0314d5d864202bc1c086f91ab71f0c3b04d598e461e443b24d57838207b26aac32509660e1a6a9c04519b535463e987389a9f020c22180ca8e071c0c6a6c7c30df11cf636b873c9a97001c1c04d498f5e1c326a2cd450e35351e3e8871a8ebb1f443ae470b815e1c2c3e986f682af01fc0ab47058e0a1ebc3904d458fa21b8a6a1c6d70e45350602180669a7f0aac08d4d3d8e4602bc36b86fc82b701fc0ad4d3b838207aa0adc10102b534e61388d37815e1cdc3e886f49a6b255c2fc89549a6702d4698c0b7060534be02f82651a5b070c0fa47bb80b601b236ec6dd0f7534ae02380689a5303ac0334d2780fe056a651c685194534961aa87458a66128236fc6df0e89348e0e681cf0cf9059e09d81668dc31f1437087e31a431a143634d1f84fe0a5268ec69b0d960b143564d1b838a01240f24d198912128a68bc6910d8d34562448d138a6a128a3a0c7e50e81344608982a28f831f04337474b8f1a1e5c3a547878fca1e1a36dc6db0e860a8a687c26104253436299864106c2108223ec63d0a520fd4210447588ea02e423e4d0b8b661af42504d09803200ac1b54d07897a12d40854d0580b603b40334ccb865e332a681ccfb16c60ebc5af4d018e3633fe3e8873699fb02e406381b899f70f041d48b6099f31d8c3d7870499ef0e5c67ac5cd0baa19f2679c281052533c605f80c3005d33be31786810b4a33b635b879d0f961f6a0e3c1c7039219f2262c69d098a0184225839699d70184225839499d311540654ce78a5e109a672c6710cee131a671c1970aad338636586ae8adb14ec2b64cdf81d6337602d806699b7016c1ed806a99b315cc223847a99af186430986970cf9335602d80ed00d5334e02d83d900d533463ae8ccf8fa21dda666c25d0ca9332e041844b07f5132e2658673098915de2bb85750d7d33262b8856f0d7d3306041832919811566222806107920c9c1cb45558ab2031c2aa4cc7832e15cc662c4470ab5330e02d844507a20e5a034c05b01de0f5c0344cc1881e110c1fd4cbf888a0f441ca4cbd83c607740174cbb8c8a32e629b86be996f1f943ea4cb58396084a659c67f0d4e168c658c7c70f371f643cd4caf8d6e1ccc3de87dc995b1914655c52f0d7d32a633d8294994f144427b4ca588da11cc0654ca38d4e1b143e28ca18fca1f8a64fc6770ce617b42f3826703e93276246848f005d) (q (ReplayFast.packedGroup 6 0xe0e02c8382870301641c0408980ea02221f3c07b07cd0dfe02c837e870f01641c3438580b20e120f8c05703e107b602b81ec83df015c0f7411580aa04521f4c07b07d1022e03a808a811f01d4047449f8d06127a103c079040d0fae03d83ea8d4f19fc353420580f208122d2c6810b49168634085a08b471a042d147a78f961f023d1c7cb0f451d0e3e587428f3b1f2c3ce47238fb21c8a3b8c7d90ee11cc63ec873080271f0c00947198f861c623cbc7d11b491da63e887aa8eaf1f443b4474d8eae1d3238ac7570e291e563cb87948f1b1e5c3c647858f2e1e123bac7970ee91c4e3cb87128f4b1ef43d247738f7a1dca3cfc7bd0f3d19be3f2866e8eab1d543d947938eaa1ea23c8c7550f251dfe3aa877e8f1f1e443d847598f221e9a39cc7af0f1d1c5e3d787168e5f1f4c3ac46b78fc21ada394c7df0d6d1c8e3eb86b68e3f1f5435b471b8fba1ada368c7db0d6d19be3df866e80271b4400946f7859e061c12682f68dcf015c6e146d580be362a325c6990d590fee0408d0e8737018465f439981e633621cbc08307f5029e03e80a6814701f405141f580be07d20fec05f03f907e602f81f883ef017c0fb41fb80be07ea109c08104250e560408cb486fb01841cb411b80ba046a090c05d0241048e02e812280df016c03740a180fa028204fc07d013d029603e80a4823f017408f411d80ba0472035c05b00d5055603f815482a701fc0a9415980fe05621bdc06107310dde030839a815f01841ca406d865e33aa034c04519a9019e0778d52806b01b401a8c5d18ee30e46328057048a01dc0e08067189205f406e8377176a08640b082030e521cbc3e987910dee1bcc0578089006200cc01f806916ad0dde0338c490e362d5c0988be880cf31940e08c3900ee31dc1228be900ce2ed406982190076058c6ca406797d2019c09a8b5680cf01741bd403580da019c32580351862315c62f8ba700ee061c12882cf0382081c39787910e1e1c8c6038d6e806b091c01a8377184e2e5c6168c1900ea08640e08bf686ef0df41bb8cab16910dde03b824700ba0b3c0e08377040e1ca43e9873917b22dec10c8b8686fb01dc1238c55168e30f45d182cf01b2058401982190da900d6606824700f200d46138b41172e070406c82190e4d00d60c9824700ba061c1678d930236091c03c82cf0382081c39487d30dee1cac3e1871f0dce1b4402b8187005603e43a78da301b202bc6ab842d0b7a2fac0b180350026018c1be839f072e2ee25f5c5bd085a2dec019801300c60df41cf839717d5368e59381631621364e03c8ba317be086407e8163040a1c3409f464b80da192c6188c5718be01dc0c382cf04a20704103872f0f221c3c6b28d6f98822f8c03b80fd02be04fa6b2c05d0326046c00c80f9191d192e033864b181b30345a44cab987e04c45f04c4b8b3200ba606c13517c11cce3de87328c97019c0368cab1aca192c5a08c1917df04c45e9464b80ba192c1bbc24700f2070416782070e521f4c37b872b0f861c7c37386d1030e015c07e874f02be2d0c06c8035015e355c0098063085a16f418f8377073e0e5c625464b848e01e40e082cf040e1ca43e987390dee1cac3e1871f030e015c02e8b2701b202bc6ab8275085a16f43258bef0caa02dc0628c0d023535965a38c3d1a7704c45ef4cab80ce01b465581c10326091c02e811b003203e46478d2997a604d45a04c8f81ca01f43a7815d191d32ae0338c91968e04d45ef4c8f8142027c04681b8991b1b346554c0d81f200641678079048e01f4103874f0e5205743e9809f0e72372a033c06d00ce30c462b8c5f00ee061c16782510382081c39787910e1e1c6c5d38723180e31040b0874f01fa2f8a603c05d0326046a391c07701f204fc0b18be280cf01b439180670dfa30165f08133187d3006219843d18d60f446344bf98d321aa2033c24700f2070437e871b00ce2e5c60c821917ef080c39487d30e722e1a5decbf702c2057c5bd4067848e01e40e082cf040e1ca43e987390dee1cac3e1871f030e015c02e81ed0b7a2fe410c8217173a2e8406e8275008a02bc3248067085a35945de4bf9848e01e416782070e521f4c39c8b87173a034c5fb8079059e081c39787910de61d3c0018088970f091c5c34bf7973a058c5ec4b8781ba09c2393c72704052cde10c821717411d3e03c8187059e37ec09f4723848e31546138079030e0b3c37e8c3d01ba1c6c5d1821902c2081439787910de61c3c6fe471b808601746b746fd80ba064c6e846d59b260812046c6cd195901b659b808d18ba31dc61c8c65181a015c1228077030a070436a8c4901ba37845da821902c2080c394872f0fa61e4437b86f3015e0224018803f00d3323402d806d00d20f346488431191d1b566f18bb50daa377c62946d5848a01dc0e0821904061cbc3c886f301a600f4044816317d10dee0218d28811b02346188c5718be301c03b8187059e09440e0829f040e1ca43e9874f1b4502361238de11bf22e1c6168c05174a01dc0c380ff053e02346278ddf025a30fa046c0d300ae016c0de8221007a07ac391871b0f221f4437e86d50de61c1c39b80af0026023408a8273063e0dec22c84ab18d232fc6354b87848e01e40e08d3b17ee2e1c0c382cf01a60864103872b0e5e1f0c3c887190de61c3c6008bf902c237f60448003027d) (ReplayFast.packedGroup 6 0x378c66f8ba50616005c018804704e201bc6328c6704a2061c202808b0dda1e5c2168c01086a31b463881971769033e16082cd0e9e035c0678b9d056604d45f242b38fba2c44159824b060e1f7c3f0474f859a00cc5a8874f1682306402d80d11a822e5a3a7cb51059a0b0401981c10e9e2e8402d8d41177a0c14624472d895e0452166c2cd0e5a2d5a2efc59b189517662ec85df0cf92f4e277855e96af04d45ab4bb584ba032a5abc13717b11cb616687dd00660b04185830d038231e466c830d18f2070412582cf040e1cb43a9818705ee0a6c6f88be50326046c07e8019191d0b3616081c100662d44166874f16812d0e29a86be8e9f2d0c6418b56859b0b04125803317a6341412581c10e9e0b325d0cbe50266310a3a7cd0500b635045de874f060a2e82166cde1177a2eb41668c5096a300cc1868b5100660c34619803305820c346f0830b19b52e865da82cd18a51d3e3a78ba101fa0b345bd4ba38ece0dfa160cc910066341462681bf01da309c5ef80fd058230f4092815f18b2300c3a78c7318b90b060198d05189a2f7c61381bf1bc62e8c160830b18b934f66a281ec8fbf070416787df1ac934ee222837c995712242504233846632aa694c30f0d7d312669480fd0e9e2ed40688c489a532f640688b7a9a1f09fc1494d0385920c0a67dc451073933de1e5837c97bb01740cf80ca97432e841608bdc99d7068408d4ce98c7a18a266dcc79038233665d682c117c9320e1828b5098e734fc630c01919b930862c685b297a730646ee8b97184205945e94c21859a34146104c4184ba09ea5abcb570e9e03f45934be980ba37a25a1cb4302be2c9a5f1c5330d7d2ee617e80ca9697096c0d18dd6811f068c0474b498caa2c262c986288e5f1224692470d8ad6118a01ac4ab023900ce01a803318e51bce32786078eaa1c92019c035006631822d4c32b06dd11660f680110701081622a8bba83af09142e086590c9d023e1348ce8807f16343144033806a30cc10281c1048a023c10c82031b3e034c03c8057006a075c0be8161169633fc0198031007e2d4463e8d2b191210c464183cd0f75023e01a8c33006a2eb40eb80351bc2023c5a8440788a202ba047c13117c900d601a808f060e31040998be2859b086c5f441418b5219f2019c033019e2ee2047c72f040a181c0478245185a2e5c0e08bd301ba059401d8b48811f023c0998be0811f05f403b80dd048a015c0e08cdb0006336410c8161007600fc101870d0e5a358c6cf82cd1a9236743798141011e145406e8219038209141018d9f0de6023c62f84590c62101c3b98b090e35336e0e08245169633660998b7a99ab03bc66d4cbf87b21eea61fc53309452d2e06e8161169308645dc4607806a181c01a81d7060e30fa102cc27040a3152397c0351bc21cbc5a583071692310265ac445015d2d260988be28e5f378401a872f16922f841838131187d08d611a86be98ef1d1c38f4c39864e0daa5f7c02d06d92ede0e381e48e5f37843978bb717de2d025dbc72f026e2eda397c03503ae181e1838c18868f07b438e87250e5e1d9c3c98347070613443034c09896604525e4c7971b5d2ede5db81d6977709a432a4bb79bc204cc5934ba785020b92159c13516f5075e15981d7173b04d45ec470d827e1c3410342b383ae00d41838be5024e30240ca872705660a52588c13516212cde6b88062962304bc5e44727974e046a0ebc2050382090c61c81d7173a08640698c7683af1c9c07080d316222eec6958bb70382090c6ef8b371742080c02081d6995710740514c778406367c3798b9d177a31dc5ec47278382090c3938b110432080c6cf86f31622368c63b8b268e4f377c39347e584d2114c0654727838201e43f2872704322e8263bc03b011130e661c8de11685317e1218d510405315e3178722987300d46f0830716a130c631e86be974f040c14a4b478b5e0dba102c205187a2e9c69d8b4697ef0c9c1b64beb81d2106c0514ba7840a30f46f08ba302c22e9a5f4c03d037e2ee60448d9104052e9e5d1821902e2365c46047e580f2085c0df87268e3303cc0dc432b865a0cac33e4221809208d420f80a2840b3164183803483af1cac38c81d6806b00d410282211862317c63b81c1049a0b3c3efc29b174d0b060b182c0844308843f28c04844300d410287e50fbe2e9414d8221181909c60b18be0844308846ef8c4e8443034c12281bd044207ac6a3873704e11f9610281c1048a1f7c01a829b0fca2e5c10c82030e5635cc37347e5838209143f2820704060b3c10c8bb48fbf081401a829b0fbe31dc618875118bd2e9e10387e58e5635cc0f547df9bc230341028de1006a1f7c5ab87e1826a2fa23efc29b03820914373871d1ac6081c1678d288fbb04d45e942c181fa1d3a15dc2bb0cea0b0237bcd590701081601a829b184e317462a8c57059e09343ee8ba30432081439687530ded1f766f08c908e4f090c39347db80ae34f23ecc0571a991f5e0688d4a8fab018467b47d380f6369a367c0590d9d131626284c68e9f09343a7420180f208023e8c0db1b791f2e2198da08f87091c13a47c180f6371a3dfc2511b6d1ef621c8d548f6717cc68147b180c2376a3d7c0611bb11eae2188db28f530f0c67d406380a6018a09fc077027d07ae02b81ea840701e4101414180ee05020a1c0770285))) (q (ReplayFast.packedGroup 6 0x2e645c784e51125214e04180810c6e214601f87fe909b14dc2134849817e02f404180810d723802423c6550c55201e32386c48fe7020c04088bb0b2618ac32382f10d891fc60418081007d086e423821b10a2201c3f984dd10b61b34429885109ba21343f8852105d62122429c85b0a420bac2978c3d10932fc409d8de909a2214a403cb8f09ba216a10dc84702be37c45c68857100e14d429687f30276086a403cb8d10ae020c03e807f179a1fcc09d8b9318662fd408988530912086c68584ed025e212459f8d2507ae21342008c3484371fcc05d80b100fe216c0dc81ab1829057e6f8821b101a057c4034bf18cfe217a5e0c429084e11bc1b74b9586aa11ea42fc6b70e9a35ea3f8c083010218d401f885e82bf20245e780bd004a07d418683051782057c3f8416580fa02043218e0282bf057c5ca82cf02c92f3e03e80811b2d2f0603e808100fe05c40bb830d0d7a08ea10dc21b10192e6603e807f172314d40bb4b8f80fa01fc6084b8b8d3a379a412c52d1a31207e3c78cfe903319fc1788ca282cb01f403f81651729086e10d86bd042a2fc210dcdf1058e210c10a8b8f061a0c1c40c881f04362f3c5c5481f817a00940fa808100fe2fcc6118c2b053e202240ccbc11722020c3f8813b104a0b045c6881f09a620625c8c0bb016206e25c7cdf1058e210c5e08b991722085405e80b1179e09ec5ea8083010202fc05e8b8f1826305e31e8e0098271fdc09d888497ab02fc05d808300fe37d42ae8508979f020c00b8081004a2f3a5c8c2150106005c04080251722305c10d8b8b179f00fc0f24b91810201fc5f9808100fe304c0928bce843701f403f821b042e2e425ccc6cd042a02f405d80b104f60586181831a82bf0204703815f02c2058c5ea415f9c0e01f40408b6f02be2e625c7c8250fe201f4040807f0276021c5c58b91042e2e3a60bc21517a12f0603e807f1782304629881b502e92f065e6853517812fc604180170102009460b4bcd80fa01fc0bb4bc189ca13ac44948898106020431b8888971b020c03f852717191a5634a8d10971701f4040807f1716307410c8c1e971b122c2854165971a0a7c5e08bf102ca2e125c6c07d00fe30445e681651719383638d86dd0cc12c2e040807f05aa2c2c63b4e0b810e2212704c71b0f3e1682703c07d010201fc5c78c1302ca2f3a702c2f110d5380e0f0823c9c032d2431347e38fc61b12444c03f111137a604188570582216a60bc03f0c5207945ebc679052d2e6e2fe883a972b01f403f8b951bd22f5c0b18b9a8db71b6c3f44b95972a305a6ffc13b18ee0b4a437c083010218dc4374dfd88f6109a6fdc53905e235a26fcc53b09ed37d6041807f1be921be01f886e9be3008c05d811a97a302f4058827a972b2f440b28b949bd3057c0b08b7492f7097c0e581f6867f09646ee41d3933a262419f897a83a307440e9867c9bc701e41218cfe9bbb070c0fb4ddb8aba02d423c4cf7864e33da6ecc5c50709375e03d84390f2d375634686c49ba303c46e6c1950195372e22284769b8f095c6e34db5842a36d26e3c22b1b8707141094d4d8c5e3532658c5fd0b4a32c43534da580ba36926dec5311a3136de20083ff16ed36ce3318daf8dba1f326d3c12f16c9369603084ca9b3303cc0728b7c9b2308640448d911b31368e0408261019536866658d958c7a189207fc26503e903ee07d80ff16cd364e026802e9b1b165434f867c812b09e432280950475362e12181bf042e080a6bfc43f0b7e0e026b7c0c9017207dc00d806a9acb196c13a4d5983320404091437388960dca6abc0e70145355617c828705bd354e29b809d02f1354612d830296970c745a585829a9b161c2d14d4b8d961afa6a2c52d0d7d35062968c029a1714b42504cf98922141a66dc4a10cee16ca66cc48b1a49334e074847886e70cbc1be436986d200741b94c9181d2028a647c32906d5320e33c85b898f31b2435f4c738a4e122c2514c718916129a637c1e1052d31b6140829698bf14a4342858d07ea141462f862298d70d6c634c4890949319e1ad84a898cb1b342bc4c5f8c8e14e43614c5d8502316610682e498ab16343114c538d9a06d418c4c5185de0b82627c52907ea1412626c35b1a1513e629d84f89897117c3188408989316442c7802e9887122c2824c018a26300261ec62d0d7d30b61068624984f083416f4c19841a303614082de980b01ec03a845f0811300e36686be85af09f417882d69803120c27d4be584c20b6c6bf4be180ae1d946ad8d431abe002c0f64bdf80f610ec3cb4bd98a52142a5dec04b01412ed61c08dcd00c52e960cb80f31ba91ef602a84b30f7a33e408a4ba182ca02225cec24705ed2e5e01c80d9077e018a5abc5930c452d4629881789683010c0504b118202301a3f0c1990202054a3efc6450851160632b85bf0c9d15ee2c086bb0af51f7612d827a8e9f03b4376c04719a5101e0cc811a859b16bc1b8852709450b0624885250a921412159c1e505060a52138c327097a101a01fc63b007d033e0a9815702121412045c217037e317a019c033019e022c62a40d584f6032423b408b981a301402d827118d6022c06a8d41174909c66168d05189e34ac633804101da06f403b805706162f840378c6501fa0f6c1e8825118de31a42e183211b1a07b2045cc2d18d603b402d807700ae) (q (ReplayFast.packedGroup 6 0x22442738898917f00f402d806100ba04a459a488f80420054296888e915b018402f869d0bd91b5e1d588ac88cf1b5c23348bb837a07aa2e3c6490b8d22e6412847a807b22e41d8806100ba2f1c01e85391b4a22ea45cc8b9007922f61d783bb16b122e629c8da500c2017402d88b9166a22ee257881a917314e46d284ad103521ee1cf887a916b0ef41e38c94915f07043ed489f849635822b8c0c3016615c2370c6e11b0d223e297836a8d372d841d18b5c8ae3106423b405187860f1c64c403d80b6018401e8b2500ba04bc5e3403d8762016c58f8b2b1172014438286990d921aa41d483a3116a2ca401e8b2280a322e402d8b2b09d2016c58f83a9075e0e8c5948b2d164622d401e84ed116500f602d839f00a2008400a8549104a22bc2b88cc1113e1a6c1b58b17164e2c641fe841b111e01ec21b8b0f007a2c5245cc05b16560e7c43d805b00ba2c4c457812d162d22d602d805f163609441228b21060a2c72457c57307522ca2456c3a516b51f5e2c585b4807b00f43eb48ab8cee19c426448a78c32185c2c585b89127161c2d045ef8d3a224a2f5c5ef0ce217aa452c5331a31227e0108015168d227634286c291370fd431148958a06156a215c645013a10aa447c0c1003e32e40aa487f802200145da469b804200542d5836e858b1a6c162821a8e0b1c14447487b90fe227c274887a90ff135426b887e9127018402e84890991223e44784d5104d223e02e80610996206a382c0c30182018402e855d0ab61a6424884c8822b07c43828114911b14ac35f48898c8607846418292910f162c2f6488399ba21f600d81f490df06045ce486d848a1f6a367c6cf03d921ae295817890d30c841d1837e90cf06f4431c25303d9216e2318b370ef51d6e3ad876c90a733c41be46f188a60df2280c5930c5508661948396827f140469340899a4607d2001c2cf0432022409f8003001e214a044c70f1a92367c3788201000a022242bc4f10285214e1218d90866f124c19b867c903f207c32748518af23694652484980be07dc01280ca90671f1c3cd85a0901b14c42bf4809832a368a402c3f508511a4e2c586928ffb16d42d9804d191d1fee38d877308191fe614282968feb144429d84f48f73191404e823a8e2b0d341af802e8d57020c0408b088c5b09b433144279076109c019808300fa020401f863f0c5220b411d823d0c4e1614317826d03aa191c33185a309e71e743dc44279076109c27985f9106513ce2f9815f19c2210a213c4270d2e20ec4218083010217f401f882c884f20ec01984270bfa0594416442782be17cc421821b8d961aaa019c033101902ee69e80628067057c10d86cd00661ab405f80bd010602043388697108d00ce10d8b8f101200cc0af8863100a02ec10ec52f0d9a30c205dc08300fa020403f888d010e00fc05d84f3115902ee45c888d017a02ec03e8027002e2e3444d837106060d0c1788bb2843700cc10d815f043a109c5c688ad10c601f403f862d17222012316c88d00fa01fc04384f382762e4a213c0bf0162020c03e85330c7a10a45ca8426843b00cc10d886305d222d4404827d11361a0c28c821d09e622fc319862c8d27182c2d9462d8106020431e86290b0a164c65b8693117913ce041807f08fe120c5ec88ac843b02fc058847902be00cc10d88b5117e223444d8083004e005c040845f007e22e41b8834318fd086e365815f017a02ec058830304f60c5a019c15f1be2020c10d84eb10ae00cc3fa886d043a219c279886b0582134443444f390ce148443782e90cfe01f403f813b0d6e1c542798865010e2e140b5812502d113ce29787f8843b1b345c6852d10d604ec03e807f1726021c6188864806737c40af821b09d6215c0198b8d09e618b410e8d411149087633f80bd00fa0204012807f0a2e04ec13e82e918522e4c5fa821d0d6e1d34169829f03ea3092316c21b09d637c40af8857006613cc13e82e90cfe01f403f862d0d721fec28b813b0d6e2c2c5c98bf50e9a08641698c2f05de0a7c18c8deb18491fee0af821b09d600cc42b84f3171a01f43fd84ed09b221f444e84891c0a34947058ba88ff702f405d83028fe709ec18e44f3971a1ff442487fb1a8a214c34582e90cfe020c040863d0fee145439187c70d4e214442982e90cfe145438f8ca10d1617f42fb87f28067086c275815f10ae00cc27980bf017a020c040888310b6305c443485b9126020c040803f115e01f4013801707fa021c42d4883843613ac0af8857006613cc174808300fa020403f84e5007e1fe444a88830c6e021c2918b930276223c6fd8508900711bc2c147ff99421b123fcc083010200fc03e8027002e1ffa279c15f010601f4013801701021ff43fc84f30fee00fc3ffc63d178113ce174851f0106020401f87ff0686200c2fe8cef03aa0a62019c21b09d6057c42b88bb0a5e149428786bd04fa1a2c174867f0066020c04088530ff21fec24186290b0a32da019c27d05d21a2c33f80bd010601f4040802500fe00fc31485850b2607f401988890c72021c3688cb717261e74279888f1156229c2fe83430b4122264448883196e120c44248bb8a1e1af413e868b05d219fc0418081112622ec29488a5090600fc31488af0b0a18dc65b48bb82be1ff444380871126020c03e8027002e020401f88af10b70dc41a18baa90af) (ReplayFast.packedGroup 6 0x14f45784e1d9c3a38c45744e718296142a737c7f9052e0a0c017495d92b614ec4ae4e6d8a6a32742514e6b8a72304a734c09d1099136e26d8a2e9ccf1a8c33e4e4f8d0a393a3efc5370fbd1ece3d989849ccb040c2644c838a2a320a609cc1311392ee617d8bb89cc718fc730c5311805397e04882790475397610681e1050230341498305112133be67784e309a62a6a4f6c4e509b227b272dc69d0bd133be56c84d7152533ae2648ceb09850f8e1f18cef19b939660a6850a9caf11342bc4e55864e0dea300c6010bfa26121a0c3430681394e3668e51836a14c42c14e2d9c5a1c7a727c68f0d2228ca726cc9116a10d061a08a84946b144c51a4d378cbe34da58ac69d0cfa165458a4c2385de308c27b45978b2e00ba628c54318a1392e1a784a69c9301341b68e47805a0792628c7c70f8a1e246508c5109ed391628c89989c8701345db47ff892616546f347b58ffe1ed2720c6fb0e72151a71fc09906d538f636582c70c9519ae3358ca69c7714646b549f78a7627da56fc5190a222b7a56ec5190a222b72238c46b08e138e6195836c9c6f131c26484510ab5022613380889c6b14e43704e3381721572718c4e9152538be06384788673124c1c483389c5b1e1c27b46af8d960b1c3574e2b956e38a602581769c4f070c2f64e258d720c726dcc7231b7133c62c58cf09c47099c0fa4d9b8b1616da678c38f19e12b6e29c889c956b366c55a4ab782e605dc07280a2956b2adc28d851115692ade55b851515b5388653d851b151537e62418df89c3f1a443624e1d89be138c5554e1b8d3a156c25a84550be1136e51d84db1435386628c85131601385e51484e114310fb622383ed084137f603e8083016202fc6fe4e1594620b7a570c51115c1384e29a84a89c230b8417180811461383e26a89fc9c1701fc04082e2952b13642768a9494630a34147802e8d131a243458a30836706cc18d4e079b66361a702c6490bf21982701c5ed0bd2114c0574c2f8c8230ba607c45f181d323e2438c8e8813117c0438408983b122460e45978d3e165c33e4dfb8a8614ec57b4df58a2223326f5c67905bd37a628d893e9bcf1a7433e4ddb9bb6248c28d89429bb7148c28e8acc9bab375428d851d1239376629188ce9bab2b1c291893c96331a7c58c4d218a4e122c02684a68f1714ec3c587e909f23146690813918a1289e51385111451374631b87229b37144c28f85191585220e07688829b231d643b24d7d8b0e1a1c6be4d618d3a0e3c2614d4d8092029a493c28705f20b823baccaf044d102e04387290eea102a48acd4d1ac2245428d89269ac314742918ab69a9b147c28c85211235351602480a09a7b24b42918abc9a4b09b411d4d11893205442834cf18d3a179a677c3dd008e0f8a676c2df0336055265ccced0b4532de04d823a99471a742f84c9582762432647c54309e9320e34785431ad531e62fe86011221317e317870486c714cc1b184a688e311c40654c558bf2307c609cc130fd130f626e84e1155130ce33b8671098530be1ab8692857b0af4615c19902020552614c0f308f530962fe8662984704e41704c1f8d1a19243614c1d8d32130a3d4c4950cf9014602887a895e7150c5794c1794e22e445374c1584f208fa609c7c91b0d30463248dd4980b1c8c3e38d8697eb136c26e8aae90b7036c42d4003848e000a166c04d05992fce31e8c5e8db310f436c47058bee1c122e3c68d0b8d2fc6075806e979b03846b24bc7888e376a3dec18d0f79160621f8580964f115c593416785d6059a448c63f1121220e12c88828daf0ecc36b48b5876222d242bc18910ad201629488048e5b06343964bc1887e37625d9c0f51b952ea612d8dd0974300ec5d044f98a2213e25cec6311809080612682008f97037c3e547c381ba1f0a5cac43b07d52e4e21b87c08adb14442b64b858a562e12152c1cd054922560ce889480430674010442b8a6e10aa5c8c5f51a99101e0808406846703a411947b181da1ec25c6c63b18a904260ce81088d931b24325439584be0e525c3c5c50d9d2e160a68508968f1af435c85789683115459fc26301952cee31f863b10b920360da880c967309640fd42a5854a07e259bc1c303f12cd62c6863b0b692cce14082e096570c841c1487f842e2e1a367c87f0d9d2ca622a81a30ab52c8e29684a28bff17fc5914b27875a2c223d9c9870bf2260a028c0510f651ea602887a916c501461d88050964b2604591c603138504fe1a1834112f10426084813e9643038c5a04b1d838a079258dc48b0a0d059e28b8166963319f41958b158b2e00ba585c2e5060522fe2e886f0912b113444a48b3820234fa451c63d0b320fcc31142b98bd6179c15c869d024522461068238911f091c070865f1b3521ee26984d509b22ba236cc07700b212b40c486d910d1218e03787bb0172007405748338c6a1682382c6870b0e20cc35345718c6a32ca01ec5c510c5005645f803d0762017402d839f07520e8c59c8b330ae200544478cc91b4a2cec25684ed18f2228a1b5c53702f105be13f8296818705bc05040c1837a21b2010c50302a9005643d839f01860304030805d00420054265870506d631cc2ad403d825200f2382c8a50e0a224426d84e11165103e2078476917f00f409a88be96132c241dc83bf19312c2664983c519292266116809e9123)))) (q (q (ReplayFast.packedGroup 6 0x1d825e4c1a702fe05f45b28b6706d63af210cc43117921eb43b48d5b0eee0e046e7801106420ff410c8b769793092432d84310c9d0866124865b086208642818b67030e06145ba8b6517922db42e286078c9e181c0f64bc9856a0b367b58b72801b0c945bd832116ee003418f85811702092432d80e10862016437f8cff17921dfc3aa8d9f07fa193c2de85c516da2f345bf821909fe0b345b58d8b12f62dba5e6c0e10cb615942344581979a092439b87690b013dbe0cf811b00320ea41d883af16fa2c3c66a8b809ed73dac5b48c0702022d9c0c38f6d860e2dd27b5c17d080e2d9a7b4c0af1ecf12f47b2c6c116fd3d8e16286570cb22df45b8825b0f5d3d862e28321087e0e1a45fc3cb117d024604881789c3b3874739c4ed1ce512ee25a84bb1a452f0e0978135026e2f0a209c4131a51281676d8a049ebf130433e44218a6e10825f6cf5f17da100c5be4f5f880a0ffc5bd4f5d848e36b27adc4310ad60ea42344f59803a0df21b8c04d06e13d5e1ff8ee10ef31de43b583e69dc30ffc7704f5584a61d827a9c2e503360b7a7a8c19d09fa055a7a7c1d511213d3628c851d11913d2e08381529e930eb41d08b5c98cf12246f342c58fe20b125cdc35b195520b62968c66858b20b45cd82c49e8f18fc35f4f458c7e1aaa280c083010214027a1c6750cf2179a584c5f307662c22162c8430be60b147a0cba7084d167e5b5859f16ed3cfe2ae85250a15211e05f80bd010602044234f3d9ab60e025d3c08100fe2e9a79dc67505253c06291872297b300ac24b8bd91e02141279cc20d1122028611e80e701413cde176851d0e4530963178c249e6b0fbc3114ce38a06338a658c62f19613cce0da857c8837106c5de4e098b0e3822798c1a30af92b962758ae483fb046c01481fc8ff718d43fd46f581c21bd2651ce5b19460e3c30c4f2f8d220bc417587e29e5b18fc795c5930c493ca6106821103c939967328cea97df006c5f74f278daa34b414182929e4b190c0f087d68b6b190c2da4b8587ea2e12750c455089a2d5a44ec19d1d410cd624883348eb714ec44e434586460f9c3ad83448b1f010c2c74f2385e209f416845bb8c8216ea757c535094d2e1e04082631d5d1b0e21f8b868cd714ec65087870cd61b0a790c53309513c7e2bc80f30af93c7634185210e453c6e00e806a8def2ddc5b68b79087e06f419083a30ded3c664df89c3139217d44e34daf9b5e19924dfcf19138217e44df4f198bee17f44e24f17804e0db20e8c1d104253c5631f8c02819f066c16d80ce8433113410c4f138d9a14b42be4f118396174c0fb4f0f89de05521fdc1d107f53c3618180b708ed3c2e35f841901ea11da784c2510f2d2786319862f13c13c1e05a80c708ed3bf600c8efc9e0b09f41694f039b823032780c19d02a53bfe0d081208deb092437a4efd80560db277dc12516e53be669585829def242c29d8908998b06846624ef58396097c0fa4ef3818a046a778c19302e53a560808e949ddf112c197839c8f27170443387250f261812776cbe107023bae0068ee980221f6a386c3a90e193ae631d8eb89dcf0fd45ec41fb84ce07ea772c19f02413b8e34e838f0be13b8621784649dbf11341cb4edd8cf619d42634a0593ea137c5024edb89d627be27289ee9db319242fc88189daf18f46a544a1993a128276ac3f90a093b4e0c782f51a713b462fc8d869d9f12542644ecd8586347a765c2eb0e453b2633f82eb0a46301269cc0e1086634e2669c04d1d0110462088cd28e971d2c27b4ec78322054a6e7c0e11b9d36b60298dac9d8b175c67b4ec3886212c44344ec18102097c0654ebf886e0c941bf4271879209c275ec101004130260c68c089d7703a42218411014200741cb4eb98b1a189258dc52716353ade06c80628db7164c616468f8d1e1b6c6c04eb587ca188a759c3a7192d36be6d786a6968b049c0928b449d4f30b41068dea985b18fc616469386b61a4a72cc5e31ce92f361248bcc8fbf02743ef4ba18a563962406c6cd1019201631e880481a303445d04b9d8a362e72638c5251d4d076e32181da884b149c6384423884a1af421146f78b8a1bdc01e4dd18d023742758c27904ee032a757c0f31af13ab60ea85a49d5714ec68b4c15812230522d9c625072a17c2214c07d010610a22c7c0e30145034e2c783530b65000e06980029d53178433e4e21836a2d42407c483093d139e71085190a3e29f226dc4e709b516461b3880e83b716440ed85b49c6306446934b019bf638c45804e11805e05247084e8b83c63a2a6c6c27f1b193a9e2a48cf89c1f383c5024ea586a6123425347a98d3a1ea2751c07f01020b92740c0831d013a860d182e09d3f17ac72d806c9d3b095c12e86249d37095c1094e99808e1eea74bc2ef1b893a560cc811c9d270a0414a4e8d860e2cca740c329005d13867408a4309c22962740c4dd1d01385e1788a3e866b0cd41cb44e79c2e139c7464e9188a20df2747c2e91af53a3650a8a1909ba286a745ce7905293a2634f82890cf93a1e31c82289d0b0c9c4294e83864e39e254ac4eb15293a062738a3e857f0afc73fc1050cf92d3e1d583c5169d39f635087a89cf72f5c2da4e7985060a14017480f86a639ba144c289101d2fae0258bea9cef031c1be480f851600ba00ac015101d39d613381f69ce713942758a8a9c63) (q (ReplayFast.packedGroup 6 0x2df46958b7706422dcc6ef8cdf0b3e006c00c8ded16ca12c4396880903ee39d412c8b830fca2dc2404c1f31b362e9426589a88e5b337c00d811517020aa45bc8d9116fa34ac6ef859f068e3bd444181f91b363e2a154c11517020d1c02d80eb05522dfc0cb82c508a2032c1338b831b7e2dc432c8ec116de377c5b58237042e255a154c72d05511e4e1e88f1b19851cb61a38f8d1cb10aa65c1834705521c1e3608b74875f0a7c37387250ece12c4595434796da04545c080eb075e2e0c1a38b711a0a01bc66e8b6b073e011c2cf87930cae1bdc37ec3d116f90d1e1a38b79022a2e0432c80eb00de377c1cf83cd08cb2dac2cf8792875f2db408a8b8101d63e145b8834716f21c1c5b7806f1bbe0f445b5823716fa085c32f8956868f04545c08d9116fa34ac5bb8321075e170c12280eb19ba377c0188b6b0b3e06f41a341158e5a2de47c38115087a10c45bf8b7d07b60e6208ac0eb0dda2ddc2328b6d1e22374c4348f6d0eca2d946a186fd05360452154c2a916e51f9632c8d7e85530994154887d19bd1cb61e98bf08e0f114c075805b010220241318b7501962fa4128819703222d945bf829f01f61cb43838d43022b22ec08a4703861a2dc20f8c2c50b8617045bc87e5170504566ef8b6a80ab097c5b7807904b22dc41338b8300aa090407084350cb6207a007cb830cb610d407085bd04820324255838f1ed22d9402a818b00122db412f8b6f1b9e378a004c18b00aa0a7c0048d5f0e0635cc00781f08013002400581149ed30e447b44fad846e085c4a44fab82fe060415acb65056a2dd27d4c12b16c939fe15a8123020639fa7d3c11b16c92c460c6818903062d945b38b1116d13dd625e8b7e9b5310cc6d44561994a158421a8b7c8ac309241cf8561194a2df432d8f7508d13e9679f855e9f4703ac7d0c12d16d13e7e1e9806e9f3b005c04180b1058a2dec5c0806b07b62df41e9870d16f13e6e2de86549f33016c07680ca9d7b2d4475e4f978302091c3cb4f9596ce0b240a94d9380f209346af439b865e0e6a195c32b1b253e060c58b73055e2d92386cdb101be069c1928059085e01ec3868b711e223e043b6877b1abe06040c1817f02fa2dd45bf8b6516ce3d6c217865b17060fac2778c2b16a22ca2386cf9516fe1d3c6db8b7701da037c2178cdd00321c343bd8d5b1d7e3b0c2558b65034204727cac74f1b6e037c217856908c61dec6ad84ad1d7d3e4e32a8b829f03356c75f84ab1f0205fc0be8b651d2a2d9a7c0cf1100b201ec21780df0f2e1ddc1928d5b070216f406f842f0e1a3d6c6db865b07b201c45c18f5d816e02e432a4f118482090c122824916de2db47888b829b630e845bb8047073e1eea436c1bd048a10c402c80e1017211542278b7f16f601ec6d88b69030615a443687970b861ddc5c08f5d07421bb45bb4f5d8862118c3768db69b6301ec218805907523e043b28d5b1a86357c0f5818d03120a6c5b28b1116cd07f61d4805916e2038401b80630dc61d746a381fd16da09140de86f303d62e0c14d8455089e2dfc5bd8dd71d7e06340c484ab16ca35645b341fd87522dc4070803700c61bac3bf86e90e7a1b8c3ae842d1b6216f47c88b8308aa113c5bf8b7b00f63afc25584b316ca07f474a82b516ce2dd40c38f5c9f232dc407082490cb625ec139821716dd36c621680e11b622dec2278b830cb6003600684689f1f048c5b24f8d8386073414b4f8b96de2dac5b88237042e254a2dbc1cf03962dbc0ea80b901d603bc0768b71046e085c7c583d3079a2e042db859f12a53e2e0e58b6f042e2df45b4856b005a02bc25d857b12a13db62328b6d048a03ac3768b7716e6377c0378b6b07b606f45be8ec30eca350c0f58f61853e3db2232c4651706099c2e981f70036337a232cf8516e203ac66e80eb0dda2ddc6e9843f00b601145b58f6116da01bc1cf83db10d22df43af8d5b0cb603846b1877b08ca11a45f6856516fe065c2268ec11b162dba7b0cf610b8a1d946a188669f130f6c0374f8796e23e161868b729f0736fc37b4f819d7e374e25584b116ca064c6e94f7f81b6018a6c8c5f301d60dd422b8d9107ba01ba6c8c04719bd1eb6070865f08d11da610b82728a7f3ddc5b681c301c21da43bb87ad1ab61e3c21f8059075a11a400685bd12f637745b782651bc62dd40c58b6503f208661578b72801b0eb421f87ab1b620e140068b7b0a7e08645bf4d7f8b7e2ddc2cf83a51afe36443024f7d85522dca7bdc32506462de45bb83cd00e13de602b86ff0fb61dbc00883ea915f01e4457406781de019c1cf8de480cf019c5c0865904a610fc2e28f730f5a193a7bbc2530b8a10fc070865b0de62c3c6ef8b691eb63dd66e7877c9ee7171421f8d5b1ae60e047b8c01100791bce0708253075a1b0a303c0dd0306181a27ec4fd16de1bcc44f44fd88a2068c02d82611b460b6c075810916d205fc5b284bd02b61f846ac84fd056e02440e846078cb217041228f550016181a7aac24500ae207a6e7c78f0c9d13fe2e080bb1ea906160558b7d0b022de427f8dcf030a2dd26e7c18f030e2dfc2818b6689ff196466583fd08ca075c3c7877c830b2df42c08b79065e01840bd82c51b9e2d9c0c2818916ca2dfc25e84ff1dde047409080190b263a226e7c50316fe06345b288b391662dca05dc001001602ea5e6c07b085e) (ReplayFast.packedGroup 6 0x2dd41298b830482037c388830306160a2c5b483050c3a0afc15b8efb16c91c461298b83089e2dec2298b79064a11545bf824b16de09445ba80ad01f20b2416d8b6709e2215c388876f07d51c0e441824b16d917366818856826f04dc5b9830716d1151e1cf85650866036c3bf879108c60ff466584ef0a8e15060c68189031e2d945b388b316e912ee06f811c895f014c03085650866036c06f87970eee1f443818da707fa020c197844b199613bc72084ab073a12bc09085cd0032126474444af80a6159406d80df1c8212bc1bdc11d16c9073e1bd84bb16fe073c2b28b83039600b42a0837d1d8a0e7c1e98b77161e1b646d084911a4613046d346d9886a115c5bd8bed0e060c8c3bc4541889618aa1bdc02d073a3bbc5d2837b16f62e0c2a08b6d0396073c315454180f611445bf839f085a036c0dd805704a61b645c086570a822c3c08a8b69030636a22a0c5c104a607b4392877f0a811b661cf83d307962c3c5bb8db70aca00e442d46c1879e32d2326c435087e10ec5be8b7916f6020c3d741ef826e2da20d0c5bd034101065bc839f03de16f42e28b6d067e2dac02086490f9507be2b48183034e14e45bc832108620e7c06d845701be0e043b18d5b0e721dec3e58657170215ec25685470c9a1b0427781ef0db22dd403c88a116ce2dbc26582db02b51cb65bb8b79064210c402c8083073e036c06f844d0e5a2e0c3d88b690f7e016c0768f991b7e370412d8b6d16de2dd42e281811e7a364a3dfc45707bd1ec622b811507bd1cb6226845701be09747cc83de8e07036c22b8b7b17da10bc231455388a6037c12e8f99002e0b143d88b8087af0f6c07a806e868f09746bc42039bda2dca0f7c0db00b204543a78b6916ee060c1d08d5c8353093c10141a18b8a25ec5b6417b81de01ba07dc0df048209247cc8b7081bf373c58780df073e35fa06fc1ef16fa037c2198b7f03422d940cb8fa081bf037c5b480fb16ea067c39640fb81be2da40968b65034206a45bf40df83de2df406d83d701f62db40bd8347032206545878b6716ea01dc128876081b7036c06f870287af16f41eb8b7903de2df407d8b6d1b9e2c3c08a8b69111e0f4c1e68b8116ee17042b58b830f7e0f5c5bc81ef16fa03ec5b6805702f6330c77784ab199a1bec3cb87390eee118c1fe8ccb09de154c2a38b7e999b03ec6668b6c998707bc5be8b7b17da0c8c3bc8462911f0f5c5bc80c7016a3c6c1be47bf80f201ec4478b6e87af03ec5b683d716ca067c5ba825103de2df40c98b6901be1efc58783ad08621b3c2e28b83018e03147cd4bc180722dda3dfcd7f03de2df421883d716ca06645b3807702f603ec5b6805703262da406f819f16ea09446af8d5b03422dfc06380c5073e12b41c28bc10b7a3e4a0d4c1a91b222e0a1ebc1ef16fa10c407d8b6d096204b45b48347032206545878b6716ea036c3df41ef9b9e2c3c08a8b690e5a07bc5b88dcf161e0f5c6e98b8101f62db405a819f1a0a2dd45b58cdd04a206f400e8cc303d90f5e39287671cb2374c5c08dcf161e03ec5b6839f07a20f5c5bc8b770b862cac25684b11bc62dfa0f7cdd31702373c587811516d203ec5b6817b048a037472c839f07a20f5c5bc8b770b860c8477681ef087a1c945bf876703420e0c2588b64998716f42e18cc316f139666e78d7f161d378e0d08b649ba7373c58783db1aff02d40374ccd8496187c5b74bf184a613fa2f4c5930c3e17a20f7c0ad01f62db42e1843d03de2dfc0d081a316ca0a7c5ba488f8c3e2dea380c3c50e011f6e06e80d90e072da408a8b0e83e309240f840fb81f608645f840fb90d203ea2b3cf7d16e907362eb81f681f703ec5c18d7f161d03ee5b280c5039a07d472c829b16f221a4587812b16d22dcc0c88197032a2d9c07d8b7f16ea159c60441cd816a006c66e81cd1f522c3a0e6c1c303962dbc0e68b69032206545b382e716ea2dcc167830d0dd91c062198dac8ddb2dbc5b58b71046e085c4a345678e021c246b187670ace06ec0e181cb16d62dbc10082170e05159e0fb8e590b7a174c5bc8b81087a0ecc25941a9816a03146e78b0f022a2da466e812d00362d945b981a916da0abc0fa41a99b9e2c3c08a8b69025a2d940cc8b6700ee05c405a8cdd008a2dac023817b04a206f43768b810b3e159c3ed81a911a2366c46945679b9e2c3c05a811516d204b45b2819916ce09443768b8100ae01dc037839f0ace05ec06385bd0b862de41e88b7d111e33345b846ed826e2c3c3768b7700de0f4c1ed8b7916fa037c36c4dcf9b4e04dc0c98b689aff35fc0958b651b23067c5ba81a11ec935fe5b4819516ea065c7b244b389660e125f8c0c5179b3e340fa4755845609ea0f8c65904e9075e03082c50196368c120826504b62dbc5b68b71038207c40f687250eaa075a2a0c253085a1144222844b16fe2df45bd83c501b62f342a08468974b114c1ce48bb9dea086443448838486093c5b88b8301ea11246df487d889a2dfa434cb65103f04547d04809875a3dfa3f2c0f117d10f661e98b80855304545b480df06ea0e7c1ec8b770dee01047ad865b16e20aa4396c12d16c90aa610c88828083010419080df086201643bd877f1ab63b0c434838116ca12ac25685bd16fe25ec0d08b6f00f206fc12780130dfe03e47d58122822b0aa45bc8347022a2e04162805b1b22))) (q (ReplayFast.packedGroup 6 0x2d9c0818105015a00a4157824b03f1030606b80b718c102a63ed801f01ae03240808b6700ee02b401580a916fe110406e8b0f030a2de406085bd0b820f641be40c1830a2de408a8b6900ae1f6c67f873d016e03044578b6b16de09845ba87c30cb20f646f241858fb617140608b6b1eee019c5be40dd803e015c0808b6700ee02b46af8d5b19fe350c06f80dd16f2171401e87d900220a6c1c384ab0241037600f810116ce01dc05680d701920414081802b01b20e7c3ea83c7170103663b08dad17e216f401c8b8119ee2dda054c7db015a00ac00c8029015210d421f843b05162df45bc8b7b0b7a12f465a827107361b041cf8b77161e2e0432c8b9708ca1ba439e875904e636d430240a980ae1f6c00f80d702022d9c03b8105020602b4015801919fe1cf46a180a916ea0364587811516d21f0c32c865b170233545be40d9803e015c0808b6700ee02b46af80d7019200ac06c8b7907623dca06cc4bd073a02bc2de839f0ec102a606480b704c22dbc0e0803d01b22de200fc0d7019202dc0808b67020a040c056802b003e008c05480ab031205f40c38b7f16d22dd4047811504ca2e0c5878b6d01b22de41d886c281b3037c0eb84bd170233d41ce40d782022d9c08281030056007c01180df04a62db406b80cb019a03645c180dd16f60adc5bc82bf16d203cc3f28b71064606245bf84bd073a02bc1cf818519ea2e02191c023003e037c06b80cb057e2da46cc80d917061f945b8865b086a03341298b6d02022d9c03b83231ea90afe15b8b7901b22e0c011801f01be035c06580cd02022d9c015817d06460afc22084350c9a2dfc5be8b71097a32d42b08471178d0c8e15b8b7901ba2dec06c8b8301ae094c5b6810116ce01dc08180ad005616f42e08eef06fa2e04683839f19ee0f3c1e98b7f16ee2df42578b0e857f04045b3817d00ee02b4011801f01be035c06580cd04a62db402b86ff0efe0adc5bc80dd16f603645c1810300560afc2de85c10c923bbc1be8b811a0e0e7c1e78b7f0f962df215fc25316da015c0808b6700ee02b4011801f01be035c06580cd19fe1e3c15b8b7901ba2dec06c8b83057e2dd40828103005622bc5b786210c9e19f47b184c1170217541ce42b781b22e0c011801f01be035c06580cd057e2dd41298b6d02022d9c05685c5087e0c8c5b4817d056d0c8e06681151b320ea43618b0e81bb03645c1843b0046007c06f80d70196033415f8b7504a62db402b810116ce01dc08180ad01f20c8c5bc80dd0232341c1818b7f05920624385885681bb0c8c5bc80d9170610ec1f28023003e037c06b80cb019a0afc5ba825316da04045b38105015a03e4015839d0b7a03747d28b7e864703645c1825316da171419140d981ae195406f81010206041415f8b7501b22dec2de85d906462de206cc61b0c3e036433e43238046007c06f80d70196033415f8b7504a62db40808b67015a10dc15b817d16d204546cc83a90d9e2c3a15bc0770fb23bb414d8f6e81bb015c03b81890fb21bec14d8d490b99036615b8b0a81af0c8c15f8b7504a6040408280db09662df422384430a1a037458780d901ae2dc41858b6881bb2d9c06d8b7d08862dec2238b7f09e211145c1811516d203745b8855f07ae17aa2afcb6d01b62df42228b790b8a26ca191c2bf16ea0c8c5b982ab1ed50c8e216825316da015c0808b6700ee02b400c8cff1abe1bfc6a18d5b0ede157c5c183230896110c5bc8b7d0b8a3dc421680b907021eac2f2432382022d9c03b80ad085a094c5b680570dfe1dbc2af82bf06462dd22f2cb0f073e01aa191cb7b170610b403b80ad00ae1bfc3b78d5f1ab633fc3c78b8d064613c45bf8451088e2de45be85c5064a193c1c0845d07cd0c8e216802b00320fac1f4832506460ff45bc8b7706da0f3409bc137161d157e216845308aa113c5bc8b7f0bca2dea15fc25316da015c0808b6700ee02b40c382bf0966157c216845308aa113c37f8b7916fe2dec3b785e589e21f022afc2bf096604045b3818704a62db403b8105020602b406f85e50b7a17645bc871116de157c30f8b7f16f610f42788f788e2302b40e082cf113e1c2638e87039ac6081a2afc61d0c3e19f434e8f3f097e157a2f2c655057d17765d2861b1ebd159e25e8ba48967007c01180df019a036c065844916f90afe00f802301be2e0c15f80cd01b6032c5be84471ec90afe5c1810116ce061c1298b6d00ae01dc05682550516357c6ad82bf09563d9c5bc85c51dd20e1a15fcf65051600ac67d8b791dfe094c5b685c502022d9c03b80ad030e0a6c3ec428b82060404220843f08762dfc5bc8b7b1a0e3bba12ac0df04aa1a7434f812084ab041408185930cf9094e10c82be849b17742f2867c8497094c5c1843f0b7a01dc06f81210d3a19f42e78b8107660b3436940ad848200a412581f504aa2e0c1268b79049602b407c802301be0a6c14585670b7a174c2ed865104a62e0473e810509322d942af8b7f18121ef43848b7b0ece187c2598b6f07561c0c5be45678496090401481f684ab092c120802903ea095439c8b74849b092c38885670516092c0158255049a2e0c5b785e30c3a39f45d247399efa092a388c24b04820afe01481f484a7176c754424b96da09445ba824516e2037c011824104963e64587801f175207ba125cb6d04962dbc1228b7104a2) (q (ReplayFast.packedGroup 6 0x36dc6cd898e82fb035c2258b7b00f604545b4845116fe060c2228b7d0ad201045c0865701b610b405c8249138a20d41c6846700e236da06bc04117020b1406f817d16da035c5b880ed1b7d035e0be8b6d1f1a04545b480d716ea06041548b7d086a0682154c0ef07a201ba0d0c041170219645be8839106a1bd20bec17d16fe1c1c220804117020b1408a8b6901be181c5b8825b1f3105f60208b81058a03ec08a8b6901be0684055818102fa2dd45b38f6309f906860208b81058a03ec0d08b710fb6196415482f7835a21a2154c05700822e04162805b003e1cec39b8d7317be07b44338b7b03762dac1978045005d06860208b81058a03ec02d80df01da37047cc8b6f04b62dd4154829f03422d92154c89f0e421d4c38e876b01da007c06f875105ee2d9c1648d2709de140c5bd843b1ef60faa0d6c11516d2007c3e18b751a7e2dca0bdc24508620eac2e187ad0ef6356c6b98458808321a40208b7d07b605ea020c2e7022a2da400f80df0082060c0c0817d16fe2dd45b384bd097e2de43868b7b089a2f2428183971a4e0b6419b404185ce04545b480df035a2dc43a780ed1f3a0aa41bc804117062dfc22684bd0e5a3e0c0348b6a855304545b48b7b0e1a0aa45bc40418a7206b45b8874f16ee04545b48f9d03fa115c06f8379170601041e9857b076a25fa020c1ad16e21d3c5bb80ed022a2da4020806e86f3113c12e8f9885cf007c25d42b796d2037c0c1817d16fe2d9c2268ebd0a06155a154c1ad16e203b47cf41ad803e037c0d68b7916e60f4c037886302361eec05c84b9054e00743ea41ad835a2ddc0238cbe83fb04542b58b68835b0c841d0811516d210c478880db0ad62dcc02c811516d2007c06f811d023634fc255829b16ea0dfc3b18d5b0e2e1d4c6af81ad10de01dc0ae8f9483eb04545b48431089e11545bd8b7f0e1a36c42b487ad170102a65bc80b916da02a45b581fd17061bcc2c08b0f17020aa403740a9848a016406d842d1eee2e0c227845516f62dfc03d8325075202a46af8d5b095a0dfa054c01f01be060c0c68b6916ca04540fa8b0f1d7e1d943b38d430dd60b9c05441fd84da032406f886d03fa2c3a0e5cb83089e2dec22a8b7f00f6016406d842d0386072c5b58b6f0486073c67f8d9f1b15073e0e78b10856b2dc432f87db03ee070c0e58b6b01162dba0e7c18d031e0ad20e6c1cf03990abe06f8451056e09641578848856f11445b88379056e0e721bcc3c301b600b418f8327065e2ddc5bd842f1cea2e0c32d8f56855f2ce40788b6916e60abc7d44347806e03340314323848a007c06f8d711ae602b46d382e78536046a167c3270fb61eb42348b810cb622fc5c142bf8dd60dcc77784ab0a8e2dfc15bc4bd1b4d0ac612487db07620a2c3618b6c85172cdc1578da684e30ec41de8b7916ee111467b42558b1a16e2129c03704921f6c361806316da1b8c02f8d7501be09246c586c316de3b045b6424b970209540778b0f04962dc41298b7284ab2e045b9824b16e23e24587825383de03cc3ed844904aa0a2c5b786e31aea09c45b6826704a50a2e08a8b0f01e6112400f80df0516018c6d38031007200dc603811d16ee2dac15882a707aa16bc45c85a885170ef41d88b7716f2174467b4271803e351c373829b180e3d845b24255822a2c3c07984490102098c5f48da684a7037c02f85d31d8237745b78d8b16d5093619388be84972e041eb8201961e2dcc18681ee83f311dc297847a83eb007c06f80348343007c06f8f670239061631f823e82870c9421d875d070217145b685bd1d7e12ac02c87571aea01ec00f80df02862dbc5c984ef030a2dc412c81f70376081c16482cf0313349c5b34185803e037c3ed879703160dea0a1c32508761d740d083808283037c02f86e90e7a0b140658dbf04ce2dc45c187db03e1046607a8346804b007c0128017004e020c1628b7b170210dc5bc85d1079e214a082c44d19c504062e280f997c23bac1c340dd840a2dfa06bc2651efa07d2060cb751b462dba054c0a900c502b675b80a9800a07aa00fc01f007b2d9440f8da7161d007e05680f900560404081810516ce01dc06b801f007a2e0c12e826904c6099c5b88b7516de2db43ed82cf00ae09540548b790ace2dfc2ee8b7b10ae10e438540a981ae00f45c1826716da02a41318b6f0dce0a6c06f812101ae00f45c1826716da02a41318b6f038202b400c825d16e207b42e18b8100ae04045b3826916ea0b3c3ed810305ce007c03b810501f200a437680c102861c3c6a48d9f0df6080421e821516fe079425f81408183006406b80b7007a2e0c1338b6d04ba2dc41318b6f0152070405681ed19ba2c3c02b87db003e04045b3807709de03043728d9d086e10c41bc8b7b16fa3adc6608bc08183035c01e8b8304d204041318b6716ea2dbc1678267018102a606b803d1706099c5b6810116ce09a45ba826316de0b3c0e080ad0e1100f606b80a916e2095c12c8b6f16da037438e803d0b7a227a01ec0dd0e3a035c0548b7104b22db412b8b6f0382046401e8b788233035c0548b710202096c5ba8103019200ac1ce8d071ec903760808b6701ae02a45b8825b16ea095c5b782cf04b203065b681c1015a1c0a054c0d701920414081802b005202a45b680c116f209341ce811903f103060548b6d0fb603045878b730202) (ReplayFast.packedGroup 6 0x6b60d48267170610fc12f80c900d21f6c0208b0f0b7a173c0d68b7b022a2ddc01c8321074e2ed20d6c3e50c5506a602f80df03522df46a78b7b037606b45bc41bb83522df402f80df088a032c01382c51702175c1e78d3a835b06a45be805f00d2010458780df035a2dfc22380cb058a092c5c181bb073e094c5b585011bb906ee0208b0f076220420d6c041161e0ec421b807b03522df402f80690fb6010458781ad04962e0c12481cf0da636b42de80371bba2daa0d6c06900822c3c06f82c5019611245c185bf049215043e941a980be01a413680df03522e0416280cb056a01045878b81078a01a432f81ad16f20e344c241ad80d216043288b82835301a40d48b79035a16f42e98b830492003632d800d0fb6010458788090062001c01c80370f562ddc5b587650b5e070c39e81e5042a09ca006c65b0862010458783ad0fb61b8c375875d0efe00320d6c1a916f201a41368041161e037c6ee8b6b006e2024374873d1f2207dc0e588488353175c0e685d701be114c42441a196ea05fe14f8fa680d301a45b8417b88ee07e423d8645180504561ea840e81df01041d88b0e81b70a6c1668b6480e30a6c14f8f8e80d7115c21d803907722fb41a2859d0c2501a6020820080cf0f2c5bb839f00822c3c2a084ae80b3369c1018b68808301642de8071008201ac5b8404180e201642de806916f2019c5c1804117020b1402d801f01be036c5be84491a56032c5bb826704c609a41d2832116da2dbc5ba889f0e4a0ebc3b38b65006a0e0a06dc07100b216f40348b7900ce2e0c0208b81058a016c06f84310756197c06d82670196113c0fa8b7b0ef60c9479e407180b2019c5c1807116da17842ed8041170203b45b880ef16fa197c0348b79075610c42de811516d2037c7d18b6503fa1eb43bd877d1ab61cf41c287c3095639fc5ba407180d22de4020817b170101660348b7900822e0402c8b6d00e205ee07680ef16e22df40fe817a80e301a45bc8041170201645b685c300ce2e0c162811516d2016c06f807101b62dc408c825d06f22df40658b7b08620eac22a832516fe0e0466887ca81b72db40348067170601045c082c500b6037c06d80cb089202a45be40db80822e040348b790b86019c5c1811516d2098c1348b6f16ea227c68087c280e301a45bc8041170201645b685c300ce2e0c162805b003e037c0358b710cbe2df42248d2b01962ddc1318269074a2dbc5ba889f0e4a0ebc3b38b65006a2caa035c06916f2019c5c1804117020b1408a8b6900b6037c08c825d06f22df40658b7b01b610c41d58455064a2dfc1c085691ab61dec2318db7008e337202cc067170604545b4826703f625ec73a8ddd1f562dbc00d8b6b19ba01e40348b7900b201045c080cd01da03bc5b88b7d0486085c2188d3680d301045c080671706154c5b8806901de2df432f806b0efa1cf40d68fa316c901ae03580411702019c5c1855316e201a40778b7d0cbe1f6c229811516d201c41be8ba5073e3e8c3e5817d9eea2d92035c0411702019c5c1855316e201a40778b7d0cbe1f6c162805b003e16f42f18b6d048a01ac39d873f1ae61dfc0f681bb037a2dac02280d7805e01c6193832f16ee2dec1db8ee080d7019c5c1855316e201045c0806901de2df432f82f680d3019c5c1855316e2114c0208b81058a04545b4805b01be032c120826704c609a45b68b6f16ea070403485bd03da35cc39d887f0f862dac32f86fd1bc901a608a8b6900ce2e0c1348b750302098c5b780790aa62dc40208b8104ce2db402b82410fb601a45be865f0f861cec39b8d730f2e1b9c2178433053e2dec5bf8b65065e159a033c04117020b1402d801f00ce16f42e085bf16da2de40348b7d01b610d432b807116d601140e18ddd005e02dc18f8327065e01ac5bb8b7b073e3d5a038c0411702019c2df8b790b822db42de8071016e16dc0fb407180822e0403385bd0b7e2de40348b7d0cae10d406d85c116da25ec5b7824f058a04545b480df00d60e7c1e68b770ad611a436c877d08961cf46df876916e101ae0358d6f1eb101a6077879280cf01a40388b7d1a56035c03386f716d5019e0388b7d00d22de421f8041170234ac5bb83a506420e043b28d4301ae2db4077806716e203ec44f8b6e81f7095c3aa40d781f620c40348b79087e01045c0807116fa34ac5bb83a506420e043b380ef00b204545b4897b16de093c0be8fab0dfe1f6c5b88259067e07dc06b81db04f505f64bd8b6f16722cdc5b8823716d6085c4aa40fb80d22de421f8041170201c45be8d2b16ee0e9419083811ab6016432382c5022a2da402d801f01be17ac07d8045038600bc2ca85e705721a7c5b28d2d1dea34bc0bf8b7116de2dd43ed8d9281f7191c02080690bd601c45be8d2b1b3622ec06bc041170201c45be8d2b0b3e2dac0348b79087e2ddc1d2832107021d7c6b180ef16de3e2c0df825904f608540d4407180e220c40348b7900822e041d5865701b610fc02c82c5022a2da47ad877b0efe356c1c08385064a12ac25684b116f62dfc5b282b7089a03ec37f407180d22de40208b810b022dc407683ab0cae036c21f8647058a04545b480df0bd636fc7ad877b1ab60e041c28325095a21f45bd406981ae01045c0844516fa195c0be8b71138a112c5bd844516fa02e40208b81071a01a4038859f0846))))) (q (q (q (ReplayFast.packedGroup 6 0x145bc844b16f611445bf8dd70e6e00245be84531aca2e0a02cc00916fa00940028b7900d200345b6824500822c3c3ed805300f222bc6af85bd1ae200c45bb8327006e1bc437a8b82806f01045878069001a2db41cf8322806300e41dc8f7e801300940028b7900c201a40068b6d048a010458787db00a6037c222800904960b14065826316de01e40188d5f115e35c42de8b970ab22dda018c009000a2de4030844501be092c16280cb04d20162004c00516f21114030800d16da037c02f80591b462dbc004876d1ae600dc3734009806200145bc844500ce16f41be831f00122dec0128dc907cd019e0048b7b000a2de422280df00c200c402f80591b462dbc0068b6d038200940348245003e227c38e8d630ed6081c164847707fa0fa4277813d0311017e0048b7b00f600145bc8445004a0184034800d16da09143ed80df00be22bc03380c080bf01a40068b6d048a1f6c0048b7b00f601045878025170600145bc844501b2017c5c085bd04e1019e0128069001a2db412287db003e037c3ec829b02fd017e0048b7b170600145bc8445004a01a40068b6d048a010458787db00a6037c0eb805917be1cdc0f8405996ea111406f818b031e06045b28b7f16d212f42b9855c80632e0c0028b7900d200345b68041161e1f6c1cf83cf06462e0439d81f080132e0c012800516f201a40068b6d048a010458787db00622dd40048eef06e60e7c1e78b811b4e13fc25e818f16fd002600680df000a2de40308d4f00d209b45c1803104d60104587801f0b7a00241c783cf1b4e048c34f85e8801300340028b7900d22e0c0188b75004a2db41228041161e1f6c03684ab00122d9425e8b7f031e01645c083c709fd01660188b75000a2de4036802500d21f6c0068b6d048a12ac0048b6509720cbc22287d5006b007c06f811b054e2dca018c00516f21114012806100822c3c034800d16da037c6d181d716de2e041e783730b7a045444f8b771a8e00e437183bd1d6d00960208b0f1b4e00145bc806100822c3c034800d16da007c06f811b023a0a6c25c84bd16fe10cc220843916fa2e0c5bd824b004a0cbc6a783c704c62dbc3738d470dc63adc5cb803116ee0a2458c8558800b007c06f8005015600d201bc29b003e037c0888fa6800b00345b6800516fa01540208b0f00d209143ed83b10d9d00d601e8035006d01562e28054806f00f402e8059086e00dc5bd4059800a2df4034800d16da09143ed80f9020201562e1824b170500de0028b7d00822c3c06f8d4f076200145be8069001a2db41228041161e1f6c3618b830496098c2e18b6f113e1c946a387670dc60e0c0038eb6800b0dd4034800d16da09140208b0f0fb6037c37980a9075a10c45c186cf0b7a00dc5b7808104c6032c02e8b6500aa1fb40298d5f1b5a1be46b98005022607aa02ac18b00b22dd201bc00d16da01045878069048a10c43ed83ad0d9e16f43798b8306ea02a40e0803716ea09a402a805916ca2f7403f808316ce2dec19283230e561db4103813d07d501660c680dc80ab00345b681c100f210c40208b0f075a01a412287db00a6007c06f8d5f0df235cc25581eb02260dea01bc00d16da070403c843100822c3c1d68069048a1f6c029801f01be00dc6af86f91ae612ac03881ea806f10c40208b0f075a01a40068b6d048a007c06f818b16ca00dc0f587251a8e1b8c75b8007023a12ac5d140378316036a006c0690fb6010458781a90482099c12f8b8316de01645be84350cb600345bc83ad006e2dac29f80550b7a193a02ac041161e01a43ed81a904be2dbc02c8b7d001a2de41d6803716d60a2c5b9400d801a01645be81a904ce2e0c0648041161e015476285d716ee0dcc0358b7a80ab00340d48267170601a402c8b7d0cb601045878b81078a2612006c1a904ce2e0c034805916fa196c21a825f16de01e41328b75048202f402f87db00822c3c00f80df073e00dc5b581c3001a2de40338b8101162dfc15785bd071e07cc0918b6503160152045c041161e014c00f818f0e021e5c018877701ad003600685bd166e010458782b11a3d00362c0800d1701019e0208b0f0bae019c1578b7e80b306a4034808b073e097c5b7807904ca2dd41338b8304821f6c0208b0f00b219645c083cf07aa2de45bb843f064200e40318dad0dc6063c0c381810eba050c5bf8b6716d20dfc5bd85730956041202cc24104ce2e0c12f8b6f04ca2dd40648041161e007c0a081ad0e6e1f0c02c41ad80f21f6c0208b0f00a6037c6ba87570f2e3e5c0c7818716d20bcc5bf8b670ae6156c103889509de00445ca8b7a828309041338b8300822c3c3ed843f16f20f3c1e48b8116ee2e5c374873d04e900de01b80630dc635d46c5408b8352097c5b78267170601a43ed81ad170219640a0808b16d5050603481a904ce2e0c0d68b810cb20104587805f003e070c0a08cd316ee0efc4c24141838601a40208b0f0352097c13380c9017a017c00f8141172e2ddc026802f065a18aa0d6c1a904be099c0d68b790bae34ec1b983330c5506b60d48267170606ec0d680c900d2010458781bd16d603bc12941bd8b5e2cdc68e8614837701045878b77074e06b40d4825f16de01a413681bb166e3eb45b541bb80822c3c5bb83a7007206a41338b83087e097c5b7807904ca2dd412080690fb601045878f811b59) (q (ReplayFast.packedGroup 6 0x67e1068d9682e309d4490851d1595058e33f8d8882b7339472d413f81022d02092c19b05b23d2a07ec0b5018e11ea071c13f19010346291851f1209022e24884c6807734f4290851f1245004e17689d480072f9c0ad8e9301161f8461a80fd00ee347c14c82951be20a140018c751ace371c6968baf18c6316c0e08057002636ac08d401380760a1402e821503be39e418f80130dde034417b4003852a0a140458d1f000631ec04fc19f0235000e14a82850532347c5f3815b1d26022c3f08c3501c6027c5d781630006318c7798dc281c70a5414282991a3e022c5f381df023602d40c98cdd0649022e14c81251bbe022a04fc15b0092038c04f412597ce302c0928c4482b72f9c1918c4502b60494605415b86420c8c7498de102b605c2191c3230641038e5f380e501c60c96622813116a50c865a9832101150c8e6ef829886430a541428d1f06422f9a0adc86b02b50c8609882f78236064c62242f381ea11ea173c4ab152a135455542dd952a2a6c2748af6821304247a884a285a70b4c568863914110b4e31b863513d50b3e31b82cd8c6a252a002c3f500090afe59a83570c2d0ae6340862f1d950ade3a4878905a619b465342b588be1992158c51715390abe1938e908553005c78b42a78c161f5a14fc44f072d04b60968b128537294c31a8a748517194c5ab42898e963c1213ac51b0a462502139cbdb168a2ffa12fc49104bd09c652584dd149d09964c7862f1325097e282849119f21f842624107820e056212dc2f11b0109661788d1684ab0eac7a4418787e22f62001c1870005076e36681da845b08b468d42538a66392a127c4430821092e2938c42833318ec610415b8332056a124c0e9083509162488e1a8487147420441a1834233ba120c52f100508de28d8c4a845314a41f642198a2637e210bc3270662129a103c6230c52114c59f420381ca2ef2061c0e50185080610083b107520e8c5ad420184020ef41da8b5e8403324c1e18b5883131b2c0c441fd8c8a0b7465b8a3083f7105c69441f7822607da035c19700d507de178827d0d1d07d613e869483e71b342988b4b18a507c628b813b1c5907be6d986a683db0e3c34e8489098507ae33f8c0483b714c479941d785da18cc36841d384fa37fa0e7c48b1a422eda0e6cf1f08ee15e20e5c2ed010e148c6578228838f1a043418a8c837f0cd433e41bd8c723cda0ddc6290c4606b6131865483531ed433040698c9201a20d0c4ed09b21394543418d8b16379a0c5c25b04f602d46a84189858e0a4c33a86ac830718ec12a41818b0a19a4403862482ff00d433b8ee6804b163401a864104aa2014024822d004905f617682eb13b9050e0308e82827f04fc4c781d3027e0cf44c0413f827e074a0a0c443072d04f60248176826f153c2bd812f888a132a093c27f1b1a165a08ecc4903c2016208ac1e102231af42c88254820b126424b8cbc820318f444d40f9805a084c13188a281df166c01a40df85b6042206ec0290032079206dc0450f75036631f820d0479035e3188ec8819b078c63640c1868620ca05ec5230c621b4205dc38f110d02ce0ef8c6c815f0e3c26540ad8a422422054c87b015213942758ad48157139457240a990f62bdc43d84df15b1022e6058be7024e2d4a038caef0a7a2bf2036c06d178a04d4598406d825e04a458f406b99fa1572034c62f0bea161c33084f30b41019e17686390815018e1768639010e148c3ba405f86aa3c8202cc6430b71015633886731899014e2438c50808319d43398eaf052e0cec756403d8c7e3cb411c86470c5900e600c8ab6806f18fc1068628806b0fd4674403183be0a5a012c09f01d211f2003c099000e32741a78eae803f38645708ae880231914734400f84d23732006c05b1cd9002e0258e80801319542278628800f01f404c8e10800b18f45ab4001807a00140208b0f000203c40f7400180822c3c00083c3000e2df2000c2e700022de425e8b7f00822c3c5b8800916da001406683230ef6001c5be84330aca118c23482cf0f5a36dc32d8b7717022dec5c180310ba20afa003c041161e001407981ee80032dc40048b6d048a0b9c25580010dc61d746a380ef000e01540f680110705001e17384ab00021b8c3ae80ef16e200245b68245008200146a3801f16fa03dc218837f002207ac14d8c068003007c06f811b00822c3c5b8800916da0b9c2558005019a02cc058801f05361a840008b7f096e0ec41a3806316d600e401a81c706562dda000c24500822c3c002843d0002060c5b48d9907522024056800717461c92000c005019a0104587805301f201545be83ad0001002600f80df0432046a000c6f900022022002c041161e369c173800516ea010409b4005801200145bc818b031e05f2004c00916fa00940028b7900c201a40068b6d048a010458787db003e037c02c8b6f001e2ddc01c83b9006236b4371807b0016351c5bd81eb08960a6c6d181a0801f01645b7808100122df4012800516f20184034800d16da09140208b0f0fb6014c06f8327006e357c03d8b7b0896368c0658b7504c62e0c02f85bd001e02ec1cf806c80bf00145bc807b16f6112c0068b6d19ee20c42e08b80806f01645b7808100122df40028b7900c201a406f803700be0df46d180cb015e2dd4131800e80bf0104587805300d21f6c0068b6d048a) (ReplayFast.packedGroup 6 0x2b658d8aa0810b02b404281d3067e0bac488890d18f23b6440c890f0c8e071a0e9c005015a23cc17689d309d6290c0e6c52d1e29071e79685930c7e2d5c30c8ef51d3d05fe3668d82815b001429a80850d1602b44b382e9074e384c23483ff03aa0cec04e8cb113c503460ea848c815b14d426c8d19152d021600282d10a6a346424d4005838e02140e980ad15262abc5598a1b149218bc34882f1000a1d346bd8f23027207fc06889130a423cbc32386491562164c0bf862b1e5a0d0454283e500ce2792068ca930c5e1a4417880050e9a35ec09c852b034231c467c8aab0a7238ea002c7eb0d6e1b14608851f0c8e2ac40028a84815b0cd405681d3010a071c34282c104be2a3450a8a9105e218bc0e6874d0fd61adc3628c1101a2191c547800514f507364828d7b1e4604e40ff81cd01a205fc53d41cd9e4607fc6bd813905e22a446b58f2f0e3614e432386490ee62a3c2c9862b02fe3cb41fb862507ca29ec4ef86b90d7a090c0e68a8a84bf021405681d30582071c26883db096e0fa461e825f15310fa617886850c5e11643a687eb0d6e1b1460883e90a42191c002890e88b313746bd813908b214840f5445988b231c448544b789b6097c50b43db810a0f6c54b825f8a4a097a160ca3f09c213442928a4104bf31c42a482c104be1f8419784ca868f1d246bd8f23027207fc0bf41d383a60d1c52482eb12250d1e1a381d3810a38740ed8549034102b619a84b6810b02140568a1b1492244c17882eb03a502b619a84bb010a02b40e384bd097212fc2728a9115122414317813b10bd12fe2728a8c897b2914523862f03d512ee0428347868e0bac2728904868f139451f42d1941a0bac4714085866a071c1a384b715262abc5598a1b14922a8c348862f04fa0bc424185130e3e35ac3378ca10e8e14ec2c286c505a22aac32381ff036a1b34312863d010912ce2c98d9483e706d45c781f303b50d1e35a84b715262abc50d8a4915461a4417882e904fa120c4f284bb0fce1fa43c187890e860a8c2598347068204a424f44bb9d56398c55544b7896e12e42728e168973139450a44b79c6a12ce0ed8e1c87570eac37044b1992a2a7a056c0ad096224120e9c1c715262abc5598a1b14922a8c48980ad0c5e074a1f5c3eb13c22ab222cc459120912c62908517151112be3288653019512b628e816289430134204449b9436136450b448d867632c211fc6bd047d101620285230a3a29f2202c90b0a36240a1f6c4a7070a123c24681df03b200ba0c9c19302410f3e1e783ed14fd10060a2844087ff14d463984a3091e01820bbc177080a10041ff8baa880b31f42028bac82ef2ebc644840318fd0186030817688d314d463984a30952123c246836d08d2012c03044678502119c636447d83b210221b5c53505020a5c0ea85a5067612a2003c281181a0a5c1b581c5000d11c629a8d19023111a6714836c88cf2e6429a8cbb03be076471c801488cb055406e8c6c88b3244c268890681cf06dc2c140a581ce029200ac015094104fe00a813e864b00541924207802a081a0f9c01503e507f600a81fc822b005408a4105802a041208ec0150239114e00a8b14822300540884127802a049a003c015000d002e00a800a86570054195400f802a003a228c0151e05112e00a8b868887005470a4441802a3ac221fc0151c2110f600a8e80887700547454439802a2ee221bc0151cd910d600a8e78886300542c8442f802a39ba216c0151461106e00a8714882f00546d1408f802a023a208c0151bdd103e00a8cbc81970054065440b802a3292017c015005d102600a8c9c865b005464f4085950a14c40e38b510b06021422b832c87e30b7461643ed8c6a18bc54143eb8c6e18bc4f143e98a42147c48142ab85563b921f3c6451a950f6e5fa8aa487b3164c2d940ad8a2602b21ebc5371dad0f560ff862487a7191404e823c87a3115c29c880c879f18c431a8aac879b08346f58036814f029c0248c6c875f11546fb42058c7a0fd401a86270b260812067cc4f170a19dc29483f5006a033c28443a583aa31b21c1c015064a3b5401742e78cfa0b7600a85de82330b9c16e40619c6205e202dc0150c7e067c10680370c4e19e47a98118802b0054163805a80bb1b2c35686750529005641f83af107e017400a8383107e14b41d284d910350176030805d106e136440d8da5115614e44568c55105d0ec63208c8c875f13ac41343ab8a72076a1c2c385052d0ea614b867b1d5d0e9e14b867b09450e965cd85ef0c210e8e6508258874318fc312439d86121afa1c6c38d052d0e6e3438162871b19ec591438789de0e5a1c2c67b094d0e0e272881480db0274322823e80b7017402d806c870332a4757437b8d2e1ab21bccf2918190d3e2c385f50b410d1e04e853709de14e435a84f509ee0f9409c8cc700210d1617482eb11c1095612a8b631d663262044c6790cea19ec2f680891e850ace02682b2867f0ba417588d883a3188c314826303a10956593825516c10cf6306835b0d521ae435d8cda8213042408543378a4a14b424d4335866a180459289c0866b27242ff898686671a043418aec866314b4254432d8a3e0d0c3fd43258932125c017432389ba2682190c58d05170a2c0dd431f806e113c61642f784da3d3a16cc1ab120109d628d8dd8838318fc2cd820b0c49))) (q (ReplayFast.packedGroup 6 0x7841ad85b684a7094c14a443b82ca0784444843b05260c9c2de438187022e641a9843a8b7f0d4c21a443d9a5e3bd4606442b885610f400842b385320acc1c045bd8cea13da1c4c67509ee0e2421a41218242356477845598ab224622dbc7f9023a016433c803086c719ec1b1403d8d4a00f2218c43104432e6411044ff973213fa05dc60b017513065cc84c0869f18bc1a743a78a6a0e9a02ac60d00a9061e2948186866719fc199445188721142033c52300cd0036023800c848b19dc12245b38c7e3ce208ac165022904760b2811c8887382c221443b88760a62009c5b305d6004a2d9c8f705d2236a218cb99086116a627284d914ad164634e86790b2210d22d0c0311c71167e34e838f091233aa2cbc5691a1516565cc83a9875213f414b4591872217c2129c67b04a60d8a2c0ca2b0a3228e21b1c363086915e65138519146915ce56e8ae283eb0bc40fa456b82c613ac344456986ba1024591456789aa25aa2b2c8c905da253223ec47d11860bb44a3456392420bb44f44561927a0bb450044cd93e20bb4494449b8176388c67843dd86aa0fb2110c3a91d5e078c26640918a6a0e9c19886cd036a388424d86bf01220882117c22f1aad0dd61ba83dc83e3121c2a181f08abf13945164557892215246b0450d89d614322a9c5530aae231a2acc5111235155e28a88cc8aa7148c28b898a8a9f2344291898e8a8f0bac12f45419d9a258a279c14f09e6142433d889c89e7053c285436b89e60daa29fc2f112d914362728a2880e301c429d8af28a0725c42fb897286d70dac49445018a02237c17589da8a030bb417488fc824b049414a44ff87020a5427ec35d069610d227bc67b1cc913d621a8294865b1a741c780dd0659139e273851d0a46288213ac275131a147446344f38a42147c48e44f189b2298a196cceb0cee389c19644e791ca146c475441f883e287429188e6883f148428f88e4880b107c290840481771a7405d449389263d344cd44e191a6148c4c844db8a4637a21edc3db04710396072823a899b077420444c586ce0d4c01744c18a6a3a941d384a3091e103a25fc64517c512f6511852311dd12ee58486d716b20edc5af43b3969e2d4c1d98c848973148c28b8a1e896f235417689568963274417688ee893739445f58e208927148428c88ce88fb0bac17488c088e302241c8843482f301240bc44698c86300a233c8d50bf2234a22cc9a109a226aa229c4e509b2265a20fc9890a462322202c51f118d0ffe1ad83e886470c8c4dd43f79b560c6a1f8c5f316690fae1f586a50f650fae30185fb13890fa62f9819882ef05dc4bc43098612146428d898886130c244cd41a3834638da1edcd45047508a6114855c879f13642728ad683cb00b400e81e486d7148c55c43418912133219fc38b07c50c2628c851f13190c0605a8e3285ef00c423e42d1891619f215ece9516650ade41289a0856313ac4dd40e78816039c0654287850e0be415e8926851f13ac26c8af4851b13944ce41cb8c72072a0fec4d91351049e1928126833f0c0406540c389d626e201ec335007901062498452807b361c3e3879b007a0fac4c080050cfe067c4f184e515220dac48882ed018618f402041b985de06020cfc19f0c7a323473988a51529067e01e83eb037207ac0cf840508e2139a0cfc03d07d606e40f5819f118a148c4bc41b99b0e1f1c01e89810d6a06e40fe84711ce607f635a8d870f8e00f44c0819f037325240e388c4833f0fac16040418e463c7428e8a9100822aa2061c3cf1e022a0a01ec03d130901063668be2807b26040208d870f8a32843e686dd0f8e1e6c002863f041a0adc158803d012a067c307890f154e030c1408c0d17c63d4c0dc83090356311a0cfc20d012a18fc36d8f450c8e19443298b49184a10e41f9826d05be07f417140c3954e1374547403d800a08344c0862f0082361c3e686dd05a21b6c7a2803d0186191c35d8c251b8a304c13682ef0a72067c16f82e31a8a0124146828f016a0e0c0aa42d1800a26046c382b713050ac63668cad0c7e300c29682b08187083431786db007a191c6128dc504da0bbc0cf82e30636012406142b78f9a1b743e3879b0c922e4417b8c248563083431f82b7181a0bbc6088181151e03045404041800a0b4400289811b0e1f1c020867f0c5e1c8c1a0850f05620cfc27342b18c7e37f415843418a1e3c52168c881056101061688041067f14d468c8a9480830b4400289811b0e1acc3e3879b0d9a010423342d185a222045488c3d09a2076c1d58a990aa2153c177844102fd0b4670e86b305831a1429881b50d9a0b040bf826d1b5e115c2c142c185de0eaa15bc20d056e1b6a158c2b1041a0ade3238e9718190ac614080b318b205241f8424385d60bc4755853b02760adc3f341d38a4a300a0e3c2ed1ba1022e2a4808a81af14bc2c140d185d23742056c3f90c4502161788ca10e8e345c29c80851e0900160028986810b04e458d4005866a074c0e38967010a001417880d701a224446c386e10f8e14e43a48f05027204ec05640d198e618bc34580d10485097e09d851710bd034629684a901a20e3206bcaad121a0bc426c8d870dc2035c54b87c70a7229fc2448749189e12c478242438dc207ac2b182b11ded074e002849b09d6209450c41c7800a14d470984691a320ffc20f8c030231) (q (ReplayFast.packedGroup 6 0x4ae1d88e1c811f04ac139408b81160874047412b826204ac5e5408f81160b1c08c88a51c39022e0cb808f03c207740f184c50786046404581b1036e2094148815f058e13a4097845b00a230e409bc351078e0eec1e08b5a825f15dc23b85b1088a116c07bc8b5117a179a047c119078620941b484c5058e0b0c047833506a217ea047c119078620941b484c5011606dc16382c3066a04bc23b8407088a3a342f3800481170f0c366831b032e022c08c829103c6057c0ee84e9011e20942c6863b03321ff46848d3f026e06ea047c11902be065c148808b03c6077427484608117135c0cb8119078620941b482c30d9a0c6c148815f058e022c0ec81df0c7e300c19a85fb06a2010431f8f071992023c2038c5903f1023e09b8ce509960dcc0dd40418b260102045c4d7032e04641e182c30d9a0c6c14881d502be0b1c06e81e51a9a34fc09b808b0b0615ec07b86bd0a4a154476f808f082e189a045c137066a20941b48f0701160df426588ab0a923b7c0aa826903fe179c15e408b826e11dc05b8f07104a1a74045830302aa0b940ff82bd09c713b427189a289d3162c02043bd9c9207941be83bc8943128426bc2c70c310f0e16383c31c3913160cb829102be0b1c08c86190943078c0ee858d0c2e01063d48041005d0f0e08c819705220ed41e1863b0942034c26b81e1058e131422dc98707d6116a26bc3730de22e32262c4d7094304640cb8291076a1186163861688b72524262863912f10f0e0cb81190522116c33883c30b4231a222dc2c70232065c14883b50c2a0b0c24483c303be11d422d845d800a12945fb805088b7077c6168379063e2eea1e1ce4918d10ef630a847507790ed62c98c66832f065c10e83b5166a0ed40cb82c70586046430b869d052e0a1427b85d10722116c60383c288b7065c08c8297050a0ed4366831b1a7e0f0e76e808b1dbe2e321dac197043a0ed21dec2550bf50ed616383350c32065c1618119104a0a5c6368369050a00141de81b7180e0ed21dec82506d21b3418d8d3f1dba04dc1a885511e190ed6097835186a20ef41da8b6286a32d741e18c96825f0e640978476868316ec1a88365085d044608885ce866f0cdc22d846113250cde4dd845d1319068e33a859107222ca41a04197858e38741618119052e19d4142867b18e6128c35d81a30636301c76e81971c6d068e33a867b1a7e068c76e418989da13a44de411982320176163805c8233179408c8189066e07260e4836905522fbc1d384a109450cde26081a0839314d429b8368831306242ef81c884032d1459e41c984020b1c1618337039217740ee85fa8bbb17740e4820105860b1c59a85fa8bbb0cdc016801b04020b1c30c81dd0bc513164bc8949130e2314291837b85da07aa0e4c18904020cdc01682c706f607740e481c30c3217745f78533094619cc7018e55098a01422eec201058e04660c484a90a5a0462262c419191a04621bdc201066e00b400d85e2866f0624100815f066e0dec262804d08120b1c2ee44c5831208040af82c705861fe426285fa8bbb2c8c08c437b84020b1c1bd41c78a46071a19bc20102be0b1c0c485dd0032007425284a9066e0462134c62b04d22c2a2eec409094908062f08200857b00f44f28aaf150a244c340806284030a640c48ecd04020af402685dd0bea17bc6708e490bcb087408c45dd831208046708600857b062415e85e502310af66708201840216bc30142018312080430c863b0bfd080630281890d960af4309863b1a9614b42ee820112fe13544be460583c2180e30c82bd0c25180631f85ff9a8204622fdc03d130d17d65d380328bcb14b42f245ef86a613d226bc47500a10dee27684d682330dec08c45e59952129a2d6c3b700090dee54a85e4857b1b2c1bd418b963a06520c4c1a103160622004c0090c49062e0c582c703410aae15582bc83173a4c0c5421384c6084a0c5c18b0d5e06820cac6250c4e020c16e418b8342062c2f782c70d960c5c0ca8d1d0d5a19cc33a86710d2e11e41818cd7177609842d686248bdf0c340788dc7062617bc30c837b0c2517be0f08c411d71062e0d082c70d96347435686730cea19c40c581e119ad086e1638f3b043503fe36a80ff063515de2bb871881fb03f418a45ed9c8e0dba25dc2eb03e111ee6968d2f062d0dde6968d2f1be507e623c8303016e07e207ec47901fa34c423d42f38616062a100c2f306ee080212ac4bb04a917ae02682988bcf22d434d44d789ae26b21e2c6cd061a3c2c1dfc4470af9057e1618ba702bd035607a80d48773036c74c8384876f0efc1dc83c5076e2d321dccb55077232021d9caf90a862c0a1d6c3b30759179627484d715ed178e161842f18da057a2f0c0db0531177e06d8e99052e19ec25245dd819202e467e87f2875b2d5464583ad190d176e57b81ab12650bce1798c29063911e60648d6c81e703cc23c43bf99162d4c1df8c7e83170c740c583188a37146c28a8523126917662ec85230a2a23ea2ecca4d0a2e23d22ebc8cd0a2623222eac5170a2a246a2e9c8cf0a2e26ba25cc4b911ca1454474449b8c16126a2b9c57315ba144c57d45cf9d4a0e141b3842e852707840b2888905260d341af84348b6f07642174115822a05940f085b718de3a941b384348b9b0cc42b481d9071916ee32088a70b7517162968b9a8b87) (ReplayFast.packedGroup 6 0x992129c4d9126103f63f880fd030508c64fe80871581080610089570c72264a115c4eb09b227e210bc4eb09b2269a109c5d70a2e14844cc418b81ba062a0cbc19713d618c450542018c6618c44a5416180c2058471541fb8ff2167a0e8c11315e1027e14b863d0a6e19ec33a8679050a027c0e8809907ea01820fcc9f5157a021c49641af960a135457c41a38c4a189c2cc8396832f18e43198ad2832b02ac0618c5f064503de16e80f7005d02b60ca808105ba02b401741898cd202c20bec5870b9105ee22a81ba82ef008448a872281ff18bc07f863709ba27ca0b0c04b01f505162728a5a82871464536413795be2bfc2898ae682631a04704412f8cea0e3c27b412b8d3a0e3c27b83b4824b0a3c65880c282330a3c06185fd0ad504561e785fd08b100160028a0b0c5e2822047c08f04022cb207fc6370c5e280a07ec3670b7d03ee03080a3016a349a076c14d0a56125c1fc850a81c7038c0768b0681f3166407bc0f9009d03b6317863515a50286050823881d718f467482130c45038e318862f15a1036e204859681ab1474561409f850210d407c809e81631a0465c409f8cf2013c21a406f9596137455d404f87e633a2016c34300cd005e0a28016804f1aec18981748043008431986310c5e279a010c021140e18e456740218c6a18dc4f4401785fa2cca002c6330c6e2c1a001c003000a1b342f080db00de0b0c63680b7016a03ac0768160800b0014161800301b631b403780b501da03ac05b816100060b1c35d83b91c3900162f080038006008468f4003800600840f980210232013c21d80210232027c0278003005a005c01380b1017e2e9c5cc817b0c3200141b78136805b008474980050042013c07880d50c3200b407140f18532077c27a402d8042000c0d78005009e00b4015801d01e21ee4215844b114503c630c84751c3a14d410b83ac81c7008407e81370bd613d419383ac81ab013c001802101c60c4c06a40e39c3a0a641188b4281ab387429a8d850531013e02786cb02320084325404f809e000c01083811c39013e02780210232027c70e408b85d231dc747404f8006008415940039d9a000a007c2850235000e00186cd0042046436480f7001e32b40f08619066a2094071400f81ee000c366802102321b242fa808b062e0c740db81b10e4e3a4c14a81250cf619d433c8c7109920fec027847b08f2003c6d080d50762078c6a6847701f50356366847908f607941be81b70d9211e40078ca28117008474980030d9a0bcc2fa8021052a0a1433c86750cf603dc7498dc7000604646b38d2d0d9a1b2418c80f103623b1c13d872718e20974264804f1b42022c1d881e301aa03ee2c88617076e05da045cca3011503de010829881c70da407140038042046404f800281eb1aac02040039d9a000a06bc34502fa2402069c945160629dc2a38a3c8007387400180211e82094a001cecd00420464001809f8d96192a001ce1d08ea0084001861705323a4c14a8427050a034c002809f009e0eda04fc0211d26000c21382990c2e0a5414280d3013e0012045cdbb03ca0df2001c02100063c9c14c8295050a022c04480d7022a2f4406940d7852a3a4c23a8005076e17ac154814281170a5414c81190912186408a81e30b5e2f4425384250b221aec0458c4101e20c6204fc4750759000e0018e1c811710d4142809f0345000e010800319fa0c547498478800711d401082991d26022c0f08005066e000a045c021052a0a1414c85f50116185c1de80d3881e034c35e8ea48117008414a82851d260a6408c8475011602241c8804f081e16b2045c295050a0a6408c84890c3216bc0f1840f094e109435d8df306ee068c603831c809f17ac0a14021809e00840458c8d0d9a06d429b8583083a3882045c021058e046468a8e1c80a318ec730404f80420b1c08c8d15009e394c70e404f804211d40da85310d9a15f4223847701d23882010c08b058e0144010804f01ee035c686812a81af022c0288021009e0c3c18682c701ae03d40108051023203ec02688a50bd903ee045829718da03ec1418e9a81f701440108297011603dc33c8ce881ef1054209404f883207ea010c04f03320144045830f058e008465680f58c8a2f8c70e402180a2013c0458305058e0b0c08c812f1ace34b406e80f5026e108c0028c0d1666101c01080f7099503d604580f5023204bc1618305058e03ec60680fe825f0b1c161811918da03fe0028c6909c503de1b9869d0bd1029663781e10cf216d2028c04f0116057c1638119014a03fc07b812f0522078c0ee81e109d201441938dbb06f904be052804f16690146028845a81ef03fc052804f011603dc35e8e7b03c2035207fc0a5009e0662052c04f01160c1416382c3023203fc14880a506d239240268489104a08ac23a82df08b9029604580ff03aa013c18282c70586029409b8005181a07fc11582bc81ff013c04582c70586046414b8c6d0cea13dc00280ff06d220940c440ff800a2ecc09b40f7878a11d2052c04f01160c1416382c3023203d46e580f7000a30345998257080e1044265404f82be0b1c08c804f0522128202cc0871d0d013e0af82c709ae0d04045830f05860c3414b828301fe19e433a815f09ae0444163811909ee185c2e883910726164402785ab1a52188c1cb85251c39013e02c80a5009d)))) (q (q (ReplayFast.packedGroup 6 0x188c194832f049e0f7a056c02b085d002e01d863f00162f5c312400b810a00ec040800b038205bc36a826d18da18fc6c387c70e92000c0ff8107034a1fe40568119037a361c3e381c7057206240f8c12b04a506266c387cd0dba30943248189056a24fa0e3c1bd038e07be0958312838f361c3e686dd184a19240c482b514dd06f66c387c519421f1c33f817103d60c3c19b8ecb11de056c49c41a586461a940d28593194602a20d2cd870f9a1b7461286490155002e01d8c6d0382020431f8d870f8e000c0b780850d4a061411c8ef5028a1fe4056800a82331ad408c84e6815b149c056835d0709051648a832304ca0ae419340818076361c3e686dd02de073463680810c8e3714177814504da30940d288190abd06962728a5e828b398c31f8c030d9a000c0c28bcf04720c6c590861f0c3a06c40db85750406081c1ef4081807618fc0e98e63000605bc04286a50382051436a800b010106266c387c70d0a07bc3248a510572247a083c6b304e618bc791829a810300ec31f81c10d4a02140a28c031cc631b411e808102de1b5413c827703a6000c04286a5052e0a6433d86750cf20a14083830d060a188c66585f10c220f8c675856f0816047c0d241458382398c31f81d3000605bc0c282391dea002e14b8b210cea19e414286231996002c75d85f10c220f8208ac20d079a0b8c753844f080103f601d808501fa398c06140fd8076021407e81cd018503f6042898f010a00ec63680c30c7e3b3433f81d3028a03f4318895f11a2151c4d840fd89ca2baa044c18902c500ee0b780850d4a00ec07e85f3058a0cd408a85fd09ca02244d04115810a03f401d85f3058a1a9419a81bd011302241d48c6d022906f6042828c81130e3c04483b481fb00ec111800301fa17d41d481fb037a19fc6c387c703e218dc0e38f3704a5071e4c681c7119d07c600181fb045506f634280850cfe1a9c3e3821f03e2097c0de88d084bf135455f41f19baa2b1c2b081f0843f280426a89fa81fb088c01d8309010a000c07e821f05d231b41324223871a000c04280210076097c10f82bb04460b044c94223810a0aec6c387c70f36008415f822306be169215fc51f0599088e04282bb1b0e1f1c3b8802101fa088c15f835f86860b3616089a0857f103422b8e528577101407e82a789ca15920f3c1e71945097e12f85f5010a139451582a7099a0dac0f542a787560bc400183ab1ca6076c16082ef088e11cc53a817f002e114210fc9ed025e0a5a01dc0850d4a3c6401d8085054e000c2fa83a904ea00846c380fd0f9a1b7415d82ed11a2233c46388d31afa087c15a84b6857713ac4a842a7871a00ee04286a51e3200ec151c4eb06d100ee04280211b0e1f3436e803b09ca267c4d08c5507a2381201dc5f50d4a31b401d4283918e075c4a5425f810a0082041c07f01061422087c439021d090e1df858283eb191c75a41f18c7207aa0e8cb8f0816394a0d7cd55124e25ec61582ba82cb19fc34287e282b70bc475541199e461762025c5b300960362042c183010a0594001835f069a10ba087c45102fd021663680850006034e31d82a6810b060c001808506ae10c41f8863b1cc23b6c184837709ca0ba44b4408582de31b43f886a50076000c1ab8182807700ec069867f08fa046407e80210e3e056c2fb85fd010a25d42a0867f0d6e1b7c34282f11ad2043c3f14085800619fc0fd850311a6258412f80851365056e33f86b70dbe1c7c342897112be234412f82f11e5e26c46b48085021f14e4087411980061ac428784050a9e32ac19d81fb0e0a1382087c6470be609f415082a303ce1704087815b09ca267a07ec6851b0e058c3e381191ba20b32069c03b01fa101423e80d281fb31ac00140d3966a17cc10081ea8077045407e81af052e074433c867b01ae0ccc169803b0d6e1d3436f8e4f01a607c415f82f11e4635ec6b587e303fe04e429c86470a0e1af431241d194c2134c53241af81fa045414b82830cf6000c2cb82d301ae074434081ae83a3376c38f81f501a602140e841f594ca135453941a185e21f8a08cc9530c72263a08ac0fd022a0a5c07e80030cf60a0c2cb811881fb0a5c1428283030603f420d81a083e32b640fa8a2e822b1014010847d022a07aa0e8ca3309aa28ea08cc02108fa09d408c40d3863a034c4a2893b11e224cc491868105e2320a069ce4f01a61a0438f874103a228cc0f88a3683a309f4178825f03a20a8a069c0d3147a2c0c1d9866705e204ec14441cf926629941218a32816b02d471740fb852e13040e7406181ba04f4030804901f50e064a8851912990df631f80f486ef0c8c319839b01550dce1158e0e84773784682823a808f011c66f8ef8842f085c4d684d51379095646b8995010e25620a0c28105ca3d4c232403d9996050412a83e1007904f609e8ab6807314ac0a5803886e32e641f6835d069616dc017422f809208ba1b4c4e513350d4606e87f8868b159c4b7426592d213744b7425d84ba09944e0434186e20a5a19bc4eb14e10c9e46784dd119109963188264863b0c7449d851512450c76291851715890c563058f24862713ac278430f94e20bac4a0430394c60bac49842f38c6618bc4a942bf89a628ca129c4eb04a50af62058582856728ac47382b914590aa615f818284e718d43178a2284d300c427a425d8c6a) (q (ReplayFast.packedGroup 6 0x328c64783028137361c3e686dd1b8a304c3308e0705ea063c2a2809581c2333a044c21d108e25bc029c2810111013e03886b31b0e1f1c3cd815b00a600ec03886b3043a000c00980450c7a361c3e28ca10f8e1e242ce809b012a1aac02740958d0a1a943ad853b012a191c363848716ae1b6c79683e51dea13e465182cb11f1013e6c387c50e82328434286a5127223a402788fb10320bc413e825b0c8e0a840f3892e813700ec31e8685119a1d6c29d86470d8e188c61683e5022a13e432482cb11fd014e01d821d119d01166c387c70f3614a45ea80cf030e014c21a80450b0a0552022c035008a082c192405381360d6440240138076361c03886b50256087400185f500260bb417584eb000608744ff89d90502014c4fc872f13dd004e01d863d1b0e1f1465087c70f121f2446781410b26233404a8013090e1cbc46541418d661f1465087c70f121e6c3e4803b119a05040adc5850cf205566c785a282831d6c32388a30c7a1a9404a801308fe1cbc1b18e668257000c01d821d00e21a940a0812b05da0874502412b843a000c0a0821d064d004e3ad8647012a188c24183e500260a043c5404f841a013c31e8089185a10b4323809b1a4a381a04ac75b03ea1fd2044c20d184e0c7c04a843880e301c4001812b011200ec249814187ea18f4245872f06aa092c773819d045104ae03881eb0c5e0ac2067c20d1832081406740898ba614746fa4071843a00ea022c101189e191c735403d9b0e1f1c3a488191e46191c0ff8d948077167401e81fb008a18fc00581d501121acc6be86b50b3a000c01e803b0d021a146c38cb30f8e1f143cd8ca10b4a01c419d82390282109409581811d960c4a0a0c6810b3a00ec01e80891b0e1f1c022800b03aa1acc3428cb30f8a328403886b5064e3b2c13840898b3a002c02281d5007a00ec0aa808901b2245434281411b0e18fc0b88cb30f8a32c4650833b00e2109406a818082ab167412e40458b3a00f40fd859d007a00ec0224141801607540f58d7d03110116463827512960b3c1bd403d807a17f401d82b0807b00f401d80450016075431a8d870f8e1e6c2d2833b0f9e1e543e28ca10d0a15c46be800300e205047648425037a07bc60b8a6908be06ac2b641419b0e1f1465081f1084a0452022c6350076002c0ea8d870f8e1e6c2d283430f8a32843428571007a01c44648ec9008901c631f8281184e08340dc404589d6296201ec00b03aa18d401d8d7d00061a146c385710f8e16143cd85a50686055401e812b008a146c0f5825305da08aa022c00b03aa18d46c387c70f36169419d803b068610940aa403d8676002c0f28d4d0d4a136c30881eb0a020a040ad8141163a0114634803d00e215545df84031935056e29382d119561a8a0aacd870f8e19fc2b28176822b24fc476893702b623f201dc11503f6000c08a800b0cfe05540ec81df038e00ec06d8c73174e219444287f70a8e21ca01dc115001607540e38d7d02aa1a146598d870b0a1f1c366867f0c7e1afc0e9850f007608e40c08ecb09ca292a0c0cd870f8a32842c286a511ca246447a82f11032345c0c086470a863bd465189168473247c7658a50838f055408a862f039a139455d41558016071c0ea802102a9071e08a867f1b0e1f240e386b50506158a0e3c00b03aa0084202808882ab361c3e3879b0b4a0cec1984115822a17f426c84e5056e26aa08ac00b03aa18d408a868b0d4e1f1c3cd85a506760cc400581d50c6a045434586a70f8e1e6c2d2823901120d0c2b885851afa000c2b2863f03a6071c01dc281041a316401d8f53005605520e3c00b03be076411e8f45038e093c17585a8849f1364492423d92560bac52e423986760cc420241c78712010208ac6350016075411c8089047a07340ef863f0c6a07543428d870ae21f1c3e2879b194216941a181c7041a06e408a423d83aa12c43428cb106760d0c19889cb05da239a11cc00b03aa12f420f84b9084a1a14246422387ca07fc314421f803a00ea103c343093d080e2778cca83f717f44c941c78d6a0acc50741a591d60bac5084145828a0c8a0c4cac90a3a247a0a2c12b051d01be31a862f00dd046622b8374822b07841bc41078a36156207ec27f0b79025e31d809681b314442ea404f8b32013a02ac055067902b605c833e800f2e64003408381060e0a04bc0c9064101f631f889101b2305403e8097022a10e418f867905ba052462c404b841a16cc0258019003a109401d867919da316201dc037063e0e5a005c03b01fa000c00585fd015a16547318322815b02142fe8c6d056218fc33f81d30a82097446a89750a8e26d2040c89d0ab9002e07e80ad18da000c2ca800b0c8e02040b7826510321432056c00b0c8e020401d863f1b0e1f3436e800302de021463680ad04da09dc61281070142007414b82990cf234a400486290ca20e5c2938322820f191c60985391b0e1f1c3a481ff0c3e041c191824b037902b66368647182614e46e2863f1b0e1f1c3a487c5010a08e40ff82090c3e041c056824b037a046440c84e703d60ae416588eb0cd623a208ccd870f9a1b74323861f182614e412581bd0cc2115c04286a503de18447ae8655067e0d12056cd87028a1f1a005c0810076002c0e0816f010a000c05686d504da16540d240ad838218fc0c28bcf1bc2025c05682dd005e) (ReplayFast.packedGroup 6 0x51e7498dc6801316341d080091eba051a0a2cb990289056e3408c56829714b42b484a8824f0bc470f404f824e272471e89ab009e056a093c04f056101c67518070821f147c10341078a6a0dc2073c513101d027e636809e81131b34073404f811207cc161814b139202240da86cd1076001c00189c1021e09040428133009d02260a589c9011227240b589c9024e13646c389ab07fe041a093c13312ae02140ee81e30cfe235441d87c9011a049c4c9416b9382058676680128297052c163803f1341056e26a89ba829738f426989aa8287346435d8bf8812b361c3e686dd0c92371462a80f71c0a12b40c78433048e025209bc0630446019a093c3610a660052083c5f3058a3b341f5813506690236176808c80d30d3c3cd87b70f3232843178649182201a460f8ed30cc504063fc8cea81ef19242fc8e0681df08c449940d594ca044c509409d9d9a001a04cc35b0c160662049c1931dca0c6a046c5230c721b42041c2fd063501c621c82de80b30bb4043805902d61c4c39a406d8b260f52026c38f0d3a3b3c2cf403f99522c8a019c15b0435009e35c8e250fba0c62010c6810c5e1c7a00dc1d516690046184801b0021007e1fa803e8037006c61780028037007c008c0210a1e02645ea84930022085401d814b003603bc0b7401f8926026400882150076007c35283f5007e0aa2010c01f000e160424980990022085401d8033004e124c04c8011042a00ec01040278926026401d808301ed0086323814b0036024a00fc0d506120f5c249401b811a006a008c4930612041c1c0815500da004400f85730586343c0ea8685026e32c419d80208023124c036830907020274322850f07ea052c402801117aa0404224888d02c200d40dd802704160134093406d86120e04249850f02860fd40088bd50202112404e8805029619144468161006a082c013804d02e20d2400140278c8a0fd41458011013a01b460a8027082201c20b0c6790ce2166c30e832b07a5040604e880502960fd432281010382189c33b86790ce208247738161065606120a1c30907020554083801f000e15ca07bc14314b503be07b81c501dd041e1c08309020e02620b8c3251ce200ba0a5c14b09323b9a041c6910d6a0bc436283470fcd009668880250b1a00d410883650105058629b8011082214120adc60d0005055632181e117ae16e41ab8002828f3a741ed41458a6a0fb2087ce53002f076c2238003002e11cc087414189de155209fc2c31d25036617c82c301b104d659a8199009a18ec0ee847101e904ce0f08084825f143451784df147504b629a8c731a26384c2478160825701341ad8b1c819f34fc599406f80de00ea04bc315000501be295863d07ea033c5c284f30cee3324037403f807e025c6e1404986ae060c2c68c2f0c8206ec01f8b8d017211ac095842300922262094c35b0441026e2c9809a824b2f0c092812902662cba092cbc3025a2c5a08cc129026a2cf208ac4490ca9039618580e507b5041e29483e681ff14b415e40f9939218cc4ac40098b1a0022078c58d020103ae46b82eb12ed03660d7869f050d03564de85191345026604c899b0a2626ba04cc5111c8902361ac80991009006e07c863d07ea006c04c80eb100a213433b808d0732313a068cc3f06da1292055c6491c19028e28d810701b2035204dc4af1b29024e16e8100811b38fc1b7408989ca2682037c63d19ce188c6748093027d01160bd86228077033c33b8088804318f429b84290fbe0fcc078400780261674003821d1cc600ec0054007800e17f4352859d0089001e00980070016008403786cd0a6208d4710406f800e002c01081df03b2004c0378b99086d01be3528007001600840ef81d903aa000c0378d7d015202ac097837c8043001c00580130b3a008401dc04f0bea079429881b502f2005c001803b05f60742027c531036a05e43668e21014608bc08a40218b3a004c003800b004207546be804f0a6a3464709868506760492027c59d00261a9400580dd000602a450280ab1b0e0e3c34e87c719d6124455a80d104ca005c21e811b048a132a003c00300261a9429b8007013a026c0468c3101fe013c05440ff80fe009c5e7404f800603fc29b8c31009e03c207fc3f30692166419c409b8a6e2e641ee404f8622354a003c0130006001c01ec6cd036a0902003c59d002614dc0018d870f8e1d243c4863d186200f427f872f06aa33642ca839d06221d140038e3f02e611fc33b818b163a04e4323862907ca013c60983451d1e2572027cc131b8a013c4fb82f113b100f63528d870f9a1b743d2859d000603fc1918a05007a184405581950b0e38142e3833b023100f635280130152361c3e380030b2604bc1c7869d0f5219f4248803d04ca005c08d809b099504ae31e83ef0892108208acd330365038620482e6819f0fd45d0409b8c7a156c6bb8f34811314dc1fa8101170a053427983ae80e318f41fa810100e212bc0dd403d85d2034401e857880e314dc1fa81470a11014e72f8438807700ec21f404f939e1fd44e6403b8422110a009c03b0d4a167400985fd043a011678c81450005004e27580710d66361c3e3879b02b601c402782eb00761acc10e8003002601141cf86b50c7a361c3e3878907fa1a942ce80890d56014c5338a71034a21dc43a809b0c8e2d5c79683e51dea))) (q (q (ReplayFast.packedGroup 6 0x2f40b2418198e6004a05ec0bd030105960b28c73030304b429080ac804b01340128129017607dc063417d815a017c07b400b8016270a01ac00b006900ce005803282f7002c0e740258016009200ac00b002905e600581f881df002c07740d5801603520bbc00b138d03e600580f882df002c12a40eb801603aa0b2c00b0639058e005819681c7002c07140058016001206bc00b01ad058600582d2829f002c6fd4147801628ca09dc00b14c904d60058abc8267002c560413180162b32096c00b11ad04a60058942823b002c4de4117801620f208ac00b13e904460058a3a8213002c52a410580162772081c00b14f103f6005890081f7002c4bb40f780162652078c00b13f903b600589ac81bb002c4ac40d980162592063c00b126502ee00588f0815b002c4d1409d8f0e32846118d168133122c009405385ba014a01dc0c90075021613c84410872053c17140518936070c05d400b89d6000c04e804f001626e4099868512a218cc0288085119e09d4176816307fe0a8a042c00b013a26e426082a280a3017c151400b813a002c09981fd013a04cc001804d0519002e001804f0cfe026404285f3058a3b342fc821d0016075405683e9026a18ec2c680510676119c69a8137132102b676685f3065a26fa042c003009e0274042895305e6361c3e387c9015a23446de828c815b027433f82ed011a3c744c7805f1339021604281e3043a02b40da8e4d1ca502b634280030b8a080420282a702c5026622980990c76350204cc09d03f9005e00b8e52812b155c00940779636004a030c53501f6018414b40739c260e9c689812d039213f417b407187be000a01dc20f00e100d616c896e802701744db809d0006004c4d880350252266201ac9b1136e004c02884dd135d00ce32386490075004e02e89b7013201dc0398033119a013c4a786331d9a07ac0098035012a26c405680028133026410980bd80be000a04cc553013200cc7668013000607ac03989b1119a013c01a809501590266100807782663b3400989b080e70584027800313620364042843d0266253c31988cd10420e7c342867f006602644d985f91da201dc0394099813202ec4cc84d1134902b6099894f0c6602140ea867f039603dc4c58c2f136500ce01989b102c201744db4033815a02f409981e1018e0bac019893a818f00cc53540bd817a237417589d6817b0ba417688fa815b233472e82ed129d025632c865d02c901ee3b3806880f30d3408e406f8c921a3436887e302b638346dc87a30f6e063c0be866304a201ba03bc7c9017901d62978468800f001c0814073800e0252037c0071a7101a600386fe80773cac4e34039862e33cc0a38c0c806b14fc4ad4017971e005a012c4ef009a210c01285cd16010096277804d108600942e68554804b009409d8c37161a013400a82c306220c1c25f8c3b05e228f45198a250c6a12ea012c13b186e0bac28b815d009a306c0d582c31e26176c51d848705e20a2200ac7f118d60d6c08881e303ba005435e86930812009414882c30d46163433e40258252170c1ad8331084a31ac2aa8b0103ba078c20487451a9a09545d8401f80d2001e02780ad003e009476686a70bf220c405685f3000e01cc001882b026a0ffc40e84d1102d009634280ac803f009400f80ad013a22da00fc7c519421f1c3c487c9015a19fc0398079003e000c099808503aa07740f18861006a22a40828bf31116018c400803901da103a01ac281015a01cc03b807b18021e2c44b80db1161007e43c80ad0f8e00d43c487490e6201dc03d807500f204cc0b781d510c20ba416a82270cda1ac431c84fb1116007c4544035815a04cc3a48879007600d4422403b80ee01e417482d504fa21c2012cecd015a001c012882a806b01dc03c82d6804b02b409980ad000e00ec42e8b3b010a1f1c3c4807700f6009442a8c01109e00d44258be30d9a13e442c403580f601dc3e387891802213c3b88b9d1a822162012c7c519421f1c3b8802510962e740e98858804b163405680f10a5200d432382631b8601bc56d8024807702b400387c70ee21cc43e4807b00ea01e431980c703aa089c41582ed05d21fbc4058051050220a411b878b102600ec41140c7815a001c042882a818719240274053863e18fc1068052815b01744204023804600ac13480dc8147114c4d184d31359016e17f819e809b3b347a08c6909fa0ed402d81d918e601341068ecd18d2345439784890b2e028c1ad833b00ba3c6405689c701c6270c0758130815b001c061404d80b60764634834b1a321af4244859706ba00bc6398d150e5e05dc07e804d0c3602b406280c71c0102b63388d7709863d741c5844107b50136639804d18d20d6c39781a30c2202b207ecd190d7a0d2c397817702860f2c4558c1d022e3b7c6bb862680b731a41ae834b1d9a3d04217404d98d20f2407e829718d20f2407e8d1504920d741a5872f1d9a12240ec8c731982209468c82950d7a057c017804d00b6042461981770c46082408a4109998a0422026c04d198a07b20bbc625053e18a20b8c1931dfe15f208dc0d102e23bf45f7811a81a3122467580d10991040e02b8f0881a3040c068411b82363a12068c495005600640688c6882e3122463484c9055e131a08dc019003a39dc08d40d18cfa169c068416b82061ea2041cdab0105) (ReplayFast.packedGroup 6 0x164c77140339d9a00140278011003a00e406e80ad01b20ba4341869105e2022c38f8055007a04e43a38649027a3c8c0bb86bd00d9003e007801d1d9a17d400c809f052e19e4032803304c2095c0bf804480cb3b3402bc6470ca605dc024c68d007b0014008801d0072037405680d905d21a0c0d04033800a004400e8eb9194605dc78c808905d20372007c0c5003a3b342fa8019000a0b241ca803d052e003c019403d84ce032406280b705222cdc2c9809b0d3a06fc31540338032000c14b867b17160a9200cc0190151001605680fb003a001426980ec802300440248003007a02f200ec04f0072019407b8ecd01b21a4400e800b03c2025c02b8b3502ee04742f9864908be06a41788c6d01f500760378ecd01b21a4403280f7015a013c03f800300720d0c00e811d007e398c0048095025a151c07380fb0f023284019406f815a03b403c800b00de00fc0384079815a015c038c4cf023901be05684811d9a0364348806501ee013c024807f0072043c3c0878519421ca401980eb01f6398c12d811c805f062c0a8802e80673064106863f05de00ca034c96f05d604a2032c645191a01ba031cf3100e9016e05d80c703ee03f202bc09700110156348804100f21f8a020c6910e3e1f8c3a3864700823c8a024c0f70a3e02b2020c1ff096500e602780390c6203da01cc62f0016055407c401b8336055a003c53900ed001600b805501ba01340028177027e013c03c8003003602b409680070d0600e2003c0570c661a3414080bd009a12ac056812d01b21a0c78e81d703d236e43f1872901561e843db82ef031e0a743c684330cc60b84606826f027207fc00380690eee1d9c02087a70b8e12140cf40418c66198c13784330d06161c00580411b1e018a020c0f70346012410c819480370134002804f0c6605dc09f80790d1a000c05e84ab015a045c09680d90d063c746dc87e30e361e843db82ef031e0bd43998c0d03fe006c1378039015617242e584330b1201ec0cf40398be63c640cc8b350b1a18ec19d835703aa04dc07b401b8c66198c11285f300363c62002c281000a162c0c687a90142020c140863b019a084407a4005800a013419982810d3a2e9c2c987a90cfa11fc050800301063a4c108820f008204fc02d8ef5194600e4502811d017a04b429d82ed0e3e027409740398d3a0a042c9867d0ffe013401c821d081602bc257834100ca01c2041c281010502260b0800b0b0e0ccc38d879f015a030407b408583223c3a026c04d0005015606e82ed0259013668c81830912344c6348c6b009a015476680850d3a167c72187f8810b002c34080bd06ba0d2c19d805f02c605dc78c889306a217d43cf84fd085e1c6c58e80d701073d4c78782e480ab1a647668d19028631a445286bd030601540688083049a080c5ab405598d2050c02a86991d9a122402683cb1c860402041c8a518d2050c02a86991d9a046a02ac6991d9a0154041814318d2034467b836706a616bc05f842e810718240a1407f8d0602b2038c4b500e1005e00b811d00fe1354076407f802e3454022407580ea15f203cc64902ed01d61218bd280a731740a4807f050202cc0298c2680df000c02f8045823a007626f80ac8013007c3218085003a0024037401d80de11b405c801f00ea190c73186cd1e8e1634022801d0b722ef42bd823f061a0a4a022c44d008901be30b806e803b078400f4009803e398c03a8009171a0e1c015801d00f1002632181ad001101be052801f843a038c0058f19010603dc731804f022e02f410a868102ee01bc075813f01b2007c1a181cd0159020e78c80e302ee002c2c38681009e030c07b80dd01060d3c060833b066202b2041c7990f361e7465087b7011a307c33083d1025901660b286cd0362061c2be400182ca300c31d8001025a0a040b281b5029a05d4172822d052d000601c83a5000100e636681b10105000601f813f02ca1b346188281007617d4001840b00020b8460681390422052c01c80890312033c06581b7063609b402c8133026902260b28c64807305940c28850800300fc09f81650d9a30c40018281007617d4205815d0072029c183857f01fe0614000817909a603ba01cc00302ca300c366803905fa02242058189168d033e08a84d301e1011e0b3816d020a021c084403f80ba00fc02380ac80b70aac203816b019d011e02e8019021a04b200cc01903b5010e06f8be505b60ab41fd4019836a1b34023831b1c42394c0da853102e6067436682431cc208cc021801901d22e3c2288125032e061474a40479c42394c07486cd0a6206d41218173033a398c5c7805b0872000c237858f192200640cb81850246049201fc05d104a14b436680031d9a0cc44168171007e011c0af8125036e06c406d84af1e32184408c40db83620c3418381b70a5a1b34001815f06620d741a58b2301b617342178677038604ac135840b0196395c31541a3873e118a0cfc39f06fd055e2778156832f13bc693415989de0562009c50b002506561fa801283170fe400941898a96004a0c3c54d002506162a4801282a30544009414d829a004a0c1c527002505962928012814312440094073898201ca011c285004500ee05b803a802b015400a40598a460162019c0330d8902160e9801280fb18fc1068891063e01f4042821f014104ce2698132817b)) (q (ReplayFast.packedGroup 5 0x3c7a08003002a00a41a887f900463c6430880110a6a05140068121011e0c447a34011800a000c02f801506a2038c005800f02ee161c3fc81d51e3218447a080290296008c02680bd00220074058806905d6135409d4011855618fc60c820d01ca08ec047400f800a000c02f859300223d14009800f050200dc03e831f041a316401881d9005e020c0158386801f004c0088005001e000c010848f00350086002805f002a002c34080e3003a02f4026811f0042009401980770272054c05a802705d61c7c3a38d7b005900ce00e80bd000a013429c8bc7004e0bac38f83a3005b051c26a8110804f001402680d5021200d44b7810308be2fea012c005009a047c0a7814102b2009406a803517f90086002804d023e017c0358cfd1d8e03cc03b8025029e0354084896f181e040a00dc013002218fc0028003002a013414287f90046006c0c9831102161afc0c881570305006e0028013002200843fc8285005618fc2c9800300be013435d81830036371c79686290ca20e1a00dc0930636006c085402189460012009c0111e8a0014001805f00a601ca008c0050006017c2fa8011002e01ca008c005009a000c00a8351023e17d4007805f002200840538013004e02ec0638129022614f45c44027804e001400785f50042004c001801506a2004402f80a703560604002804d029e2e7c5d880851d19009e007811c804300440028003002a017c0b0800f01ae007408e8005000600540058681000f06ac05e8005009a1c7c3948ca10e2605a426a8139027605ec0a3800704b10076002804d00b604a2009c2810076164c0268141060201ac040889d03060264257844d1d4218ac00986b9004e09ec021831a80230014008800280330014001805f00320134077808709aa04c200cc005009a0dca008c05f02dd003e0008005012202f4001852d0d9a00fc00a800b0d02017c02681cd02c6035c096800f0e521c4c02381a700ea018c1fb400f800a000c0e68001012200540058681025a0d44296809900b2342c0a9833b00260f94002849d01ba019c0be4001800a02440018ba7029600a400780010422020a007c005174e052c0ec8c6c800b3b3406c804f000a0b2400e800f01ae004400c800b00421d1c0ad87e7066600cc0bb803905e2049c0208f230c8e07fc2c9862b07ca0ccc005800f003a0374056812d005a03da00cc03302ee000c00c80a28067013c324804880330144069400f803200141648003003a013c76680330c8e19240bb838f0d3a01141ec800f0d7211ec14c400f8006006476680330c8e013c3248177008a003c5e6403381b21a4401e400f9d9a015c019800e808b) (ReplayFast.packedGroup 2 0x17476680050006017c026800f1e821a8c006801100020024010804b000a0a04018804d0d4607640704001800e0004002804d042d001e00780050006005400f8003000a013400786a3001a004406b801500be05840058681003a0064003811c8023001400a805f002e165408384ff05220182006c005009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24586 : (runProg 6 (evenMask 217) (s24586,get4 s24586 0) p24586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h96 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24586 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4111 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1044,Z5292,Z1044,Z1044⟩,⟨Z1928,Z7209,Z1928,Z1928⟩,Z2680⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4504 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5658,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2086 57),(R Z7746 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1585 96),Z5821,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2334,Z3424⟩,⟨⟨(R u7 Z713 7),(R (R Z5132 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z6899 u74 74),Z1788,Z1788⟩,(R Z2505 u108 108),Z3707⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4157 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,Z5457,Z1088,Z1088⟩,⟨Z1971,Z7314,Z1971,Z1971⟩,(R u117 Z2764 117)⟩,⟨⟨Z295,Z4595,Z295,Z295⟩,⟨(R Z1363 u28 28),(R Z5684 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2183 u108 108) u122 122),(R u121 Z3060 121)⟩,⟨⟨(R Z544 u76 76),(R Z5009 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u1 Z1663 1),(R Z6739 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 Z2367 62),Z3503⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5154 u20 20) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,Z6953,Z1819,Z1819⟩,Z2581,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4183 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z5523,Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z7438,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 Z327 71),(R (R Z4904 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1392,Z5723,Z1392,Z1392⟩,Z2235,(R u63 Z3231 63)⟩,⟨⟨Z621,(R Z5039 u120 120),Z621,Z621⟩,⟨Z1726,Z6773,Z1726,Z1726⟩,(R u63 Z2411 63),Z3572⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1835 44),(R Z7037 u74 74),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2620,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4243 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5549,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2047,(R Z7646 u28 28),Z2047,Z2047⟩,(R Z2899 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4935,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5766,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u44 Z2256 44),Z3341⟩,⟨⟨Z654,(R (R Z5097 u20 20) u84 84),Z654,Z654⟩,⟨Z1755,Z6867,Z1755,Z1755⟩,Z2454,Z3645⟩,⟨⟨(R u90 Z908 90),Z5252,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1867,(R Z7112 u74 74),Z1867,Z1867⟩,Z2657,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4132 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1053 117),Z5301,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1948,(R Z7251 u28 28),Z1948,Z1948⟩,Z2694⟩,⟨⟨Z268,Z4532,Z268,Z268⟩,⟨(R u121 Z1276 121),Z5664,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z7754 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z431 65),Z4994,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1639 96),(R Z6145 u74 74),(R u96 Z1639 96),(R u96 Z1639 96)⟩,(R Z2345 u125 125),Z3430⟩,⟨⟨(R u7 Z720 7),(R (R Z5138 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,Z6914,Z1793,Z1793⟩,(R u57 Z2521 57),Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4163 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5466,Z1102,Z1102⟩,⟨Z1975,(R Z7333 u28 28),Z1975,Z1975⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u7 Z304 7),(R Z4639 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z5690 u120 120),Z1372,Z1372⟩,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u44 (R u12 Z550 12) 44),Z5015,(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨(R u65 Z1692 65),(R Z6743 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2382 126),Z3519⟩,⟨⟨(R u12 Z769 12),(R (R Z5159 u20 20) u84 84),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨(R u44 Z1823 44),(R Z6992 u28 28),(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2590,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),Z5530,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),Z7455,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z4911 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,Z5733,Z1447,Z1447⟩,(R Z2239 u108 108),(R u126 Z3302 126)⟩,⟨⟨Z631,(R (R Z5061 u20 20) u84 84),Z631,Z631⟩,⟨Z1739,Z6823,Z1739,Z1739⟩,Z2428,Z3591⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1845,(R Z7047 u74 74),Z1845,Z1845⟩,Z2635,Z3860⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4336,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1175 71),Z5561,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,Z7667,Z2055,Z2055⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z364 71),Z4958,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1509 62),Z5772,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u44 (R u12 Z2260 12) 44),Z3357⟩,⟨⟨Z676,(R (R Z5105 u20 20) u84 84),Z676,Z676⟩,⟨Z1759,(R Z6886 u74 74),Z1759,Z1759⟩,Z2463,Z3661⟩,⟨⟨Z935,(R Z5265 u120 120),Z935,Z935⟩,⟨(R Z1895 u53 53),(R Z7139 u74 74),(R Z1895 u53 53),(R Z1895 u53 53)⟩,Z2661,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4144 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),Z5424,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1954,Z7294,Z1954,Z1954⟩,(R (R Z2714 u84 84) u120 120)⟩,⟨⟨Z287,Z4562,Z287,Z287⟩,⟨(R u90 Z1316 90),(R Z5669 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2121 121),Z7782,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u12 Z499 12),(R Z4999 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1651 96),Z6725,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u62 Z2351 62),Z3449⟩,⟨⟨(R u71 Z733 71),(R (R Z5143 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1805,Z6921,Z1805,Z1805⟩,(R u121 Z2542 121),Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4171 u20 20) u84 84),Z35,Z35⟩,⟨Z1115,Z5474,Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z7347,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z318 71),(R Z4663 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1377,Z5700,Z1377,Z1377⟩,(R u44 Z2198 44),(R u62 Z3191 62)⟩,⟨⟨(R u12 Z557 12),Z5022,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2390 126),Z3528⟩,⟨⟨(R u96 Z794 96),(R (R Z5166 u20 20) u84 84),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u44 Z1827 44),(R Z6998 u28 28),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2605,Z3824⟩⟩,⟨⟨⟨Z88,Z4216,Z88,Z88⟩,⟨(R u7 Z1146 7),Z5537,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z7525 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z336 7),(R (R Z4915 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u61 61),Z5741,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u44 Z2245 44),Z3321⟩,⟨⟨Z644,(R (R Z5066 u20 20) u84 84),Z644,Z644⟩,⟨Z1744,(R Z6842 u28 28),Z1744,Z1744⟩,Z2434,Z3609⟩,⟨⟨(R u65 Z854 65),(R Z5219 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1851,(R Z7059 u74 74),Z1851,Z1851⟩,Z2645,Z3866⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4359 u120 120),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5569 u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2069,Z7677,Z2069,Z2069⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z368 71),Z4964,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1566 63),Z5794,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2310,Z3376⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5109 u20 20) u84 84),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1763,(R Z6890 u74 74),Z1763,Z1763⟩,Z2488,Z3672⟩,⟨⟨Z943,Z5271,Z943,Z943⟩,⟨Z1902,Z7173,Z1902,Z1902⟩,Z2665,(R (R Z4052 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4152 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,Z5447,Z1079,Z1079⟩,⟨Z1962,Z7301,Z1962,Z1962⟩,(R (R Z2718 u84 84) u120 120)⟩,⟨⟨Z291,Z4582,Z291,Z291⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5677 u120 120),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),Z7825,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z535,Z5004,Z535,Z535⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z6734 u74 74),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,(R u62 Z2360 62),Z3491⟩,⟨⟨(R u71 Z742 71),(R (R Z5149 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1815,Z6934,Z1815,Z1815⟩,(R u121 (R u117 Z2550 117) 121),Z3775⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),Z5488,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z7364,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z322 71),Z4688,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1387,Z5711,Z1387,Z1387⟩,Z2230,(R u126 Z3201 126)⟩,⟨⟨Z599,(R Z5033 u120 120),Z599,Z599⟩,⟨Z1706,Z6759,Z1706,Z1706⟩,Z2401,Z3546⟩,⟨⟨(R Z806 u76 76),(R (R Z5172 u20 20) u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1831,Z7016,Z1831,Z1831⟩,(R Z2611 u122 122),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4227,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5544,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,(R Z7591 u28 28),Z2033,Z2033⟩,Z2885⟩,⟨⟨(R u7 Z340 7),Z4925,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1485,Z5759,Z1485,Z1485⟩,(R u44 (R u12 Z2252 12) 44),Z3328⟩,⟨⟨Z650,(R (R Z5071 u20 20) u84 84),Z650,Z650⟩,⟨Z1751,Z6856,Z1751,Z1751⟩,(R Z2450 u127 127),Z3633⟩,⟨⟨(R u90 Z895 90),Z5228,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1860,(R Z7076 u74 74),Z1860,Z1860⟩,Z2651,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4411 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1222 96),(R Z5584 u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2080 u120 120),(R Z7735 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u121 Z2962 121)⟩,⟨⟨Z387,Z4970,Z387,Z387⟩,⟨(R u96 Z1580 96),Z5805,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R Z2319 u61 61),Z3385⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5127 u20 20) u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1771,(R Z6894 u74 74),Z1771,Z1771⟩,(R Z2501 u108 108),Z3690⟩,⟨⟨(R Z967 u84 84),Z5278,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1914 117),Z7196,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2671,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4112 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1046 u53 53),(R Z5295 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1931,Z7221,Z1931,Z1931⟩,Z2683⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4516,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5660 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2089 57),(R Z7748 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4991,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u127 127),Z5826,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2336,Z3425⟩,⟨⟨(R u7 Z714 7),(R (R Z5133 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,(R Z6900 u74 74),Z1789,Z1789⟩,(R Z2506 u108 108),Z3708⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4159 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R Z5461 u120 120),Z1093,Z1093⟩,⟨Z1972,Z7320,Z1972,Z1972⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨Z296,Z4614,Z296,Z296⟩,⟨(R Z1364 u28 28),Z5685,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2185 u74 74) u108 108) u122 122),(R Z3069 u127 127)⟩,⟨⟨Z545,Z5010,Z545,Z545⟩,⟨(R u1 Z1666 1),(R Z6740 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u62 Z2368 62),Z3505⟩,⟨⟨(R u71 Z751 71),(R (R Z5155 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1820 44),Z6965,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2582,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4184 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),Z5525,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2007 71),(R Z7447 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z4907 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5725,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R Z2236 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z625,Z5040,Z625,Z625⟩,⟨Z1729,Z6787,Z1729,Z1729⟩,(R u63 Z2413 63),Z3575⟩,⟨⟨(R u65 Z840 65),(R (R Z5181 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1836 44),(R Z7038 u74 74),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2623,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4248,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u71 Z1171 71),Z5552,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,(R Z7647 u28 28),Z2052,Z2052⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z361 71),Z4954,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5768,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u44 (R u12 Z2257 12) 44),Z3351⟩,⟨⟨Z657,(R (R (R Z5099 u20 20) u84 84) u120 120),Z657,Z657⟩,⟨Z1756,Z6876,Z1756,Z1756⟩,(R u44 Z2455 44),Z3647⟩,⟨⟨(R u90 Z910 90),(R Z5255 u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z1869 u108 108),(R Z7122 u74 74),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2658,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4135 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),(R Z5310 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1949,(R Z7252 u28 28),Z1949,Z1949⟩,Z2695⟩,⟨⟨Z269,(R Z4543 u120 120),Z269,Z269⟩,⟨(R u121 Z1277 121),Z5665,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z7761 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z436 u74 74),Z4995,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u96 Z1640 96),Z6245,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2346 u125 125),Z3443⟩,⟨⟨(R u7 Z722 7),(R (R Z5140 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1796,Z6918,Z1796,Z1796⟩,(R u121 Z2535 121),Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4167 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,Z5467,Z1103,Z1103⟩,⟨Z1976,Z7334,Z1976,Z1976⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z4640 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,Z5691,Z1373,Z1373⟩,Z2189,(R Z3119 u122 122)⟩,⟨⟨(R u12 Z551 12),Z5016,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u65 Z1694 65),(R Z6745 u74 74),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2384 126),Z3521⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5162 u20 20) u84 84) u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1824,(R Z6993 u28 28),Z1824,Z1824⟩,Z2598,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4211,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),Z5532,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2016 71),Z7468,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2831⟩,⟨⟨(R u71 Z333 71),(R (R Z4912 u20 20) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1450,(R Z5735 u120 120),Z1450,Z1450⟩,(R Z2240 u108 108),(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z632,(R (R Z5062 u20 20) u84 84),Z632,Z632⟩,⟨Z1740,Z6833,Z1740,Z1740⟩,Z2429,Z3595⟩,⟨⟨(R u65 Z849 65),Z5212,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1847,(R Z7051 u74 74),Z1847,Z1847⟩,Z2638,Z3861⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4340,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1177,Z5564,Z1177,Z1177⟩,⟨Z2057,Z7673,Z2057,Z2057⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z365 71),Z4959,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1510 62),(R Z5776 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u44 (R u12 Z2261 12) 44),Z3359⟩,⟨⟨Z677,(R (R Z5106 u20 20) u84 84),Z677,Z677⟩,⟨Z1760,(R Z6887 u74 74),Z1760,Z1760⟩,(R u44 Z2472 44),Z3663⟩,⟨⟨(R Z938 u20 20),Z5266,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),(R Z7152 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2662,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4147 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z5429,Z1070,Z1070⟩,⟨Z1955,Z7295,Z1955,Z1955⟩,(R (R Z2715 u84 84) u120 120)⟩,⟨⟨Z288,Z4564,Z288,Z288⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5670,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),Z7798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u12 Z503 12),Z5000,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1652 96),(R Z6731 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u62 Z2354 62),Z3456⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5145 u20 20) u84 84) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1808,(R Z6922 u28 28),Z1808,Z1808⟩,(R u121 (R u117 Z2544 117) 121),Z3757⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4172 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,Z5479,Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z7356 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,(R Z5705 u120 120),Z1379,Z1379⟩,Z2207,(R u62 Z3192 62)⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z5027,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u65 Z1701 65),Z6756,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2391 126),Z3531⟩,⟨⟨(R u96 Z798 96),(R (R Z5167 u20 20) u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1828,Z7001,Z1828,Z1828⟩,(R Z2607 u122 122),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4220,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5539 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z7533,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z337 7),(R (R Z4916 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u61 61),(R Z5750 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u44 (R u12 Z2246 12) 44),Z3322⟩,⟨⟨Z646,(R (R Z5067 u20 20) u84 84),Z646,Z646⟩,⟨Z1746,(R Z6843 u28 28),Z1746,Z1746⟩,Z2440,Z3610⟩,⟨⟨(R u65 Z856 65),Z5223,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1854,(R Z7062 u74 74),Z1854,Z1854⟩,Z2646,Z3868⟩⟩,⟨⟨⟨Z194,Z4380,Z194,Z194⟩,⟨(R Z1205 u20 20),Z5570,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2074,(R Z7691 u28 28),Z2074,Z2074⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z369 71),Z4967,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1569 63),Z5797,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2313,Z3378⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5110 u20 20) u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1764,(R (R Z6891 u28 28) u74 74),Z1764,Z1764⟩,Z2489,Z3675⟩,⟨⟨Z961,(R Z5274 u120 120),Z961,Z961⟩,⟨(R u117 Z1903 117),Z7176,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2666,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,Z5452,Z1082,Z1082⟩,⟨Z1963,Z7304,Z1963,Z1963⟩,(R u117 Z2757 117)⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨Z1341,Z5678,Z1341,Z1341⟩,⟨Z2131,Z7840,Z2131,Z2131⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z540 u76 76),Z5005,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z6735 u74 74),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R u62 Z2362 62),Z3498⟩,⟨⟨(R u71 Z745 71),(R (R Z5150 u20 20) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1816,Z6937,Z1816,Z1816⟩,(R u121 (R u117 Z2551 117) 121),Z3776⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),Z5492,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z7367,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z324 71),(R Z4700 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1388,(R Z5714 u120 120),Z1388,Z1388⟩,Z2232,(R u126 Z3202 126)⟩,⟨⟨Z609,Z5034,Z609,Z609⟩,⟨Z1712,Z6761,Z1712,Z1712⟩,(R u63 Z2404 63),Z3547⟩,⟨⟨Z811,(R (R (R Z5175 u20 20) u84 84) u120 120),Z811,Z811⟩,⟨(R u44 Z1832 44),Z7022,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2612 u122 122),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4228,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z5545,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,(R Z7592 u28 28),Z2041,Z2041⟩,Z2888⟩,⟨⟨(R u7 Z341 7),Z4927,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1487,Z5761,Z1487,Z1487⟩,(R u44 Z2253 44),Z3333⟩,⟨⟨Z651,(R (R Z5094 u20 20) u84 84),Z651,Z651⟩,⟨Z1752,Z6858,Z1752,Z1752⟩,(R Z2451 u127 127),Z3635⟩,⟨⟨Z897,Z5230,Z897,Z897⟩,⟨Z1863,(R Z7080 u74 74),Z1863,Z1863⟩,Z2652,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5653,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2081 u120 120),(R Z7736 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z389 1),Z4971,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1581 96),Z5817,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R Z2320 u61 61),Z3386⟩,⟨⟨Z705,(R (R Z5128 u20 20) u84 84),Z705,Z705⟩,⟨Z1776,(R Z6895 u74 74),Z1776,Z1776⟩,(R Z2502 u108 108),Z3691⟩,⟨⟨(R Z968 u84 84),Z5279,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1919,Z7197,Z1919,Z1919⟩,Z2674,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1047 u53 53),Z5296,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1937,Z7232,Z1937,Z1937⟩,(R Z2689 u20 20)⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5661,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2091 57),(R Z7749 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z428 65),Z4992,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1637 96),Z5841,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R Z2342 u125 125),Z3427⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z6901,Z1790,Z1790⟩,Z2507,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4160 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨Z1973,(R Z7322 u28 28),Z1973,Z1973⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨Z297,Z4624,Z297,Z297⟩,⟨Z1369,Z5687,Z1369,Z1369⟩,(R (R (R Z2186 u74 74) u108 108) u122 122),Z3071⟩,⟨⟨(R u12 Z547 12),Z5012,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1672 1),(R Z6741 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2377 126),Z3506⟩,⟨⟨Z754,(R (R Z5157 u20 20) u84 84),Z754,Z754⟩,⟨Z1821,Z6976,Z1821,Z1821⟩,Z2586,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1135 7),Z5526,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2010 71),(R Z7448 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4909 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1427 96),Z5730,(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R Z2237 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z628,Z5045,Z628,Z628⟩,⟨Z1735,Z6791,Z1735,Z1735⟩,(R u63 Z2415 63),Z3579⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1837,(R (R Z7043 u28 28) u74 74),Z1837,Z1837⟩,Z2632,Z3858⟩⟩,⟨⟨⟨Z180,Z4328,Z180,Z180⟩,⟨(R u71 Z1172 71),Z5557,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z7654,Z2053,Z2053⟩,(R Z2904 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4955,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5769,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u44 (R u12 Z2258 12) 44),Z3352⟩,⟨⟨Z663,(R (R Z5100 u20 20) u84 84),Z663,Z663⟩,⟨Z1757,(R Z6884 u74 74),Z1757,Z1757⟩,(R u44 Z2459 44),Z3649⟩,⟨⟨(R Z913 u84 84),Z5256,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R (R Z7131 u28 28) u74 74),Z1871,Z1871⟩,Z2659,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4136 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),Z5419,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1950,Z7259,Z1950,Z1950⟩,Z2706⟩,⟨⟨Z270,Z4548,Z270,Z270⟩,⟨(R u121 Z1279 121),Z5666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2117 121),Z7770,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u12 Z453 12),Z4996,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u96 Z1649 96),Z6281,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2347 u125 125),Z3446⟩,⟨⟨(R u7 Z723 7),(R (R Z5141 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,Z6919,Z1797,Z1797⟩,(R u121 (R u117 Z2538 117) 121),Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4168 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5470 u120 120),Z1108,Z1108⟩,⟨Z1977,Z7337,Z1977,Z1977⟩,Z2772⟩,⟨⟨(R u7 Z316 7),Z4644,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,(R Z5695 u120 120),Z1374,Z1374⟩,(R u44 Z2194 44),(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u44 (R u12 Z553 12) 44),Z5019,(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u65 Z1695 65),(R Z6746 u74 74),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2386 126),Z3522⟩,⟨⟨(R Z782 u32 32),(R (R Z5163 u20 20) u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1825,(R Z6995 u28 28),Z1825,Z1825⟩,Z2599,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5534,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2018 71),Z7495,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u63 Z2834 63)⟩,⟨⟨Z334,(R (R Z4913 u20 20) u84 84),Z334,Z334⟩,⟨Z1455,Z5736,Z1455,Z1455⟩,Z2241,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z635,(R (R Z5063 u20 20) u84 84),Z635,Z635⟩,⟨Z1741,(R Z6840 u28 28),Z1741,Z1741⟩,Z2431,Z3596⟩,⟨⟨(R u65 Z851 65),Z5214,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1848,(R Z7055 u74 74),Z1848,Z1848⟩,Z2642,Z3862⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4344,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1182,Z5566,Z1182,Z1182⟩,⟨Z2061,Z7675,Z2061,Z2061⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),Z4961,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1520 62),Z5777,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u44 (R u12 Z2262 12) 44),Z3372⟩,⟨⟨Z678,(R (R Z5107 u20 20) u84 84),Z678,Z678⟩,⟨Z1761,(R Z6888 u74 74),Z1761,Z1761⟩,(R Z2478 u64 64),Z3665⟩,⟨⟨(R Z940 u20 20),Z5268,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z7158 u74 74),Z1899,Z1899⟩,Z2663,(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4150 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,Z5444,Z1076,Z1076⟩,⟨Z1956,(R Z7297 u28 28),Z1956,Z1956⟩,(R Z2716 u84 84)⟩,⟨⟨Z289,Z4568,Z289,Z289⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5673,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2125 121),Z7801,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z519,Z5002,Z519,Z519⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6732 u74 74),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R u62 Z2356 62),Z3458⟩,⟨⟨(R u71 Z739 71),(R (R Z5146 u20 20) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1813,Z6923,Z1813,Z1813⟩,(R u121 Z2547 121),Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4177 u20 20) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z5481,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R Z7357 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z320 71),Z4668,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,Z5709,Z1384,Z1384⟩,Z2226,(R u62 Z3193 62)⟩,⟨⟨(R u44 (R u12 Z561 12) 44),Z5029,(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u65 Z1703 65),Z6757,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2393 126),Z3533⟩,⟨⟨(R u96 Z800 96),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u44 Z1829 44),Z7003,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2608 u122 122),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4223,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5540,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2023 71),Z7572,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u61 61),Z5754,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u44 (R u12 Z2249 12) 44),Z3325⟩,⟨⟨Z647,(R (R Z5068 u20 20) u84 84),Z647,Z647⟩,⟨Z1749,(R Z6846 u28 28),Z1749,Z1749⟩,(R Z2448 u127 127),Z3613⟩,⟨⟨Z864,Z5225,Z864,Z864⟩,⟨Z1856,(R Z7070 u74 74),Z1856,Z1856⟩,Z2647,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4393,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5574 u120 120),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2077 u120 120),(R Z7692 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z370 71),Z4968,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1571 63),(R Z5799 u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R Z2316 u61 61),Z3382⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5112 u20 20) u84 84) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1765,(R Z6892 u74 74),Z1765,Z1765⟩,Z2495,Z3677⟩,⟨⟨(R Z964 u84 84),Z5275,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1905 117),(R Z7178 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2667,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4155 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,Z5454,Z1086,Z1086⟩,⟨Z1966,Z7308,Z1966,Z1966⟩,(R u117 Z2758 117)⟩,⟨⟨Z293,Z4592,Z293,Z293⟩,⟨Z1352,Z5680,Z1352,Z1352⟩,Z2136,(R u121 Z3058 121)⟩,⟨⟨(R Z541 u76 76),Z5006,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z6737 u74 74),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,(R u62 Z2364 62),Z3500⟩,⟨⟨(R u71 Z746 71),(R (R Z5151 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1817,Z6940,Z1817,Z1817⟩,Z2560,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4181 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),Z5497,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z7417,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z325 71),Z4704,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1390,Z5715,Z1390,Z1390⟩,Z2233,(R u126 Z3207 126)⟩,⟨⟨Z615,Z5036,Z615,Z615⟩,⟨Z1723,Z6762,Z1723,Z1723⟩,(R u63 Z2407 63),Z3550⟩,⟨⟨(R u1 Z814 1),(R (R Z5176 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u44 Z1833 44),Z7026,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2613,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z5546,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,Z7599,Z2042,Z2042⟩,Z2891⟩,⟨⟨(R u7 Z342 7),Z4929,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1490,Z5762,Z1490,Z1490⟩,(R u44 Z2254 44),Z3335⟩,⟨⟨Z652,(R (R Z5095 u20 20) u84 84),Z652,Z652⟩,⟨Z1753,Z6861,Z1753,Z1753⟩,(R Z2452 u127 127),Z3642⟩,⟨⟨(R u90 Z899 90),Z5233,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1865 u108 108),(R Z7089 u74 74),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2655,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4484,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z5656,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),(R Z7742 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u1 Z392 1),Z4974,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1582 96),Z5818,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2325,Z3388⟩,⟨⟨(R u7 Z707 7),(R (R Z5129 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1777,(R Z6896 u74 74),Z1777,Z1777⟩,(R Z2503 u108 108),Z3694⟩,⟨⟨Z969,Z5283,Z969,Z969⟩,⟨Z1924,Z7199,Z1924,Z1924⟩,Z2677,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4124 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u53 53),(R Z5300 u120 120),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1945,Z7242,Z1945,Z1945⟩,(R Z2690 u20 20)⟩,⟨⟨Z267,Z4528,Z267,Z267⟩,⟨(R u121 Z1274 121),Z5663,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),(R Z7752 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4993,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1638 96),(R Z5860 u120 120),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2344 u125 125),Z3428⟩,⟨⟨(R u7 Z719 7),(R (R Z5136 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,Z6911,Z1791,Z1791⟩,(R u57 Z2509 57),Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4162 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z5465,Z1101,Z1101⟩,⟨Z1974,Z7326,Z1974,Z1974⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨Z298,Z4628,Z298,Z298⟩,⟨Z1370,Z5688,Z1370,Z1370⟩,(R (R Z2187 u74 74) u122 122),(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u12 Z548 12),Z5014,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1689 65),(R Z6742 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2380 126),Z3517⟩,⟨⟨Z758,(R (R Z5158 u20 20) u84 84),Z758,Z758⟩,⟨Z1822,Z6986,Z1822,Z1822⟩,Z2589,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4196,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5529 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z7451 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2825⟩,⟨⟨(R u71 Z331 71),(R (R Z4910 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5732,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R Z2238 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z629,(R (R Z5059 u20 20) u84 84),Z629,Z629⟩,⟨Z1736,Z6812,Z1736,Z1736⟩,Z2423,Z3589⟩,⟨⟨(R u65 Z845 65),(R (R Z5185 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1838 44),(R Z7046 u74 74),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2634,Z3859⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4332,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),Z5559,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,Z7661,Z2054,Z2054⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z363 71),Z4956,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1499 u125 125),(R Z5771 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u44 Z2259 44),Z3353⟩,⟨⟨Z675,(R (R Z5103 u20 20) u84 84),Z675,Z675⟩,⟨Z1758,(R Z6885 u74 74),Z1758,Z1758⟩,(R u44 Z2461 44),Z3651⟩,⟨⟨Z917,Z5262,Z917,Z917⟩,⟨(R Z1894 u53 53),(R (R Z7132 u28 28) u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2660,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4142 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1064 117),Z5421,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1951,Z7284,Z1951,Z1951⟩,(R Z2713 u120 120)⟩,⟨⟨Z271,Z4560,Z271,Z271⟩,⟨(R u121 Z1280 121),Z5667,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2119 121),Z7776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z493,Z4997,Z493,Z493⟩,⟨(R u96 Z1650 96),(R Z6713 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2348,Z3447⟩,⟨⟨(R u7 Z725 7),(R (R Z5142 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1799,Z6920,Z1799,Z1799⟩,(R u121 Z2541 121),Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4170 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5471,Z1114,Z1114⟩,⟨(R u7 Z1981 7),(R Z7343 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z317 7),Z4652,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,Z5696,Z1375,Z1375⟩,(R u44 Z2196 44),(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u44 (R u12 Z555 12) 44),Z5021,(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2388 126),Z3524⟩,⟨⟨(R u96 Z787 96),(R (R Z5165 u20 20) u84 84),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u44 Z1826 44),(R Z6996 u28 28),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2602,Z3823⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4215,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1145 7),Z5535,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2019 71),Z7506,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z335 7),(R (R Z4914 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,(R Z5740 u120 120),Z1461,Z1461⟩,(R u44 Z2243 44),Z3318⟩,⟨⟨Z641,(R (R Z5065 u20 20) u84 84),Z641,Z641⟩,⟨Z1743,(R Z6841 u28 28),Z1743,Z1743⟩,Z2432,Z3608⟩,⟨⟨(R u65 Z853 65),Z5215,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1850,(R Z7056 u74 74),Z1850,Z1850⟩,Z2643,Z3863⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4348,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1198,Z5567,Z1198,Z1198⟩,⟨Z2067,Z7676,Z2067,Z2067⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z4963 u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1553,Z5791,Z1553,Z1553⟩,Z2295,Z3375⟩,⟨⟨Z680,(R (R Z5108 u20 20) u84 84),Z680,Z680⟩,⟨Z1762,(R Z6889 u74 74),Z1762,Z1762⟩,Z2482,Z3670⟩,⟨⟨(R Z942 u20 20),Z5270,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1900 117),(R Z7162 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2664,(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4151 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,Z5445,Z1077,Z1077⟩,⟨Z1961,Z7298,Z1961,Z1961⟩,(R (R Z2717 u84 84) u120 120)⟩,⟨⟨Z290,(R Z4579 u120 120),Z290,Z290⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5674,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),Z7810,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z532,Z5003,Z532,Z532⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6733 u74 74),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,(R u62 Z2358 62),Z3472⟩,⟨⟨(R u71 Z740 71),(R (R Z5148 u20 20) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,Z6926,Z1814,Z1814⟩,(R u121 Z2548 121),Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),Z5486,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),(R Z7359 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z321 71),(R Z4683 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1386,Z5710,Z1386,Z1386⟩,Z2228,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z5031,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u65 Z1704 65),Z6758,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2394 126),Z3545⟩,⟨⟨(R u96 Z804 96),(R (R Z5170 u20 20) u84 84),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1830,Z7010,Z1830,Z1830⟩,(R Z2610 u122 122),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4224,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5542,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z7582,Z2030,Z2030⟩,Z2884⟩,⟨⟨(R u7 Z339 7),(R (R Z4919 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1473 u61 61),Z5755,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u44 (R u12 Z2251 12) 44),Z3326⟩,⟨⟨Z649,(R (R (R Z5070 u20 20) u84 84) u120 120),Z649,Z649⟩,⟨Z1750,Z6850,Z1750,Z1750⟩,Z2449,Z3620⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5227,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1857,(R Z7073 u74 74),Z1857,Z1857⟩,Z2649,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4395,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 Z1210 96),Z5575,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2079 u120 120),Z7699,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u121 Z2961 121)⟩,⟨⟨Z386,Z4969,Z386,Z386⟩,⟨(R Z1574 u32 32),Z5800,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2318 u61 61),Z3384⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z5113 u20 20) u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1768,(R Z6893 u74 74),Z1768,Z1768⟩,Z2500,Z3689⟩,⟨⟨(R Z966 u84 84),Z5277,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1911 117),Z7182,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2668,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4156 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1087,Z5456,Z1087,Z1087⟩,⟨Z1969,Z7309,Z1969,Z1969⟩,(R u117 Z2761 117)⟩,⟨⟨Z294,Z4594,Z294,Z294⟩,⟨Z1358,Z5681,Z1358,Z1358⟩,Z2161,(R u121 Z3059 121)⟩,⟨⟨(R Z543 u76 76),Z5007,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1659,(R (R Z6738 u28 28) u74 74),Z1659,Z1659⟩,(R u62 Z2365 62),Z3501⟩,⟨⟨(R u71 Z748 71),(R (R Z5152 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,Z6943,Z1818,Z1818⟩,Z2576,Z3780⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4182 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),Z5522,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z7428,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z326 71),(R Z4724 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,Z5719,Z1391,Z1391⟩,Z2234,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z620,Z5037,Z620,Z620⟩,⟨Z1724,(R Z6769 u28 28),Z1724,Z1724⟩,Z2408,Z3551⟩,⟨⟨(R u1 Z817 1),(R (R Z5178 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,Z7034,Z1834,Z1834⟩,Z2619,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4232,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5548 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z7637,Z2044,Z2044⟩,Z2897⟩,⟨⟨(R u7 Z343 7),Z4932,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5765 u120 120),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u44 (R u12 Z2255 12) 44),Z3339⟩,⟨⟨Z653,(R (R Z5096 u20 20) u84 84),Z653,Z653⟩,⟨Z1754,Z6864,Z1754,Z1754⟩,(R Z2453 u127 127),Z3644⟩,⟨⟨(R u90 Z907 90),Z5248,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1866 u108 108),(R Z7101 u74 74),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2656,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5657,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2083,(R Z7743 u28 28),Z2083,Z2083⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z398 1),(R Z4976 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1584 96),(R Z5820 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2332,Z3390⟩,⟨⟨(R u7 Z710 7),(R (R Z5131 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,(R Z6898 u74 74),Z1787,Z1787⟩,Z2504,Z3696⟩,⟨⟨Z1023,Z5285,Z1023,Z1023⟩,⟨Z1925,Z7200,Z1925,Z1925⟩,Z2678,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24586 ok24586)
