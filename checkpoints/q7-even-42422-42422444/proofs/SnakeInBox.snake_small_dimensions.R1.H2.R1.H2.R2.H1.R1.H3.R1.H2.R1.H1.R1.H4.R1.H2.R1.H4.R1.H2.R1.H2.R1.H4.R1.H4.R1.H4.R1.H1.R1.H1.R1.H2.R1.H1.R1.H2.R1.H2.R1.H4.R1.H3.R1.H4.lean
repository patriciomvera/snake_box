import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s29254 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913683047514123) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 1035922479812231212) (lf 1368227) (lf 1368227)) (node (lf 7449731147) (lf 7674728324857902694426) (lf 7449731147) (lf 7449731147)) (lf 62129856897103)) (node (node (lf 42334217805837) (lf 1117004865827602443) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 8043735291414593568844) (lf 11879702699) (lf 11879702699)) (lf 122060287918278) (lf 3195139)) (node (node (lf 1812111379) (lf 1008908577555300376) (lf 1812111379) (lf 1812111379)) (node (lf 35738356162593) (lf 6493884492663606050824) (lf 35738356162593) (lf 35738356162593)) (lf 6510338079) (lf 3506491)) (node (node (lf 33537319477269) (lf 8412634117704157593628) (lf 33537319477269) (lf 33537319477269)) (node (lf 14564335813) (lf 7453250294686092181516) (lf 14564335813) (lf 14564335813)) (lf 15369789637) (lf 3375473))) (node (node (node (lf 1597575) (lf 1035922481355735084) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 918836586081779770) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396644407632502292496) (lf 8560145022098342395936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13577312605488242360368)) (node (node (lf 139275) (lf 119856096477274) (lf 139275) (lf 139275)) (node (lf 7583703085) (lf 1026932872743518284) (lf 7583703085) (lf 7583703085)) (lf 16711950553) (lf 3293453)) (node (node (lf 10537312389) (lf 1117004865827602456) (lf 10537312389) (lf 10537312389)) (node (lf 14161600707) (lf 828744803935240200) (lf 14161600707) (lf 14161600707)) (lf 53332555735073) (lf 3227975)) (node (node (lf 720662262378037388) (lf 1008892085954936860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 5903633724897170210836) (lf 1663051) (lf 1663051)) (lf 1071984270166999238) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1116994970222805003) (lf 10000343173) (lf 10000343173)) (node (lf 11611234467) (lf 1026922977138868282) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 8560172049193664806954) (lf 14295916739) (lf 14295916739)) (lf 958549)) (node (node (lf 1695883) (lf 125353654616164) (lf 1695883) (lf 1695883)) (node (lf 12752191654) (lf 9150611997831264501844) (lf 12752191654) (lf 12752191654)) (lf 122610245066907) (lf 3326235)) (node (node (lf 48930482233367) (lf 126451354222616) (lf 48930482233367) (lf 48930482233367)) (node (lf 125907840311491) (lf 8560081958509419560968) (lf 125907840311491) (lf 125907840311491)) (lf 123709890896033) (lf 3391829)) (node (node (lf 10805829787) (lf 954857684640202796) (lf 10805829787) (lf 10805829787)) (node (lf 59928551710789) (lf 8560145015501272629268) (lf 59928551710789) (lf 59928551710789)) (lf 15638257893) (lf 126452897726475))) (node (node (node (lf 1368199) (lf 9060614208) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 1117009263874179136) (lf 11879686315) (lf 11879686315)) (node (lf 121510599237781) (lf 8560199074089963962416) (lf 121510599237781) (lf 121510599237781)) (lf 136904768684216)) (node (node (lf 3288604689) (lf 1026906483658555416) (lf 3288604689) (lf 3288604689)) (node (lf 104466155389082) (lf 9150612004428334268512) (lf 104466155389082) (lf 104466155389082)) (lf 6241820701) (lf 3309863)) (node (node (lf 102814874558611) (lf 8043618171436002656284) (lf 102814874558611) (lf 102814874558611)) (node (lf 13893165251) (lf 7010456379322219577356) (lf 13893165251) (lf 13893165251)) (lf 1876195) (lf 3318163)) (node (node (lf 53330676293661) (lf 8412670155297269645356) (lf 53330676293661) (lf 53330676293661)) (node (lf 114912724033677) (lf 8560036932408750424090) (lf 114912724033677) (lf 114912724033677)) (lf 130857051963562) (lf 125351036649483)))) (node (node (node (node (lf 155659) (lf 837764092583575559) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 954865381221597242) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 8560226083593100328986) (lf 14027448523) (lf 14027448523)) (lf 7449927727)) (node (node (lf 112709673787525) (lf 1026937269984591883) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 954875278705459276) (lf 11745452199) (lf 11745452199)) (lf 122059885166742) (lf 3482023)) (node (node (lf 14161191059) (lf 1116994970222805016) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 7969624018563054534664) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15101321435) (lf 3408193)) (node (node (lf 85837127663781805736280084) (lf 8043735265026314502172) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564237449) (lf 7674638245168773726220) (lf 14564237449) (lf 14564237449)) (lf 1892455) (lf 3482023))) (node (node (node (lf 1335443) (lf 94565516541963) (lf 1335443) (lf 1335443)) (node (lf 3288653833) (lf 8412670162993851039802) (lf 3288653833) (lf 3288653833)) (node (lf 14027448525) (lf 8781442903887011250214) (lf 14027448525) (lf 14027448525)) (lf 958515)) (node (node (lf 385035) (lf 1026943869403299936) (lf 385035) (lf 385035)) (node (lf 7583703057) (lf 1117004865827897420) (lf 7583703057) (lf 7583703057)) (lf 16711885013) (lf 3244303)) (node (node (lf 954848892909928580) (lf 116555749425176) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8338874188302428700867) (lf 8559982879317617229832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 12986944728738600452128) (lf 3195211)) (node (node (lf 990879889489035404) (lf 9150611967044938924060) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893214411) (lf 7969669061156398088212) (lf 13893214411) (lf 13893214411)) (lf 1908841) (lf 3441021))) (node (node (node (lf 1155205) (lf 116553870213131) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 954875276826345536) (lf 12550791339) (lf 12550791339)) (node (lf 1728659) (lf 972878686393663536) (lf 1728659) (lf 1728659)) (lf 2039929)) (node (node (lf 1433759) (lf 126452897808486) (lf 1433759) (lf 1433759)) (node (lf 2039993) (lf 8412724223781565628506) (lf 2039993) (lf 2039993)) (lf 999920078253867162) (lf 3473693)) (node (node (lf 48929945329673) (lf 774704902110019612) (lf 48929945329673) (lf 48929945329673)) (node (lf 13758931077) (lf 1044936277747367944) (lf 13758931077) (lf 13758931077)) (lf 141302345375905) (lf 3227993)) (node (node (lf 10671579287) (lf 1035922479140831276) (lf 10671579287) (lf 10671579287)) (node (lf 51132727140365) (lf 8560009908611962896406) (lf 51132727140365) (lf 51132727140365)) (lf 16040960227) (lf 102263641554968))) (node (node (node (lf 9731907717) (lf 136347495432203) (lf 9731907717) (lf 9731907717)) (node (lf 130304007577741) (lf 119854284357696) (lf 130304007577741) (lf 130304007577741)) (node (lf 972894631594852500) (lf 8781695110963702595632) (lf 972894631594852500) (lf 972894631594852500)) (lf 1711431637323710524)) (node (node (lf 10805715085) (lf 94562295316504) (lf 10805715085) (lf 10805715085)) (node (lf 4094124061) (lf 9150621013826612281444) (lf 4094124061) (lf 4094124061)) (lf 14832853197) (lf 3522857)) (node (node (lf 120409073901723) (lf 9150422815860589019164) (lf 120409073901723) (lf 120409073901723)) (node (lf 15503843527) (lf 7969687071156861091852) (lf 15503843527) (lf 15503843527)) (lf 15504007363) (lf 3514795)) (node (node (lf 87046201075363972919820304) (lf 8265123224305089069100) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8117504253868195217548) (lf 7453250302382673575962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584194605) (lf 9060614168)))) (node (node (node (node (lf 548883) (lf 918828887084204043) (lf 548883) (lf 548883)) (node (lf 1876131) (lf 1035930175722225722) (lf 1876131) (lf 1876131)) (node (lf 13893198023) (lf 828753601639006240) (lf 13893198023) (lf 13893198023)) (lf 131407076245678)) (node (node (lf 95118293049477) (lf 116555749425163) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 8486484170782192386124) (lf 16040452263) (lf 16040452263)) (lf 66526426865689) (lf 3211529)) (node (node (lf 1220629) (lf 125351036977176) (lf 1220629) (lf 1220629)) (node (lf 5033730115) (lf 6124985639985762959368) (lf 5033730115) (lf 5033730115)) (lf 14967070927) (lf 3522881)) (node (node (lf 88521223397525) (lf 954848890426392604) (lf 88521223397525) (lf 88521223397525)) (node (lf 15638077577) (lf 936849886958714892) (lf 15638077577) (lf 15638077577)) (lf 61029808136231) (lf 3375481))) (node (node (node (lf 1089541) (lf 918836583665713163) (lf 1089541) (lf 1089541)) (node (lf 162734700625958) (lf 8412697184591615311930) (lf 162734700625958) (lf 162734700625958)) (node (lf 14027432081) (lf 909828290939273254) (lf 14027432081) (lf 14027432081)) (lf 811091)) (node (node (lf 81605370723245044590002182) (lf 123154362925152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879694480) (lf 981901274516242516) (lf 11879694480) (lf 11879694480)) (lf 52232909840411) (lf 3162391)) (node (node (lf 1252017190694215686) (lf 1117012562409111576) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 55531042086981) (lf 7674566185375712411656) (lf 55531042086981) (lf 55531042086981)) (lf 123710025179345) (lf 3440973)) (node (node (lf 4228128799) (lf 7527109346167288709164) (lf 4228128799) (lf 4228128799)) (node (lf 13893198019) (lf 8560009907512451268628) (lf 13893198019) (lf 13893198019)) (lf 66528037642343) (lf 3359103))) (node (node (node (lf 1613957) (lf 119856096297024) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 1035940071326974016) (lf 26941055131661) (lf 26941055131661)) (node (lf 46734814781461) (lf 8560145030894435418160) (lf 46734814781461) (lf 46734814781461)) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 1117019160754192486) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 8486529214475047567450) (lf 34638576050203) (lf 34638576050203)) (lf 6510321755) (lf 3211553)) (node (node (lf 32437673631771) (lf 8264916049926136627228) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 7453367386077380771848) (lf 125908377247941) (lf 125908377247941)) (lf 9445746397716005126304) (lf 3391835)) (node (node (lf 14966579351) (lf 8043699245025388494892) (lf 14966579351) (lf 14966579351)) (node (lf 100344827939109294114947084) (lf 7969786155846221561878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040878283) (lf 116553869885451))) (node (node (node (lf 221195) (lf 981896878281670732) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 123152819290176) (lf 3288719403) (lf 3288719403)) (node (lf 14564352151) (lf 1071965575314260038) (lf 14564352151) (lf 14564352151)) (lf 17181802716)) (node (node (lf 11879456905) (lf 1026915279751708696) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 909808496441638932) (lf 1564735) (lf 1564735)) (lf 15101304989) (lf 3440941)) (node (node (lf 8043618172539944263818) (lf 1008892084880932892) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15637995717) (lf 7453205258689818394636) (lf 15637995717) (lf 15637995717)) (lf 1876069) (lf 3457381)) (node (node (lf 88521290514576) (lf 9150566939844758159404) (lf 88521290514576) (lf 88521290514576)) (node (lf 8707854109071898083468) (lf 8560054946807259938842) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941733) (lf 774704900767711243)))) (node (node (node (node (lf 1204357) (lf 1008900883591462956) (lf 1204357) (lf 1204357)) (node (lf 1876101) (lf 8043699252721969889338) (lf 1876101) (lf 1876101)) (node (lf 16040714439) (lf 7305703374689027883040) (lf 16040714439) (lf 16040714439)) (lf 62129454063665)) (node (node (lf 6346382602072256233604) (lf 1026940568519524363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 8486511192379956658252) (lf 4362477615) (lf 4362477615)) (lf 15101272277) (lf 3178765)) (node (node (lf 83418980732527781374738436) (lf 1008918473160097816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 13624713411) (lf 8559955857719852957704) (lf 13624713411) (lf 13624713411)) (lf 53332690051105) (lf 3227973)) (node (node (lf 88521223348365) (lf 981870488190664732) (lf 88521223348365) (lf 88521223348365)) (node (lf 1044949476048404616) (lf 7969903243938975268876) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 128108608643239) (lf 3473785))) (node (node (node (lf 1409392645) (lf 1008908580441292858) (lf 1409392645) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 8486511182484352008250) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 1044936279760633894) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 1433745) (lf 1035953265466703883) (lf 1433745) (lf 1433745)) (node (lf 1515669) (lf 1008922872280514644) (lf 1515669) (lf 1515669)) (lf 12765561280206010400794) (lf 3490073)) (node (node (lf 18143619768341) (lf 1117015860944044056) (lf 18143619768341) (lf 18143619768341)) (node (lf 13758931139) (lf 7969741112153366380552) (lf 13758931139) (lf 13758931139)) (lf 123710025113761) (lf 3211601)) (node (node (lf 6375596059) (lf 8486340038001930223660) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 8560036929110215540756) (lf 1679437) (lf 1679437)) (lf 7584161893) (lf 3473791))) (node (node (node (lf 319495) (lf 125351036977163) (lf 319495) (lf 319495)) (node (lf 11068532859376786292748) (lf 1008922871206674496) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 102762974726248130400632852) (lf 7674737344151785357360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136904835801273)) (node (node (lf 5435957261) (lf 774704900767711256) (lf 5435957261) (lf 5435957261)) (node (lf 11584825526706189451290) (lf 9150621008329054142554) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6510321749) (lf 3162407)) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1468216364241534982) (lf 6125012663782550487052) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 6913040483) (lf 3539291)) (node (node (lf 35736342749209) (lf 918828889500385324) (lf 35736342749209) (lf 35736342749209)) (node (lf 130305886871749) (lf 7969849206241004863510) (lf 130305886871749) (lf 130305886871749)) (lf 130857723248842) (lf 123154362794008))) (node (node (node (lf 1269899) (lf 1035940071326973963) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 1117018059967332416) (lf 7449468971) (lf 7449468971)) (node (lf 14967005383) (lf 7969903274725300846660) (lf 14967005383) (lf 14967005383)) (lf 210014640521278)) (node (node (lf 14027202705) (lf 102258876825624) (lf 14027202705) (lf 14027202705)) (node (lf 12819325103) (lf 909815093511405600) (lf 12819325103) (lf 12819325103)) (lf 8265136760400524181660) (lf 3359035)) (node (node (lf 18143888236565) (lf 1116978477548437532) (lf 18143888236565) (lf 18143888236565)) (node (lf 14027382921) (lf 7674593209172499939340) (lf 14027382921) (lf 14027382921)) (lf 13134604257418382426180) (lf 3424615)) (node (node (lf 123156108132496) (lf 9150593961442522431532) (lf 123156108132496) (lf 123156108132496)) (node (lf 6376005711) (lf 8191147086930162090010) (lf 6376005711) (lf 6376005711)) (lf 15906676909) (lf 954848888546885643))))) (node (node (node (node (node (lf 90117) (lf 85770967580700) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 9150620983040286703660) (lf 1400995) (lf 1400995)) (node (lf 6375989319) (lf 7969876230037792391194) (lf 6375989319) (lf 6375989319)) (lf 7584211023)) (node (node (lf 80999653353768227677749252) (lf 981901273039798283) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8265096220299510841420) (lf 11879702695) (lf 11879702695)) (lf 122060287918230) (lf 3252619)) (node (node (lf 1812127763) (lf 1026922976333217816) (lf 1812127763) (lf 1812127763)) (node (lf 1441187619047702576) (lf 7231754255613330292744) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 6376087631) (lf 3522875)) (node (node (lf 51129505521677) (lf 8486421093999130017820) (lf 51129505521677) (lf 51129505521677)) (node (lf 15638077637) (lf 7969759128750899150860) (lf 15638077637) (lf 15638077637)) (lf 15638241477) (lf 3408241))) (node (node (node (lf 1204363) (lf 1035922479140667403) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 9150503897146556252218) (lf 15503515811) (lf 15503515811)) (node (lf 12396716465226540220432) (lf 828755801064947750) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 13577312604388730732592)) (node (node (lf 647185) (lf 1117012562409111563) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 9150611993433217990732) (lf 62126769446957) (lf 62126769446957)) (lf 2040025) (lf 3326221)) (node (node (lf 117108525670533) (lf 1008922871206674456) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235342531) (lf 7010438362724686807048) (lf 15235342531) (lf 15235342531)) (lf 53332287299617) (lf 3260743)) (node (node (lf 990879889489084564) (lf 9150593952646429409308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99739700883462732043010058) (lf 6124994653782087483412) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1071984270166999206) (lf 3375485))) (node (node (node (lf 1122437) (lf 1116994971498381370) (lf 1122437) (lf 1122437)) (node (lf 12550774955) (lf 9150611983537613340730) (lf 12550774955) (lf 12550774955)) (node (lf 14295916691) (lf 855785096081817648) (lf 14295916691) (lf 14295916691)) (lf 991351)) (node (node (lf 1302663) (lf 1117018060974129252) (lf 1302663) (lf 1302663)) (node (lf 12752191638) (lf 1035944470044786772) (lf 12752191638) (lf 12752191638)) (lf 122610245001371) (lf 3375389)) (node (node (lf 48929945346057) (lf 1117019159478976536) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182403) (lf 8781442887394336833544) (lf 125908377182403) (lf 125908377182403)) (lf 141302345441489) (lf 3424597)) (node (node (lf 10805829783) (lf 981879282807078956) (lf 10805829783) (lf 10805829783)) (node (lf 42336231399437) (lf 6125039690877872898070) (lf 42336231399437) (lf 42336231399437)) (lf 16712016103) (lf 85763786211339))) (node (node (node (lf 1630343) (lf 7516717067) (lf 1630343) (lf 1630343)) (node (lf 11611234445) (lf 1008926169741606976) (lf 11611234445) (lf 11611234445)) (node (lf 119311307415701) (lf 8191291214212866113584) (lf 119311307415701) (lf 119311307415701)) (lf 893021)) (node (node (lf 5436088337) (lf 85769423388696) (lf 5436088337) (lf 5436088337)) (node (lf 12550750362) (lf 9150621011627589025888) (lf 12550750362) (lf 12550750362)) (lf 6241755165) (lf 3408169)) (node (node (lf 120407060603027) (lf 8264979100320919928860) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630403) (lf 7305604284502109274124) (lf 1630403) (lf 1630403)) (lf 15369789635) (lf 3408225)) (node (node (lf 53330676293657) (lf 8486457131592242069548) (lf 53330676293657) (lf 53330676293657)) (node (lf 121510062301325) (lf 6494019610548032061466) (lf 121510062301325) (lf 121510062301325)) (lf 1941613) (lf 126452897726488)))) (node (node (node (node (lf 286731) (lf 837764092583575563) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 981886979388473402) (lf 15235113123) (lf 15235113123)) (node (lf 14027448519) (lf 8781587012478017601562) (lf 14027448519) (lf 14027448519)) (lf 13503521126143398363182)) (node (node (lf 95118293082253) (lf 1026937272601968724) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9150539935839179931724) (lf 12819226795) (lf 12819226795)) (lf 1777753) (lf 3514795)) (node (node (lf 10403111059) (lf 112155286831128) (lf 10403111059) (lf 10403111059)) (node (lf 1441187618913386528) (lf 8559919828922833928200) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 123710025195727) (lf 3440961)) (node (node (lf 85837127663781805736280076) (lf 8265096193911231774748) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15637979273) (lf 8560081960708442816524) (lf 15637979273) (lf 15637979273)) (lf 61029942616135) (lf 3539313))) (node (node (node (lf 1597587) (lf 1116987273641295883) (lf 1597587) (lf 1597587)) (node (lf 7046832167) (lf 954865383100809274) (lf 7046832167) (lf 7046832167)) (node (lf 123709085573325) (lf 855785095410728998) (lf 123709085573325) (lf 123709085573325)) (lf 974947)) (node (node (lf 647179) (lf 1026943867054456843) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 8265123246295321624660) (lf 97318457409680) (lf 97318457409680)) (lf 16711950553) (lf 3260687)) (node (node (lf 1237015) (lf 1117009263874179096) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 6125039683181291503624) (lf 1613893) (lf 1613893)) (lf 12986944727638820388896) (lf 3244363)) (node (node (lf 1302559) (lf 9150620974244193681436) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 8559964871516177481748) (lf 120410282221763) (lf 120410282221763)) (lf 62129454243941) (lf 3473789))) (node (node (node (lf 13221601413) (lf 116557561364544) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 981896874993221696) (lf 12550758563) (lf 12550758563)) (node (lf 14698569923) (lf 1044936280431722544) (lf 14698569923) (lf 14698569923)) (lf 13872496543863466164312)) (node (node (lf 1695903) (lf 126451354222603) (lf 1695903) (lf 1695903)) (node (lf 1531963) (lf 8486511200076538052698) (lf 1531963) (lf 1531963)) (lf 999920078253801626) (lf 3490077)) (node (node (lf 48930482233353) (lf 7527046286976412385308) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369674949) (lf 1071957875511640072) (lf 15369674949) (lf 15369674949)) (lf 9445746397716005191888) (lf 3277145)) (node (node (lf 12819095707) (lf 94565516705836) (lf 12819095707) (lf 12819095707)) (node (lf 59928820162573) (lf 828753600967917590) (lf 59928820162573) (lf 59928820162573)) (lf 16040960203) (lf 102263909990424))) (node (node (node (lf 79174032212100) (lf 136348770959424) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218125) (lf 1117012562409111616) (lf 15906218125) (lf 15906218125)) (node (lf 990909030104334484) (lf 909834889216999492) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105581)) (node (node (lf 11879456909) (lf 918828887084204056) (lf 11879456909) (lf 11879456909)) (node (lf 4362575917) (lf 1117018059967430756) (lf 4362575917) (lf 4362575917)) (lf 14832853149) (lf 3195179)) (node (node (lf 120409073868947) (lf 918820090991345692) (lf 120409073868947) (lf 120409073868947)) (node (lf 1892551) (lf 8191048000041778364428) (lf 1892551) (lf 1892551)) (lf 15504007331) (lf 3375461)) (node (node (lf 87046201075363972919787536) (lf 8412697176895033917484) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8707800064226900869260) (lf 7674611231267590848538) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315693645) (lf 136348502523928)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417349) (lf 102262098100282) (lf 1417349) (lf 1417349)) (node (lf 14966972619) (lf 8560036935707285307424) (lf 14966972619) (lf 14966972619)) (lf 62129856913489)) (node (node (lf 112710479093893) (lf 1117009263874179083) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 981896876469731404) (lf 16040583343) (lf 16040583343)) (lf 66526963769369) (lf 3227913)) (node (node (lf 46730922074131) (lf 126450682822680) (lf 46730922074131) (lf 46730922074131)) (node (lf 6644342851) (lf 6493920521460625080328) (lf 6644342851) (lf 6644342851)) (lf 14967070879) (lf 3547567)) (node (node (lf 88521223397517) (lf 9150539909450900865052) (lf 88521223397517) (lf 88521223397517)) (node (lf 15638143113) (lf 7453340366678639755276) (lf 15638143113) (lf 15638143113)) (lf 108203214782563847118798918) (lf 3408249))) (node (node (node (lf 872488965) (lf 918836587893719098) (lf 872488965) (lf 872488965)) (node (lf 1333122667527847944) (lf 981886980865081402) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 123709085556881) (lf 936849888703545382) (lf 123709085556881) (lf 123709085556881)) (lf 811059)) (node (node (lf 1187979) (lf 123152819290123) (lf 1187979) (lf 1187979)) (node (lf 11879678096) (lf 9150566961834990714964) (lf 11879678096) (lf 11879678096)) (lf 12765570287955625001034) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 1026943867054456856) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 55531042021381) (lf 7969714090555602108424) (lf 55531042021381) (lf 55531042021381)) (lf 141302345490649) (lf 3457357)) (node (node (lf 6375612447) (lf 7822257251347178405932) (lf 6375612447) (lf 6375612447)) (node (lf 14698537163) (lf 6494001592850987663380) (lf 14698537163) (lf 14698537163)) (lf 7584161895) (lf 3383707))) (node (node (node (lf 1105927) (lf 123154362794048) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 112157702848576) (lf 33538393350157) (lf 33538393350157)) (node (lf 51133264076869) (lf 7305793455477668479024) (lf 51133264076869) (lf 51133264076869)) (lf 141303956185305)) (node (node (lf 1140957193) (lf 136348502524016) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455804051498) (lf 1026940569324912730) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241869909) (lf 3244321)) (node (node (lf 32437539397651) (lf 8412490002516081475612) (lf 32437539397651) (lf 32437539397651)) (node (lf 117111747289221) (lf 7674728314962298044424) (lf 117111747289221) (lf 117111747289221)) (lf 9445746397715736690848) (lf 3440987)) (node (node (lf 14966841503) (lf 8265060173910305767468) (lf 14966841503) (lf 14966841503)) (node (lf 100344827939107644646129676) (lf 8560081966206000955414) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040878251) (lf 119855827861528))) (node (node (node (lf 352267) (lf 1008918473160097803) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1117015860944044096) (lf 4228259887) (lf 4228259887)) (node (lf 14967054535) (lf 936859785516154954) (lf 14967054535) (lf 14967054535)) (lf 7449862207)) (node (node (lf 14026940553) (lf 1035922479140667416) (lf 14026940553) (lf 14026940553)) (node (lf 4362592315) (lf 909809595953266710) (lf 4362592315) (lf 4362592315)) (lf 14832804045) (lf 3457325)) (node (node (lf 8043618171440365453450) (lf 1026906483658850332) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13356277897) (lf 6494001588452941152268) (lf 13356277897) (lf 13356277897)) (lf 107598678076773038304280644) (lf 3506533)) (node (node (lf 1008894837821505680) (lf 8412724198492798189612) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1695823) (lf 8781415875692177211418) (lf 1695823) (lf 1695823)) (lf 1941709) (lf 837755296490422283)))) (node (node (node (node (lf 1335429) (lf 1008900880973791243) (lf 1335429) (lf 1335429)) (node (lf 125355869618308) (lf 8265060181606887161914) (lf 125355869618308) (lf 125355869618308)) (node (lf 16040845519) (lf 7969786161343779700768) (lf 16040845519) (lf 16040845519)) (lf 13577312605488510992464)) (node (node (lf 7526974222789667537028) (lf 1026940571136852058) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 1008918474234003532) (lf 7583703087) (lf 7583703087)) (lf 1777877) (lf 3195149)) (node (node (lf 10537312403) (lf 1026932871938015256) (lf 10537312403) (lf 10537312403)) (node (lf 14161584323) (lf 5903633718300100444168) (lf 14161584323) (lf 14161584323)) (lf 53332690018385) (lf 3342661)) (node (node (lf 121506840682645) (lf 9150566931048665137180) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044953874094915720) (lf 8191264172823892541452) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 131407277777095) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 1008908578629353530) (lf 102816082665643) (lf 102816082665643)) (node (lf 6107603027) (lf 1071957877524906022) (lf 6107603027) (lf 6107603027)) (lf 1851602)) (node (node (lf 1695889) (lf 125351842578439) (lf 1695889) (lf 1695889)) (node (lf 1507476) (lf 9150593983432754987092) (lf 1507476) (lf 1507476)) (lf 122610379350171) (lf 3162395)) (node (node (lf 13745439023113) (lf 1035953265466703896) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295802051) (lf 828759097586614280) (lf 14295802051) (lf 14295802051)) (lf 141302345490593) (lf 3244369)) (node (node (lf 4228112407) (lf 837764096207568940) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 7969786154746709934100) (lf 44535388921925) (lf 44535388921925)) (lf 8121032805) (lf 3506559))) (node (node (node (lf 581639) (lf 125353654517824) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1026937269984591936) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726246480931749908) (lf 7969885249331675054128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140754200363224)) (node (node (lf 2214731785) (lf 837755296490422296) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 1117012562409291866) (lf 105015911211163) (lf 105015911211163)) (lf 6510321741) (lf 3211559)) (node (node (lf 87421711769747) (lf 837755296893321244) (lf 87421711769747) (lf 87421711769747)) (node (lf 12027736546106338197510) (lf 6272586616372495335436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 6778806339) (lf 3162463)) (node (node (lf 35736342732825) (lf 9150503889449974857772) (lf 35736342732825) (lf 35736342732825)) (node (lf 112713566560397) (lf 6272613645666841002010) (lf 112713566560397) (lf 112713566560397)) (lf 130857723248810) (lf 123151744958475))) (node (node (node (lf 1400971) (lf 112157702848519) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 126451354222656) (lf 4228243495) (lf 4228243495)) (node (lf 14967005335) (lf 8781695121958818873412) (lf 14967005335) (lf 14967005335)) (lf 210014103650366)) (node (node (lf 7674638256168252833928) (lf 918836583665713176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325087) (lf 101166210785318) (lf 12819325087) (lf 12819325087)) (lf 1826911) (lf 3391803)) (node (node (lf 18143888236557) (lf 7822338307344378200092) (lf 18143888236557) (lf 18143888236557)) (node (lf 15638143175) (lf 8560036924712169029644) (lf 15638143175) (lf 15638143175)) (lf 13134604257418583777348) (lf 3457383)) (node (node (lf 123156108116112) (lf 8486529189186280128556) (lf 123156108116112) (lf 123156108116112)) (node (lf 7449747535) (lf 8560081968405024210970) (lf 7449747535) (lf 7449747535)) (lf 15906480301) (lf 981870486713761803))))) (node (node (node (node (node (lf 155653) (lf 85769423388683) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 1116987273641852972) (lf 1859747) (lf 1859747)) (node (lf 7449731143) (lf 7969930273233320935450) (lf 7449731143) (lf 7449731143)) (lf 7584210991)) (node (node (lf 81000833945388945089052676) (lf 1008922873824018516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8412670172889455689804) (lf 12819243183) (lf 12819243183)) (lf 118761350283414) (lf 3350935)) (node (node (lf 10134659219) (lf 1035930175722176536) (lf 10134659219) (lf 10134659219)) (node (lf 1441187619047702560) (lf 7453115184498247565320) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 6376087583) (lf 3350935)) (node (node (lf 85835946946058649289785356) (lf 918820093407363100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 14027366537) (lf 8191120057635816423436) (lf 14027366537) (lf 14027366537)) (lf 15906676933) (lf 3441009))) (node (node (node (lf 1335435) (lf 94565516541959) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 8043735281518988918842) (lf 15503581351) (lf 15503581351)) (node (lf 12396716473473078771728) (lf 828759099599880230) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974965)) (node (node (lf 90119) (lf 1117012563684425818) (lf 90119) (lf 90119)) (node (lf 4362477585) (lf 1035940071998275660) (lf 4362477585) (lf 4362477585)) (lf 15101272277) (lf 3162383)) (node (node (lf 14295474325) (lf 1026937269984591896) (lf 14295474325) (lf 14295474325)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (lf 12986944728738600517712) (lf 3342663)) (node (node (lf 990879889489084556) (lf 8486529180390187106332) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175202411205714526218) (lf 6493929535256949604372) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 13221568645) (lf 112155286831115) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 9150620990736868098106) (lf 102816082649251) (lf 102816082649251)) (node (lf 1794259) (lf 891813893100847152) (lf 1794259) (lf 1794259)) (lf 8121147495)) (node (node (lf 1433735) (lf 1117018059967332363) (lf 1433735) (lf 1433735)) (node (lf 12349390998) (lf 9150621005030519259220) (lf 12349390998) (lf 12349390998)) (lf 120410684874907) (lf 3391773)) (node (node (lf 18143619751945) (lf 136347495825432) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295867589) (lf 891813890416492552) (lf 14295867589) (lf 14295867589)) (lf 123709622460577) (lf 3490133)) (node (node (lf 12819112095) (lf 1008900880973955116) (lf 12819112095) (lf 12819112095)) (node (lf 51132727140421) (lf 828750302432985110) (lf 51132727140421) (lf 51132727140421)) (lf 16712016101) (lf 94567060045848))) (node (node (node (lf 1122313) (lf 136347495432199) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 1026940568519524416) (lf 11879686285) (lf 11879686285)) (node (lf 990910679573217476) (lf 8560262124484747264048) (lf 990910679573217476) (lf 990910679573217476)) (lf 892989)) (node (node (lf 5436219409) (lf 1116978477548142616) (lf 5436219409) (lf 5436219409)) (node (lf 4362575931) (lf 1117015860944175200) (lf 4362575931) (lf 4362575931)) (lf 15101305051) (lf 3424553)) (node (node (lf 120409073885339) (lf 8412553052910864777244) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503777987) (lf 7453178237092054122508) (lf 15503777987) (lf 15503777987)) (lf 15369789603) (lf 3440993)) (node (node (lf 87045020344130017658339344) (lf 954857686519414828) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130305886822541) (lf 828755800259641370) (lf 130305886822541) (lf 130305886822541)) (lf 7584194661) (lf 126450682494987)))) (node (node (node (node (lf 548875) (lf 94562295316491) (lf 548875) (lf 548875)) (node (lf 1417379) (lf 1008908577555349562) (lf 1417379) (lf 1417379)) (node (lf 14966989007) (lf 8781650062872800903194) (lf 14966989007) (lf 14966989007)) (lf 16040911055)) (node (node (lf 112710479126669) (lf 1035944469373550603) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 8265123241897275113548) (lf 16040452267) (lf 16040452267)) (lf 66526963769429) (lf 3383707)) (node (node (lf 14161240211) (lf 116553870213144) (lf 14161240211) (lf 14161240211)) (node (lf 1597507) (lf 5534689829625983565832) (lf 1597507) (lf 1597507)) (lf 123710025195679) (lf 3473729)) (node (node (lf 85837127663780156267462668) (lf 8412670146501176623132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15638143185) (lf 882806691430170636) (lf 15638143185) (lf 15638143185)) (lf 61029942616103) (lf 3391859))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 1597603) (lf 1597603)) (node (lf 7046750217) (lf 9150539925943575281722) (lf 7046750217) (lf 7046750217)) (node (lf 15101206735) (lf 882806693175001126) (lf 15101206735) (lf 15101206735)) (lf 974931)) (node (node (lf 385055) (lf 1035951068658057312) (lf 385055) (lf 385055)) (node (lf 11879694508) (lf 8412697198885266473044) (lf 11879694508) (lf 11879694508)) (lf 1794139) (lf 3326223)) (node (node (lf 10256524826167014998022) (lf 1026940568519524376) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 46734412128323) (lf 6493974564656153624584) (lf 46734412128323) (lf 46734412128323)) (lf 123710025212121) (lf 3375437)) (node (node (lf 2214846491) (lf 1116978477548830748) (lf 2214846491) (lf 2214846491)) (node (lf 13758980291) (lf 7674539170375017906196) (lf 13758980291) (lf 13758980291)) (lf 66527500755045) (lf 3506557))) (node (node (node (lf 1220741) (lf 119855827861568) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 1008918473160097856) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569875) (lf 1071957878195994672) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583272)) (node (node (lf 1695919) (lf 1117019160485757030) (lf 1695919) (lf 1695919)) (node (lf 34638710399019) (lf 1008926170815397978) (lf 34638710399019) (lf 34638710399019)) (lf 990912328639266970) (lf 3522845)) (node (node (lf 10330573015638421438472) (lf 7822194192156302082076) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 14295801989) (lf 7969849198544423469064) (lf 14295801989) (lf 14295801989)) (lf 8302034753247350751392) (lf 3342681)) (node (node (lf 14966579355) (lf 1116987273641459756) (lf 14966579355) (lf 14966579355)) (node (lf 51132458639373) (lf 7969741119849947774998) (lf 51132458639373) (lf 51132458639373)) (lf 15906660523) (lf 4295163915))) (node (node (node (lf 1138699) (lf 954875276826345483) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1026943867054456896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573102740) (lf 936856486981271620) (lf 990910679573102740) (lf 990910679573102740)) (lf 2105565)) (node (node (lf 14026940557) (lf 954857684640038936) (lf 14026940557) (lf 14026940557)) (node (lf 4362575901) (lf 1117019159479058534) (lf 4362575901) (lf 4362575901)) (lf 15101305045) (lf 3375405)) (node (node (lf 6862900449933387776138) (lf 954848888547180572) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14027382981) (lf 8559982881516640485388) (lf 14027382981) (lf 14027382981)) (lf 1859779) (lf 3391845)) (node (node (lf 123705863954589) (lf 8486484153190006341676) (lf 123705863954589) (lf 123705863954589)) (node (lf 8707854109071898132620) (lf 7969759136447480545306) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7315693613) (lf 136347495104523)))) (node (node (node (node (lf 1106053) (lf 981879282806915083) (lf 1106053) (lf 1106053)) (node (lf 1876141) (lf 1116994970222854202) (lf 1876141) (lf 1876141)) (node (lf 16040714443) (lf 7969759139746015428640) (lf 16040714443) (lf 16040714443)) (lf 62129856913457)) (node (node (lf 112711552835717) (lf 1008926169741606923) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 9150566957436944203852) (lf 1450033) (lf 1450033)) (lf 1549291054346960920) (lf 3260681)) (node (node (lf 46731190542357) (lf 7516717080) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033746499) (lf 7010429355525432049672) (lf 5033746499) (lf 5033746499)) (lf 1008928926708908190) (lf 3178821)) (node (node (lf 86322065875085) (lf 8265123215508996046876) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044953874766020804) (lf 7969876222341210996748) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 108203214782563847118798886) (lf 3424633))) (node (node (node (lf 1409359877) (lf 954865381221548043) (lf 1409359877) (lf 1409359877)) (node (lf 162734700625928) (lf 9150566947541339553850) (lf 162734700625928) (lf 162734700625928)) (node (lf 15101206673) (lf 972878685722574886) (lf 15101206673) (lf 15101206673)) (lf 679987)) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 3959840803) (lf 8412724220483030745172) (lf 3959840803) (lf 3959840803)) (lf 12765570287955625000986) (lf 3277079)) (node (node (lf 1237139) (lf 1035951066443415576) (lf 1237139) (lf 1237139)) (node (lf 11953868503918561476612) (lf 8560009900915381501960) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 123710025179297) (lf 3490125)) (node (node (lf 2080595991) (lf 8264979109117012951084) (lf 2080595991) (lf 2080595991)) (node (lf 14698504387) (lf 828753600833699860) (lf 14698504387) (lf 14698504387)) (lf 8121032807) (lf 3408255))) (node (node (node (lf 73735) (lf 123151745286155) (lf 73735) (lf 73735)) (node (lf 11068316686594672508940) (lf 1117004865827602496) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 48933972254741) (lf 8560172052492199690288) (lf 48933972254741) (lf 48933972254741)) (lf 141303956185273)) (node (node (lf 2214731789) (lf 136347495825419) (lf 2214731789) (lf 2214731789)) (node (lf 11584834534455804051482) (lf 9150612001129799385178) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6241869901) (lf 3277089)) (node (node (lf 50031738724379) (lf 8486276978811053899804) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 7674755336560062316552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9445746396616225063072) (lf 3473755)) (node (node (lf 1318945) (lf 8412634126500250615852) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 8781442895090918227990) (lf 114912724082885) (lf 114912724082885)) (lf 16040681643) (lf 119852807421963))) (node (node (node (lf 614411) (lf 1008918476045942860) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1035953265466703936) (lf 7449485359) (lf 7449485359)) (node (lf 14967054487) (lf 999917876880851032) (lf 14967054487) (lf 14967054487)) (lf 210014640652382)) (node (node (lf 11879587985) (lf 94565516541976) (lf 11879587985) (lf 11879587985)) (node (lf 4362592303) (lf 909811794976522266) (lf 4362592303) (lf 4362592303)) (lf 14832803997) (lf 3506477)) (node (node (lf 8043618172539877081226) (lf 1035913683047809052) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14564335815) (lf 828753600296828940) (lf 14564335815) (lf 14564335815)) (lf 13134604257418583777378) (lf 3539301)) (node (node (lf 123156108132508) (lf 8486511174787770613804) (lf 123156108132508) (lf 123156108132508)) (node (lf 5436465227) (lf 828759098794573850) (lf 5436465227) (lf 5436465227)) (lf 1941677) (lf 85766202163211)))) (node (node (node (node (lf 1597573) (lf 1026915279751708683) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 8412634134196832010298) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 8560081971703559094304) (lf 1712209) (lf 1712209)) (lf 13577312605488510992432)) (node (node (lf 7527046280383705464964) (lf 1035947767908483083) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 9150593979034708475980) (lf 62126769446959) (lf 62126769446959)) (lf 16711885013) (lf 3244301)) (node (node (lf 117108525670547) (lf 1035940071326973976) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 6124994647185017716744) (lf 15235326147) (lf 15235326147)) (lf 53332690018337) (lf 3162439)) (node (node (lf 121506840682637) (lf 8412724189696705167388) (lf 121506840682637) (lf 121506840682637)) (node (lf 1044953874766020744) (lf 8781559983183671934988) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 131407143526567) (lf 3539321))) (node (node (node (lf 4630683653) (lf 1035930175722176523) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 9150593969139103825978) (lf 11745468587) (lf 11745468587)) (node (lf 1745107) (lf 828759099868315690) (lf 1745107) (lf 1745107)) (lf 991349)) (node (node (lf 1302667) (lf 125353386180708) (lf 1302667) (lf 1302667)) (node (lf 12819308711) (lf 8486529211176512684116) (lf 12819308711) (lf 12819308711)) (lf 121510733373595) (lf 3244315)) (node (node (lf 48929945346069) (lf 125351842578456) (lf 48929945346069) (lf 48929945346069)) (node (lf 15369543875) (lf 7305703361494888349704) (lf 15369543875) (lf 15369543875)) (lf 123709890961617) (lf 3260753)) (node (node (lf 6375596055) (lf 9150422824656682041388) (lf 6375596055) (lf 6375596055)) (node (lf 59928820162635) (lf 8560081965106489327636) (lf 59928820162635) (lf 59928820162635)) (lf 8121098345) (lf 3539327))) (node (node (node (lf 1122439) (lf 126452897726528) (lf 1122439) (lf 1122439)) (node (lf 11068532865973856059404) (lf 1035944469373550656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400518164) (lf 8560181059691454447664) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754200363192)) (node (node (lf 3288473609) (lf 85766202163224) (lf 3288473609) (lf 3288473609)) (node (lf 12752216234) (lf 8486529217773582450784) (lf 12752216234) (lf 12752216234)) (lf 6510321693) (lf 3227943)) (node (node (lf 102815008792731) (lf 7527109337371195686940) (lf 102815008792731) (lf 102815008792731)) (node (lf 1468229558850871302) (lf 6493947545257412608012) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 6778806307) (lf 3244383)) (node (node (lf 53328528777241) (lf 8043735273822407524396) (lf 53328528777241) (lf 53328528777241)) (node (lf 121509793849485) (lf 7674566195271317061658) (lf 121509793849485) (lf 121509793849485)) (lf 130857723052202) (lf 123154631229464))) (node (node (node (lf 1663115) (lf 112159246647372) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1117019159478976576) (lf 7449468967) (lf 7449468967)) (lf 14161600663) (lf 17249018081)) (node (node (lf 1204243) (lf 954865381221548056) (lf 1204243) (lf 1204243)) (node (lf 105015844126878) (lf 101166881873968) (lf 105015844126878) (lf 105015844126878)) (lf 6510338139) (lf 3440955)) (node (node (lf 33537051025421) (lf 8043699236229295472668) (lf 33537051025421) (lf 33537051025421)) (node (lf 14564253833) (lf 828755799320117260) (lf 14564253833) (lf 14564253833)) (lf 15638241507) (lf 3162479)) (node (node (lf 6644097059) (lf 1026915280557473836) (lf 6644097059) (lf 6644097059)) (node (lf 5302214727) (lf 909828290133966874) (lf 5302214727) (lf 5302214727)) (lf 1957999) (lf 1008892084880637963))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 918836583665762362) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 8191291202118238208026) (lf 7449862223) (lf 7449862223)) (lf 7449927759)) (node (node (lf 81000834017446539126980612) (lf 1008922874092453972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 8486457149184428113996) (lf 16040468655) (lf 16040468655)) (lf 122060287819926) (lf 3449251)) (node (node (lf 10403094675) (lf 102262098051096) (lf 10403094675) (lf 10403094675)) (node (lf 11806208975238779502624) (lf 7674476113383164837896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 12913153249393756454942) (lf 3375425)) (node (node (lf 85837127537679366701088780) (lf 9150503880653881835548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15638143173) (lf 8781415867995595816972) (lf 15638143173) (lf 15638143173)) (lf 1062977070778040516) (lf 3457393))) (node (node (node (lf 1597579) (lf 94567060602924) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 8265096210403906191418) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078755344) (lf 8560081975002093977638) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 958547)) (node (node (lf 253963) (lf 1026943867054456839) (lf 253963) (lf 253963)) (node (lf 7583834161) (lf 9150621000632472748108) (lf 7583834161) (lf 7583834161)) (lf 136904298930389) (lf 3211535)) (node (node (lf 14295408773) (lf 1035944469373550616) (lf 14295408773) (lf 14295408773)) (node (lf 15235375299) (lf 8559964864919107715080) (lf 15235375299) (lf 15235375299)) (lf 12986944728738600517664) (lf 3162443)) (node (node (lf 990878240020267148) (lf 1026906484464451612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 120410416455883) (lf 7010438369321756573716) (lf 120410416455883) (lf 120410416455883)) (lf 1071983720075411622) (lf 3416479))) (node (node (node (lf 10000375941) (lf 112159514787904) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 1116994970223247418) (lf 11745452195) (lf 11745452195)) (node (lf 1728707) (lf 909828291610361904) (lf 1728707) (lf 1728707)) (lf 974951)) (node (node (lf 1695879) (lf 1117018061242564708) (lf 1695879) (lf 1695879)) (node (lf 12752044182) (lf 1117009263874408532) (lf 12752044182) (lf 12752044182)) (lf 999920078253867210) (lf 3440925)) (node (node (lf 48930482233365) (lf 6862963500321660567580) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369609413) (lf 972878683709308936) (lf 15369609413) (lf 15369609413)) (lf 141302345441441) (lf 3178841)) (node (node (lf 14966595743) (lf 1026915279751872556) (lf 14966595743) (lf 14966595743)) (node (lf 44535388872717) (lf 7969714098252183502870) (lf 44535388872717) (lf 44535388872717)) (lf 136355080093924) (lf 94560952975371))) (node (node (node (lf 9739988966106397196292) (lf 136348502523968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15906250925) (lf 1035947767908483136) (lf 15906250925) (lf 15906250925)) (node (lf 990910679573217428) (lf 8781623053369664536624) (lf 990910679573217428) (lf 990910679573217428)) (lf 761917)) (node (node (lf 9731940489) (lf 837764092583575576) (lf 9731940489) (lf 9731940489)) (node (lf 4094124077) (lf 1035953266137808996) (lf 4094124077) (lf 4094124077)) (lf 14832853205) (lf 3457321)) (node (node (lf 102815008776339) (lf 8486340029205837201436) (lf 102815008776339) (lf 102815008776339)) (node (lf 1695943) (lf 7674539165976971395084) (lf 1695943) (lf 1695943)) (lf 1892579) (lf 3490145)) (node (node (lf 87046200935750735069642768) (lf 9150539918246993887276) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854109071898132676) (lf 7010528444612839030810) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7584194637) (lf 7516389383)))) (node (node (node (node (lf 286739) (lf 918828887084204039) (lf 286739) (lf 286739)) (node (lf 15369347235) (lf 1026922976333267002) (lf 15369347235) (lf 15369347235)) (node (lf 16040730831) (lf 6494001599448057430048) (lf 16040730831) (lf 16040730831)) (lf 16040911023)) (node (node (lf 112711552868493) (lf 116557293158484) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 8412697194487219961932) (lf 12819226791) (lf 12819226791)) (lf 53332287332377) (lf 3178761)) (node (node (lf 945840594210685075) (lf 123151745286168) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4765294659) (lf 5903624711100845686792) (lf 4765294659) (lf 4765294659)) (lf 15101321375) (lf 3506497)) (node (node (lf 85837127663781805736230924) (lf 8486457122796149047324) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14564335753) (lf 909828289194442764) (lf 14564335753) (lf 14564335753)) (lf 57731273252903) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 102258876825611) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 8265123232001670463546) (lf 7046832137) (lf 7046832137)) (node (lf 15101206733) (lf 891813892429758502) (lf 15101206733) (lf 15101206733)) (lf 974899)) (node (node (lf 647199) (lf 1035951066443415563) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 8486484175180238897236) (lf 97318457409680) (lf 97318457409680)) (lf 52232909905947) (lf 3195157)) (node (node (lf 10256524826167014998022) (lf 119854284357656) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55531042021443) (lf 828750301493461000) (lf 55531042021443) (lf 55531042021443)) (lf 123710025212113) (lf 3391821)) (node (node (lf 2214846487) (lf 837764092986343468) (lf 2214846487) (lf 2214846487)) (node (lf 14698520779) (lf 7969714097152671875092) (lf 14698520779) (lf 14698520779)) (lf 7047274597) (lf 3539325))) (node (node (node (lf 13221666949) (lf 119852807749643) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1026932871938015296) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 7231979457584931782704) (lf 1744981) (lf 1744981)) (lf 1693419988264583256)) (node (node (lf 7600842271574581133446) (lf 1117019159478976523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638710399003) (lf 9150593986731289870426) (lf 34638710399003) (lf 34638710399003)) (lf 1810525) (lf 3178785)) (node (node (lf 1269787) (lf 8043555121041219354652) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 8560145008904202862600) (lf 15369543813) (lf 15369543813)) (lf 9445746397716005191840) (lf 3359067)) (node (node (lf 12819095703) (lf 7822338316140471222316) (lf 12819095703) (lf 12819095703)) (node (lf 100344827939109294114947140) (lf 7305703369191469744150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906463915) (lf 112155286503435))) (node (node (node (lf 106507) (lf 981896874993221643) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1035951066443415616) (lf 1433647) (lf 1433647)) (node (lf 14967054547) (lf 1071964475802632260) (lf 14967054547) (lf 14967054547)) (lf 1941725)) (node (node (lf 10805715081) (lf 1008900880973791256) (lf 10805715081) (lf 10805715081)) (node (lf 4094009373) (lf 792710508083281932) (lf 4094009373) (lf 4094009373)) (lf 15101305037) (lf 3391789)) (node (node (lf 8043492070650799079562) (lf 981870486714056732) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14564253893) (lf 8781343810401557757964) (lf 14564253893) (lf 14564253893)) (lf 1859747) (lf 3424613)) (node (node (lf 123705863938193) (lf 981879284283686956) (lf 123705863938193) (lf 123705863938193)) (node (lf 8707854107422429315212) (lf 8191120065332397817882) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7315497005) (lf 136348770959384)))) (node (node (node (node (lf 1138821) (lf 981879286095626284) (lf 1138821) (lf 1138821)) (node (lf 15369347205) (lf 7822338323837052616762) (lf 15369347205) (lf 15369347205)) (node (lf 14966972615) (lf 7231916398394055458848) (lf 14966972615) (lf 14966972615)) (lf 62129856716849)) (node (node (lf 112711552966797) (lf 1008926172627337306) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719405) (lf 8412724216084984234060) (lf 3288719405) (lf 3288719405)) (lf 1549304248956297240) (lf 3326217)) (node (node (lf 46730922074117) (lf 136347495432216) (lf 46730922074117) (lf 46730922074117)) (node (lf 13356277955) (lf 7969660047360073564168) (lf 13356277955) (lf 13356277955)) (lf 1843297) (lf 3195205)) (node (node (lf 121506572230797) (lf 8412697168098940895260) (lf 121506572230797) (lf 121506572230797)) (node (lf 972891882010476680) (lf 7453376395475658784780) (lf 972891882010476680) (lf 972891882010476680)) (lf 131407277777123) (lf 3449251))) (node (node (node (lf 4630585349) (lf 981886979388424203) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 8412724206189379584058) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 999900283486847014) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 13651122103079349665842)) (node (node (lf 1302673) (lf 1117015860944044043) (lf 1302673) (lf 1302673)) (node (lf 3959840787) (lf 8486511196778003169364) (lf 3959840787) (lf 3959840787)) (lf 12765570287955624935450) (lf 3326231)) (node (node (lf 1302679) (lf 123152819290136) (lf 1302679) (lf 1302679)) (node (lf 11953940561512599404548) (lf 828753600028393480) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 141302345490641) (lf 3178833)) (node (node (lf 4228112411) (lf 8412553061706957799468) (lf 4228112411) (lf 4228112411)) (node (lf 8043708269824413548682) (lf 7969741118750436147220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 66528037642341) (lf 3441023))) (node (node (node (lf 188423) (lf 125353386082368) (lf 188423) (lf 188423)) (node (lf 11068532865974057410602) (lf 981901273039798336) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 102762974726248130400632900) (lf 8781532981377116962864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956054201)) (node (node (lf 3288473613) (lf 136348770959472) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455803985946) (lf 1035947768579670106) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6241869853) (lf 3326241)) (node (node (lf 85231410240267290920763402) (lf 774704905331245084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 7453160222693544607756) (lf 1630279) (lf 1630279)) (lf 1859683) (lf 3490139)) (node (node (lf 35736342749213) (lf 8486421102795223040044) (lf 35736342749213) (lf 35736342749213)) (node (lf 114912724082829) (lf 972878684648833046) (lf 114912724082829) (lf 114912724082829)) (lf 15235375275) (lf 119856096296984))) (node (node (node (lf 1155211) (lf 1026932871938015243) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 125351842578496) (lf 4228243499) (lf 4228243499)) (node (lf 14564253847) (lf 1071984267011932264) (lf 14564253847) (lf 14564253847)) (lf 210014640652350)) (node (node (lf 14027071633) (lf 1116987273641295896) (lf 14027071633) (lf 14027071633)) (node (lf 4362592287) (lf 936833392740794394) (lf 4362592287) (lf 4362592287)) (lf 14832738461) (lf 3522861)) (node (node (lf 1286173) (lf 85769423683612) (lf 1286173) (lf 1286173)) (node (lf 15638077639) (lf 7453232280287582666764) (lf 15638077639) (lf 15638077639)) (lf 13134604255219359170628) (lf 3359079)) (node (node (lf 1008894837821505680) (lf 1008900882047959084) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436465223) (lf 7674638252865355120666) (lf 5436465223) (lf 5436465223)) (lf 15906676941) (lf 918820090991050763)))) (node (node (node (node (lf 1335431) (lf 1026915282369413164) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 8486421110491804434490) (lf 6912598055) (lf 6912598055)) (node (lf 62128917192781) (lf 972878685319921696) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510795824)) (node (node (lf 7527046286980775231620) (lf 119854284357643) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362477613) (lf 8486529206778466173004) (lf 4362477613) (lf 4362477613)) (lf 1843417) (lf 3260685)) (node (node (lf 14295408787) (lf 112157702848536) (lf 14295408787) (lf 14295408787)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (lf 53332689952801) (lf 3211591)) (node (node (lf 121506572181645) (lf 8486511165991677591580) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044953874766004360) (lf 7969930265536739541004) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 9463472261) (lf 102262098051083) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431523) (lf 8486529196882861523002) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 7969876238833885413418) (lf 14698586323) (lf 14698586323)) (lf 958565)) (node (node (lf 1433739) (lf 125351842578443) (lf 1433739) (lf 1433739)) (node (lf 12819308695) (lf 1026937270790029396) (lf 12819308695) (lf 12819308695)) (lf 122610245066955) (lf 3277083)) (node (node (lf 18143619768329) (lf 1117018059967332376) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747289283) (lf 7969786148149640167432) (lf 117111747289283) (lf 117111747289283)) (lf 123709890961569) (lf 3342673)) (node (node (lf 6375858207) (lf 918828887084367916) (lf 6375858207) (lf 6375858207)) (node (lf 44535388921869) (lf 7969849205141493235732) (lf 44535388921869) (lf 44535388921869)) (lf 136904835916005) (lf 123154362793995))) (node (node (node (lf 1237127) (lf 126450682822667) (lf 1237127) (lf 1237127)) (node (lf 11068532865974057410572) (lf 116555749425216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 117112149942421) (lf 8781541988576371720240) (lf 117112149942421) (lf 117112149942421)) (lf 140754200232120)) (node (node (lf 5435957257) (lf 1008892084880637976) (lf 5435957257) (lf 5435957257)) (node (lf 12752216218) (lf 1026943867859796064) (lf 12752216218) (lf 12752216218)) (lf 6241820749) (lf 3260711)) (node (node (lf 120407194837147) (lf 7822257242551085383708) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027736546106338197510) (lf 828747003226963980) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15504023779) (lf 3277151)) (node (node (lf 35736342732817) (lf 8265096202707324796972) (lf 35736342732817) (lf 35736342732817)) (node (lf 130305886871693) (lf 828753601236353050) (lf 130305886871693) (lf 130305886871693)) (lf 129757540335786) (lf 125353386082328))) (node (node (node (lf 1155085) (lf 112157702848523) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 136347495825472) (lf 7449600047) (lf 7449600047)) (lf 14966907031) (lf 17249009888)) (node (node (lf 1543675923) (lf 981886979388424216) (lf 1543675923) (lf 1543675923)) (node (lf 35738356260897) (lf 6124949611188743929864) (lf 35738356260897) (lf 35738356260897)) (lf 6510338127) (lf 3473723)) (node (node (lf 18143888187405) (lf 8265060165114212745244) (lf 18143888187405) (lf 18143888187405)) (node (lf 15637995657) (lf 7010528436916257636364) (lf 15637995657) (lf 15637995657)) (lf 15906676963) (lf 3285391)) (node (node (lf 3422904355) (lf 9150611975841031946284) (lf 3422904355) (lf 3422904355)) (node (lf 6375989323) (lf 936849887898239002) (lf 6375989323) (lf 6375989323)) (lf 7584211047) (lf 1026906486276390940))))))
set_option maxRecDepth 524288 in
private def p29254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c39746ef8f4e1bba362c7a70d891d263c787488ed31e7c3c647278f3e1df2389c79f0e4d1c4638987108e071c4c38146f78e261bda374c7130dd11b3638986cc8ecf1da43b347578ed21d5a3a2c7690e891cd63b487348d971da436547778f121dea399c7890e651dc63c487708e9b1ecc3bb47058e0a1d3239fc7050e7d1c6e382871a8ebf1dfc3af474b8efe1d2a36ac77f0da91c5e3d087168cd31ebc33447ad8f5a19a23d2c7a50cd11e8e3d186688f571eac33447a98f5219a2096c10300ae04b26d7c1ad1b5d33f627a8cfc99d701ec67543b780fa0eda04fc077013d027603b809c844f0184113424d80f60932651c07b1945026e03b809a813301dc04c4c8780f2321a0b7c07902dd05b603c816c82e701e40b94d578526355a6d8c14b03cd36be038810102f2055a6d6c56d005d36ae33f86708de71e243794da981d207c26d3c4a30cb536962fd83e69b4714fc2a386709b43071c29a81f29b3f14546cec4450999366e2fa826c8d771e7c35d4d9980560d526cbc1c3019d3656100821a8d570dac24240b18d5602c2035c03f00ba01aa660c0431981337e0218cde9b2703e420680ce9a97352c0434d91850e0ac26a1c6170845323638e868e8d0b015403a86851a851a9e05886a90d4d1ca631e8c8c8e431c7c354c7a10e511a9605886a50d521e7c3c7868f0e42019c00383589b1f35540f54d8d8f6a19d26c5c0bb0561362601980869a870fd402a8d4286b701541ad4d878e6e108a356c6ad016136161dc8420825f015409f812e9b0702dc6c0c0c9055d32e628f8cb89aff1a4c39d478d8d4a02c2370c12508d518de3d3878d0c6d1a8635086e09afb015401b80669a6b147c21246bd816e032415846818d661af2009c013016234d434047198f1e1c62392c7050e49352e6a580b0997302c42128cb90d4935ee6b3830a9af30154069808300ce35de349869c9aeb072c6b9c28505f935c66af82310dce1e626afc63d1abd35be175829f061535b617282f306051bee3d386fa9ad71acc3694d2180ba010469047618e7e1c1435146a18ec21a826b4c0eb04ca0aaa6a6c07701d609946a64d678f2a1c2a6b2c64d1ac719a43c987a70f491b9e3c486e69a5302c469480668c9f18f421d849109a6193a6b0cce30a4d357e321864c8ea31e9c3a84d09854e0c0a64acd0919291e563cb87948e831e9c3a04d5d8932119a6adc5ad194134ee0748d3a9ab300a400c821a8d5f1abc3d086909aaf103c0674d2788361452375c0b7017a349a11cc239016234d437546dd8f1e1b726aac6d30d271e3c3494d5380ae04ba035c0e700d51a0e02b86828df31ecc37c4d5181ee15140fc469b8f421a6a3d8c7b10cf1329631e8d0f0f6319a465287b09a9f32243b54d4d809202626a5c6a50f3e1a626a4c03f0082069a342c72501621a143564d478d5202c26a2c78f0e41350e18a835e9a8301040354d3f80fa34f620480ce8d671e3c359468381621aa434186b3026534ee03b81991a4d1ac63cf86b09a63015c6984d299a521a3a35fc77f0d7d34e638e86ce825b06d40964d37851e0b1236cc79f0db11c763cf871c9a6b1e843534d338d9e079a0b8c07902e134c608186df81621aa434186b3025d1ad635a877f0dbd34be358879f0d1d34b636887a10d5d34ae07582ae82eb01e408581749a531e7c3524d27808e0262692c061051e080411347878f721874344c6890f0d348e32186771916192a690c0ef00d5347e1a584649a3b01e40ba4c8d8c86323268dc3451a3313cc2324d17893a197a104c2090c751a2e2e1865a8c9f11643a2864f0d161e6a68ac4dd03ba149a689c08d07e134460aa81888d1b1e4434687b11a1f190c33c46878f2a1a1c38583029a1b0a541814d0b8592197a684c62d0cf1341e38783049a0b078c4784d03999600ba680c2a713f933fe1018049043533f621e849d19f704942334cf98a4a33de3a087a70ec533d631e864e8e9f13a433847438f2e1d0a35cc74f0f661b0a0a6c14d0d161ae2679c04d043533c63ab87690e0133be3d9874e99db13dc04681ef034933ae145824c99d317cc27483af07cd339e33a861b0f621ecc3c04ce58a4a338e3ca87970ec9338610182e299bf0174078806a99bb13bc0fa4cb5863e32d266dc0b70176145266cc0bb019607ca000c007000a00041fb8359025e335e3918cd58efe1ad2669c0c1018e00ba668c5e5199f18fc2bd8ccd8cd21dbc3cb87a89997081431d4cc9838607c2663c41b019d331627783ec998718e4241452989fa14a2660c0ef197f0174035475b8f3e1d6a65ec105025107ee27783f083eb07ec05b81f4997703d41584cb98f3e1cda65bc2870c2132d603e8411076d14de2a485410ce114be29b852f0ce132ce03e831907aa10241db4cb1888e11246564caf8cd20c0c3d287a70e1132b610c8211005d32ae27b8670995312cc653c6690e9e32963d987a29947081c1264ca18c7a19342ba8c9f8f261db63d3876c993b13542f78c9b84ae326633486f30f121eaa64bc5fb09de19c264ac4d10969324e084810d034532462168435019d323e31e86430b4a169c2d485fd191b193433b8c8b8f2232263d987b0990f04340b74c8585da0bbc4e54c8392ee0bac4ab4c818882110c0174c7f8bd20a8c31142d385ca0b4a1e7c5e709b60f3a63ec2a30bd2095a325c63d0c95) (q (ReplayFast.packedGroup 6 0x61c4578e2d0d8e1e543218d1f1195329672a8ca51cc72004176885e9cc312443f24e5588c22274088863d00e201d403787a30f5a33bc3658e11031a3932728c801194b118444e8111024a22343f284911ca911862228461030e22bc27281110c863294730883d10be0bb44008165024a132444687e509f612447284e6185ca217a72fc24305c5329631e87ad0d96139431e807100de1e8c0c686f9100230fc41e8e1502ca329427d84c89c9b20043b2c125111911862228187115e13940888461098e232c2f38e4c88c3190c27d84610f6a19e472f87651079397e27d864308c21ed433c82f10cea17f416f84c305ba397c12188229cbf178c2f688b91caf15842ec4e4d875e21e270ac2f10a1b059416f44618a16143433284e500e201bc36286fb031a200461f883d02ca118261fc07100e60b5c3b2c2f310bd11863e0806d05be0b8c14580cf1c6a33b40d28879011617bc411418788c2223424681110eca04440c38461111a12346018e55113a01d4037852509f630fc3c986c50df61cbc3a084590c6a385433283d110f2391e27483af098d3856038806f00e6063416c8801107a31e627584b6987f1184726888c982b1b2c3d64c039caa111444e4b958ec61492230c461024a2004375c1dd0fc912de0b284c888c3061c32187e5092614ac6718cf4830f061c24987e4830f391c446864308c2192c3c9879b0ece061c72b84b6830f391c44686c5022201c4037851f030e12de092880088c3391c44687c100da01bc0398e61096e22745ca84fb0a3e1184273843f0992131c02784630632041c01786eb1706082e105863a8dd7041c027819507b6026c05b80e902da092c60a44618f8201b4038807500de01cc230849b0dd52e563218e5f19e912de321807100ea13f470a84b68dd730fc63c8b95180611940238107032a13146408c8702e608fc375446180e201bc23084e709e613d45ca8c03008e026c08380b702dd39862d48e47111a107403a806f065639841cf8395008210f42328d1b09ce13d465a8b9901ce026a730ce470936223272fc791191219d430988ca9cbb227472dc4fd096d39660388075087210fc25c889c9c8f04442468e551c8e227272bcd150fc9395603880751c2210ec3a98e538e861162723c111091a190c723841d0e8211741958e5319d221e2728ce5119e9394e20f88ca9ca3190c3c88c890cf2393e17882de9c9b1234725c64319e9392614582fc9c8f1e4c67a47658ec61d943a0879508b218b467a4e4583c614aa721c41f0bce0f42720c561012e19ac12185df16b60eb410b820f02c200ba71fc32b0ae515962b28563005d385e26e8e169c7b10742924e3b891a116422b8111065638e60d483f103aa10742954e1189a6384271bcd67060938d60f781ed019d38ce2458cf49a3f347c3264e318546096a717c4d51a9621e268fc5b71172129468f4e2d80e201d426784e509da2274708888c9c570bc41824e298486176a713c3af113938962748e2390f2388670c88ca9c3f1d5c25c4e1d84860b7270cc07500de386270dc5f310f1386620f83d09c2f01c403782ed03c2062a70ac7531c271e5467a4e11887612e2707c07701d2033a706c4e90999382e025809a9c131a6c38f4e0782fe020a702c5670bb1380e27881a886bf00dc1af8e01991a019a5cbcb9d0b222e5a288c511088a131a6ffc1c9021605b26fec5fb07dd37ee2608c868aa702ec2b38db88a9b154c336854c8da3020c36881e69bf311142728509098d37de06c803b078e021a6e1c5f11b8537d60b68171021a131a6f9c1c303f137c607c82ae9b5b15bc6d64ded80ee069a191c4f50ce10c8619183210c7509a669d819904d237b26f7c2651a7537b629b81f49bd703e41584de987f21da26f3c033078e37960338de39aee02126f0c5f30bbd377e2b085869bbb13443d44ddb850e0aba6cbc05f1b2d376606481f09baf0a1465d4dd589e619c26e9c2e305f9364e14281d31b25331e0e98cc69ba318446e7c5670bbd373624d843d1a35372e29184209b930c3c1ac4d57839e017c6ab46d18d361b426e3c4df0cd1371620d8db8998f0a4c6634dc38ac2177a6e0c3c7010936fe29181e69b7b02e405b82fc87c709ac338419f81da067c1f1809a9b77332c10d4d6b8a3a079c6b58d529a671da46994d878ed2361a6dcc2930c2136de6a9868102b1321606e8c849b6b010c65f4db38e2219a26d4c5e50ef5362614982fc9af31cdc2104d4b8be619c26a0c0ed07c2027269ac6690e220c1218ec31d063618ea1f2c04904d60f9404e4cdd83721da2642c61707f6108a641c44b099931f60208cbe8f671eb43b385248f5f040c09947a7833236a23d2c06f1a951a161fe86848f43037c210479f87f234d23cbc06f1af11e3e27b8cdc825f06bc097435b87ee0d6a3c6c06f1b11019e02a80668aef18fc2bb45798c7e15e20abc07102ad021e037808682b301c40ac408380de020a1d2c07507490d6602d835886bf016c1af435d80b60d72110c059044104ce02b81328263015c09843a380ea0e8a042c06f01090f3e20f83ce88bb190422e445b8c82116a22cc64108b1193631e864c8ca318f432844578c82115a3c4cc8519051dfe1758c7c8af718fc2bd45738c7e15ca2bac63f0ae91df602f8d408ef31e5c3bc46e58f2e1b923b7c7970edd1dee3d387a48e5f) (ReplayFast.packedGroup 6 0x13c4730483d868a22bc0c088cf079f19f42e28da6868b0c1c44e8181119e01c403a84d11cb61d5439987e5068a22e42e288cb0ac2161c1958347079e21e23f2c5e30be6388a1a2c6fd068a2234320807500e20c1c44e84d11cb61d543998cef0cae01bc03987a310be232c17282eb1c3220f441188790486025c3f2848f17050d1603a8071060e22742688e5b0eaa1ccc32b84f5024a0d1257ac181119e17c41a585c50ecb119431c85868dfb1794465434580ea01bc2368e5106560d1445c88790bd60f4a32bc1810946233a183c181119e128c46583071172179431f8181119e13ac3b2867110be19f4457807100e6320c32b883d05ca0bcc334870305ad195e0b28af4860f060446784eb0eca19c442f867d115e232c183806f00e6395432b88230bd20a8c12d86f10dea1d0c39a85610dfa320c2e28e190b0e0d1c43c46fd8302233c33e88af0222122c32985870656118c71d888c8caf39540c088cf09d61d94338867d115e0c1c08886570dfa20f457b84d9190612a444646fd8302233c42f867d115e01c403982f305ae1bf43a185611c36122c329849d0b0e22341958e3b89b2117270dc181119e171433046578302233c27587650ce2217c33e88af00e201cc32b8c8315ee20f417982d70df61c2418281e30fc9320e26d84d910f222345b4c43f1a352bde0b28181119e13ac3b286710cfa22bc183807100de01cc57b824316b52bd60c088cf09d61d94338867d115e0c1c038806f024a22343f284d9091e2bdc5b447659cde17d43b247c1887e11923b2c30709d61f0403688230eca0b9c41e811b0242059417182030b9e320c01747658c7e178c18385f310f22bd437b87650cd12bd641185e300de01cc12e476589be1d92183c181119e0c1c57a88af09b222345f4c49d0d8d2bd618384eb0302233c33e8e3b0ce2223426f8e1a860f232c275807100e62fa43388af510be069c0d4816503aa20f417282f305ae1bec38482a7060d2fa62f18be91c8222bc70c8e1a9c832fa42f18181119e01d403785f10be622e443c83d30662223471dc4ab0d8d2fa62f187330be222e42fa863f1cca208a57ac4eb0302233c03880730cfa22bc42f8be91046025c43c85e71c321cb437c8af502ca20f4719c2e51c812fa60c088cf10be19f4457806f00e617a471d82a304b61bb437b8cef0cd218fc32088b91c9a223257bc4eb032a2bd6038807500e62bd41d785f3099a132c5f486390bb20a3420d861095eb232c28b807100ea01bc43c85e7083e0f4439a8e330f5a2bdc57a84091ce303b421b4e339c66217c1728e5f107939be2f888b89cdb17d43384e6b8f561a243114e6981da0272733c7450f59399671d87aa9cc306044678e5d8cfa19c271cc5f50f5a38ce71d88229c4b04543f24c0389fa134429346c789ce10fc2334635875e37e20c0c1810f26357c31a85bb117106160b282e283031d443978635117201c403a88cb0bca06042678e2d115e389472e418191961cbc0c280750d8e22bc0c0888d087a11ac19583cf068a21e20c0c635117216dc2f287510e5e0614321863d00e201d426c848d1c221dec70c864b113a38ec43c879b075e208c2f987671c420cac6748e39083a2004292852b09f6060460184c69c431d043b685730c62115a363c6351172232c2f2872f030a01d403786c710f230fc4468d5d89be0cc41e946c7830a1b1c4468c3f887a3572363c75100e201d4708889d075e01d43a880711c2237e444e4635830a1b1c3c987910dde1bec3a88c890c6a22bc71685f1187e21e47108e33113a11142304e3380e201d470884b9111a10e47194e218be238b471086709c4f10fc2354e218cce01c4039885f119638844118e27107a390617982d69c4f1f04036807100de01cc72082431002370c26b8e269c43198c333806f00e638c261fc6c70f2617c43a88635115e38b437d81851c42199c26a84e309be2274400888d087e30fc233883d02ca19c42a381a29c431b1c3ca863d1c2a39543d446358d8e1e4c3a8872f030a3934446863510f2385426c8e208c6b18d472ace3b042a208a71cc0971c7138ee175885e8c6b1b1c3c98751030a393444684d90c7a1dec31a88230bd2232a31ac0750d8e1e4c3a88071030a39344468e11113a13a426c85f10f361d9c3a086fb0d8a01cc7308801012e395471d883d0c6a0b62730c4d91cb301c403786eb03153956274809702ca069a230c4e90c8615841d784c708c21762726c07100ea393472c8e5b113a139c1a5846a9c9b133c26884db113a21e421f8e3386a211aa363c6431c661b1c45781850c8633d4246888d194b0d2c234c43d08d11b1e0c28ca51c9a1b1c728c34b08d939363218e329c2b179c4654ca589da1b1e4468e611c9511862fe84fb0ce9061e21e8466830b061c3338461113a061444684e110021b1c652844d089638543c98e4a9c2b1f0403686fb187e20f40b2804d19c200ba68fc42f19d132960c38185111a13844008461113a133c3338ca50f261e4437d8c89187e20f40b28e15099213ec6874ca59c961b1e0c28e6111190616230889d087e061c32181251002138c43c818519ea122c68d418590021e4c0c3866700de044403886c5030a217c0ed87e488c3061c26b84d31c99061e088807100de32943328187031a39420c3c6c300e2118444e807519de12e4708888d0872))) (q (q (ReplayFast.packedGroup 6 0x96a7aec5af0bda1cd2352c6a5000600346414f5b801a0d625e6cbcd0bb53d663118ceb0ca13d5e2fe8f469eab1a3c0334f538836074c28a474d8e9a0b94174896c9ea313b42334f4f8abe16827a6c0f105613d2e23f82c49e932b141988aa69e8f17942bd8f459d4e1872260c10d09813d0e29184248083010465e4f418406086a79fc43f09910c1e0e683069a23135c6884f3d8ad600ba1d1c31107760e8a79dc10d098a34723d3c1c30f4d3bee2098efa9e7317cc2b683ad0bb116562ac8e230bfe165279bc04b01313cd61e3803b01b20fdc1878dc90e3e351438b873b066a123c2104f338bd615ca75bc6450ab23adc3264f318bd63282797c4f703513cb621c84569e57134c21d8456991719d46458cf49e53044461f4f27854e07aa343c6870ca122e645c852a9e4b130c0b74f23861614ac3b3870e9e4306f46a94f1f85460bac1854f1d89d20fb278dc69b01053c5e0bf8f169e33098c04c4f1781aa021278ac3c301093c4e279843d08d5031e06380c50c21150e03180610b4914f62a1853d0ce13c462af85869e1f1a24388861d0cca0c0a786c6a907493c2e2ff85929e13018c02f863909112d563468d5e960f2d541e18b069e0f134c7424f058e46351466a8d470012354a781c63909093c0627981869dff190c33a4efd875e176277dc4c30a293be62fd809707e13bde1798d0e9deb13d43704ef3862a0e8a698c1b51a613bc627386709ddf13642934eed806e019c19b87170d213bae2f6857a9c1338240424ee985923b4a773c2a706150d7e187835e9dcb2c7c09e8b129dc7018c02f843d09093b862518b4795ea2c8606380c300c6017c28a844509091ad65a38141164104ce11086b502653b7e2748d4a9dbb030c05a81f89db70c0c38887bc965b13ac0b281a296572cac1158b2c981f08b41178c0e9db313ac3384ed7977a2c4c1168bb29dab08541574ed380c2017c1624ed18d2a1c8c1ac800700cd307638c872a982730741148c129d9f032c05d81f89d9b0f6c765c319076d3b2613a80d71a8d13062608d1c8f5f06d43d74ec7888e0c9c31d4ec5898632d2761c04f06aa118c1ce4ec1832a0c1a75fc4e9074e144275ec1e31d7738dc3284e03834a380c0838d1c9d73174431d4eb78f261db42b946b98d72062a75ac43d0c75114631884510af13ace1d783ee9d47157c7514eb189a213f42594eaf8bf6025c1364ead867a0d3c0174d9980323662755c5ed05d60a7c12f4dcf80fa01ec6e74ea98bfa18742ba8ea78ede1e12752c55719413a8e2e085869d43128c32f4e9f80fa01e427584ca9d3b22e42934e9b8942197a74cc74508ad3a5e27b83ec8bc318442f04e958bfa19da749c07700f6366a748c4a508c93a3e03b807909ea04940d34c3f89da30fa746c07d00f6370a745c0170435358e31e8d631d1316f43264e878f521e547254e8588761162740c07d00f2139c7404e838046005c0944e81887e133273fc5b90ae9165e2cb863a9cfb1eac3b885729cf709b405f80b3056139e606080bf00fa01ec73bcdd10bb939d63d586890c3d39ce27e84b49cdf01f403c8d9c9aef00cc0338d770f19399e34487aa9ca7394c3d44e659cce115a103c289040e089a731c04b013939863a887630a4d3966100822686370c6c21e85c106a9395627483449c9b08bc61c4e4183960b6c0b64e3b8c8e19da71cc1c5019d38be07a81c7019d38b614082611c4b080c1264e238bca1cd270dc5b70af6327c3264e1586c600ba57ac05f15e912de22284b699f713c424c843d19f5380617582a3195d346e30e8ceb8d121e62641ce0106b12f362f085f3076d2e0e1148bcc95eb018c24348cf80660efc04248cb89620e8a0abc1b50206055a45cc7670f5922be03d828b019d22762f985da8d5f115403386af02311b7e02b86de911b014401748798ad218ea42fc2db19d520f61788823846e0b72159c0eb01390ab615980b90559200627b809703511f962ff85b30c391d364af82ed14111cd62ac85748b2b16543a6876a8dfb1db42ba46eb8a4e1d9c3dd465789da11921e8c6430c9d0d1622284c8860f041c0b641818302233c1a28657060e19f441188ae860f0d1418383d111950c1e41e86cb00de0c1c4008071031607543ab86eb104622bc7168555119610bc2f388788dd720f4365806f060e2004038818b031a1bf437588ae87a30d143ab87350d9620f4183880100e201d4037818b03aa1f9441188af1c5a155420e842f07a221e2411c6cb10bd1f9641e83450d9601bc183880100e2063403a87570e6a1bf445787e51cb6386444e874f10f11bf618388010302233c2538e2511190d1641e8823111a19041a286570f590d161a286fd119617942f388b910f215841a385868dfb060446785c50df9217e41e83071cb22002411c181119e1274411885f09e6385443c485f95ea1bf637e88b8904720f432b87ad0dea208a41ec3071002060446784e109c6137426b888d10f222bc44e84a716d1208e32b806f00e618fc45c821504ba208a32bc3071cc50d1618388010bc617c42f988b910f218fc27187ad0bea0bbc41143078cae217c2f1883d117218fc1a288af09e20604467867d060e22747178e388caf217c2f18345115e13c432b8307113a01c403a806f0e6a1d5c708888d087a346c2328879065613541e94af789e2397242fc345115e) (ReplayFast.packedGroup 6 0x2d345ec42d385e60b4a5a6c13b169942ae06f86a580b61a92854c19d0ce1429e084863aa14b16fc2d2509b838a0bf259dd09b184a08b459d4dfd89ee37f2851c4eb098d2e5627e8b94a1430bcc7bb4e039c6a033c0458e02a13f1134264509d89be32ba84dc22b045e2cda84cc5e71ac53de67bc8efea12f0054010805d00c60d541cb50958e223ee416e50938876134c815509182ca1332847cd21072d423649884d51241422e11b877ea113142425b50878876134c278814f096a384427d83a10a9a064c1f4508589f61532815d02b0f45420e35487388d1719f4255868aa103420426984d51515420655984df152910ae219842b019d41fe27a84669e7b18ec2b4c5691e79168669385a0a0fb0cfc235507b8876343e3c987910ea2322468784b49f07190c7c14c9f993e15d20c3c49b030d41e62dc8adaa0ef01446dd507594d60bac4f8507386d60e52821d043060541c63778708a0df111431d506d888e21e2835c761084141a63898698a0cf02c43af8506a0cb0b242e186609fbb0bac7ee50638ede388a830c14f0345417e24e81869b4f170c6d346eb8dd619e282ec1250575416e67b8f2aa0ab0a9c82a50598946198282bc2a120ab16e430e505382762f42828c4d91fb1413e37b8774a09b0a8c7b2504b89b21344558504989b213445565047a0760c0a822cea70c45410e38490418dde095a81fc2eb195d3e9e2148fa69f3f3e7c2bd503d8906121420b8514a0771a243865039853e19a465786f710470bc44118256a06f111c65648b98c82123c45c501b8bd216c42ff901a8653111c1b183289ceb0a8c1758e74972b13445ca503585921982819c2a10c3940c6223863a9eb3107c709c5bd05423d623dbc4fd09b2190c2468e130ea61edc6878e72a05f1e547ef502d85920aea815ccef096933e667c8f2aa0531d4c3a18f2aa04f2aac812c04b034d408e26f8a9aa0430a7c30e501f8f0617fc30e4d8d8ef6363280ec36b07393f3e0f1830a95033f3c5404b95972a3ac2672cce519e92aae0d181a701d20272540caab09b613445404aab950613545554e73887639ca80dc2a1201540661508256a02f0a7c181501589b2134c531501381ee344a370c4f5087a1b82696cd2d05be07140d142e180f201ec1704ded80f237b2808c1f9034934b60d181a701d207e208cc1191a5a079a807ccd3017a1452806c5bf0cc13b6e76d8676a017346c6af5009887a127423250078bfe16c430d4f9b8bee3e6a802c14f0971400e339861ea0031dec384830a9d3b077474e4ff9887a3fe27ffc04701313ff60ee81889e1713747854ffb89b613445474ff9893a12027fbcff709aa134454e4ff7959e136c54a4ff58ad618ea7f9cad509a22b827f8cff1159e135c4d14ff189a213744cd4fef89e63fba45cc2eb11713fbe049835307e13fb654b84d515913fae4b784d112e135866b08cf49d0f18f47434d078d96341a7f4c2f905b93f9e7f3898709b6268a7f3c4e309ba2a727f2cfe509b613744c04fe5952e138c4ce4fe389ce10fc7f0c051009a11aa7efc4fd0ea61edc72d8d0f9a1e053c7274fdd853e32ba7edcaaf09aa2a1a7ecc9dd09a2277a4c4c98909a2135c4c54989955613744c44e998bda1dea3b9ce990ee53f562708fd49a2713dc6894fd789a6137c5474fd589a613644ca470b8ede1c2a7e9c1d50a99399621d8e649fa30cc47104fcf89a6137c26c8a8c831f02040c74fcd89be1eaa715c1d51c55356e2ac86451ab5164e2fe83570b2522e60f188b89e5b0cac7964fcb888a12027e4c4c50c7539963208e649f8f053c0c44fc586d612027e1c1db1add027e024809e92f73f0c7e2897b09b6262a7e2c4dd09c62a0a7e1c4df09b213844bf4fc18092026a7dfc99309c62a2a7deca4909c625b27ddc1e11a69327e64f86509f730bc41814fb785f60b727dac6430c8e2ba27d9c2dd039605ba7d8cccd0ae93ebe0f081db12653dbe7b789729f5b0a2c7d5c1cb05f92e563a88b949f53053c0d24fa78862033a7d2c447005d35ee6bd8cf49f4707544004fa182ba06927cfc7450ee5329e6538e109f3b16c47ca8f799ef21eda7cdc3471d453e660e4810b02dd3e5e2db861c9e2316fc7884f958c8e17fc33a4f93894612027c8c43b1d613e3e0178f8d889218ea7c5c449026a12227c4c4fd16a93e1e0728d869f0b04543274ce399c619427c1c68d19e93e061798a429eff32247bb4f7d88623dee1a483f09ef31e546af4f778bfe38ea7bac1c1019d3dce3bd87931abd3dc62f286688c971e4c3254f6f83ba2442785c1e1031107de0e081f69c0713c47014ebd89263af2368c0d50da111862f984609ad706cc6b545958b56165275bc5ad1d6d3b463238f0a9827037c7684c0f981e304a764c06f1d9136c606d8db08d0b037c3424d1185d23442759c4e91d65370606c8dc09c0f00e47034e5b89a2396a70cc5e71c31379e06c8de68f3f038c3cf479780661e5a294c4d10a513a462768e909ed313ac7b443a387ea0e8a77dc1cd1df53db60e68f249ed7151c76e4f1780723c5a77cc4f71df1388e2d58e22896f13ac25b478d81a61e3272bc5f11cad13060e684c09d3712747714dfb8cfa3a6a651c1cd1bf5067e023819e85130a246514f6982ca132a7b3c41b051a033a7b2cc9904b5197e253865e9ec7126c2324f61894a10fc32b4f5f8dde)) (q (ReplayFast.packedGroup 6 0x17dc2c3495fa27e258c26c895ea27f13742708a26a27b296426e896c9347264c26c89a2a277137426c898c9fd73fac26b84d312bd3fae4b084e11449298e7f584dd09ae298a89cc02f02d60b7a89bc5610056090c3008dc305c610540b583b6a26b0aec026911aa2670bbc26e877a9f2f17947cb4db9882a36e270dc5e51c3544c638e8746991b3234613512f86ae1202896c71d0e2944861cd839d224244ae1f08e0a9c13036461383bf1c1139f62ac8e7c9afb037c6be51298b6224f2893cab70926249a892c48d092224d2891c48d092224da890c0ed01ce0e7288fc5f5223b159c2ed511b8486092c10d5119820e3db288bc2e5195d44561d08e049c430c1c263464b9c42192a889c23f05c544461758302a21f03bc0f950ef883643ba822d0450af53da61d78f68a19f0734867510d888a42f2598c0dd1661438e15389e4966303840728b309dff015406e82710161046627e8efe81ff03fc0d781189bcb1394278816e983b13d46f2433786220e9460e8336807f00fc871510b809239a2884cc3f09da1264883c04f08c93f267e482e2a20b13d42354f63887a3d8a881c5ab0bfe191c6734bf180e601c45f846ad8362038c35651018a9603dc2a750ff8c8213843bd4bd7a1fa2f5a429c8530c4543f62da85bb0b7a2b9a5ebcbd715d616cc5744bd78b5e16e45764b7b84522dea35ac6b5029604fc5eb42098412089a87dc033010543e630782470bb543de20984c31d9543c60e582db1be9436e2098ecaa15712b40b750a58daa07aa5e1c03300cd2c7e04088f696272f0c58f8b12a13f01cc0388b5a9e7f1c6c3514f0f8bea2bda6dfc0e31b7d1ee62ff8f770b660a9c3dc8f0f0f7932de1438d8b196d2e8e2f88ba29c1b0ebc70644ff8c0613fc33a4ee986d6169a771c67d21e13b7620983b69c53049436348ed9c5223bc24688ec9ce3279c4fc848f11ed38a6249849113bd379664084649ac30bc410e82c09a870ed42634d3d88921212694c7bf1eed33ae174877a999b01445d44c8b87ae39c2633c05f05be042c0174c5f8be632aa62ec1c100f203dc69e4c5b838205b262cc0e51a85315e0ca816e98a7100c6e44c2987ee3722613c3fd062a0d6260cc3c31bc92f5628e81b31b612f3e0858f6c8d5f00d43574bc3828a04fc5d24ba38ac2176a5a2c4e71e7d2d0e2b38600967b1bec3848d2c963b136c3bd48b587421762458c5fd191522a66668f32910b13642468d6090a733ac3264819827604e459a47d9966e16445a2421f89462bd2063c06100be017458e8bc3028a0ae45d140538fb222c440c88a9018e014c2fe806300c23ba42d288b510a6087c84f47d9903222a406380530bfa22c42e188b50fb2214c84f848b09223b8c44248ad85e2387240cc0c7115a22d402985fd1162188410a8818915b157c03180612149031e06380528f7f1ed43b68e228c4316f415085e9201518062fa8e2880a7436c029421f80c6017c2458f0280a722c442982a7016a031415887bf115a16cc6138601043e3b8445a85c70c8a15c474487990f221e743448c890e22014c031805f00ba3e542ff8f7718be2f545a186210376100c0a190aa8c0322b44588853054e02d406282b100c217fc6144053854e16cc613806300be0174029821f18ae316c59e8bcf18be0e3476e83870c02316460c8c5301be06bc09f80371a51315e613805f00ba164430e8c670c422f545a186650bce0e1c06f830b18ae04fc1878eec984f018c0308c6918ba164461350db80c60184861c5670b4d427e2f285bd21ee0a9c68d4f0b85da3c2a2cac6470b29304e1fb8c12a12313ac8614dfd812e37f27eac4eb212126267ea89889d6717cc7594e0781aa381a70cc4db1c313c1627290da990713ac84f47c189ce1f021f5c0571e090fa61f5866f07d104be09f8c1319aa04bc0088005190534c60388d309d3318fc74c50f78b76194287ac63f0ef543ce26a87a8a1e3128432d4e379c6e1932877c2871c5d149e0f084dd0a4d1a363468650a02301e403b9010a1db0bcc76d50eb80ee01f41f750e980f201f426650e7826a0b12872c08d07d9438e073809c8a2313ac2884e6589a6399258fc14502722c7a870c43b08b5428e0e982fc8a23428c2668511039a033a5dfc4f5177e00ba86fc1c11a394376017816105bd40a627e8d0e9f2340a47c850d58352069408d90d4a1b714241a243438686110423550d99912189433c50d78c5e19e286ac079005d434e03c807b05c543468688abb09b62a2a868c4d909be2a72808c0b3017a40425d4c07d1751433e0e982dea19b058408d81a685ab0bcc16a50cb938213644e2452b89b214aa864c4fb0689431e26c84db1491431607a81f8a187046c0b181a6a13f058c84f50c185020a1c2ed50bf85e21ca26e0c29f04692ebe01d8dc097530c640174b25964a2ebc58b813f17512f1e24688fc964b2ccc5928145178d2cce09c813b166542f619283b6a02f405c31d503785d642d280bcf8d206d18de1759016895f1bec31b84af05a942ee14782269a5b0b9417983048993057c2644bbf823a05846964b4d969a2efa85cccad02360aea85bc5ef04bd42d614f8254a16729841798a2ca163046c0174d4180963502857c4710c750a4614882269917190c6454b499692312c1148c38a15b13d4640802f023a119a74bc4fb1ef12f6604b8e96969b) (ReplayFast.packedGroup 6 0x3bfa62cc3fb18b139361148e4c9de70ff477951db87761a0a3a7c5fb0e9d33fe1318cfe9f0301f47c051d981f2376a8d5c1c31aa141f6279907ca1f315ac87c4bc381a62f0a645c4091915329624d8ca4a35306648d4512b832246aa6efc5f11bbd427e037909ea21310f48844175839205d2828c0ed225539d62f48e749eb317bc7ac4e138bd2384a599c13d16650b5617282d49c87136c7214f7d8a2e4142739c4d31ce502260448f7c9a070134681514181aa450287dc25121f5475e02f8079039232428eac1cb115d35ae0a08d6aa3a7048c08e85689ccb13bc2fb842f068e0f9a325c4db066212343254ce38926338c68a43c18f5a39943ab83c1096547466968d672371473e1d08bb29603078458051cd86d60e5a8e5c5fd1ef1472610382dca33b179c8ce4eef83c6123c77750618f7e3e52729c6411ca5346e68d864c9d0b10ec74284b5022241828e3c5ff0e5147160ed8d2c9fa3137c7e84f738c7a3dca8e0c5e90f5146fe17687a8a033359c6964513887e3f8c6dd45118bd24062264c5110766033c28984c899330bbc04084e31932097a7a2c2a11e89466e886863aa25f177c2ec901f851a1842597c5ff165d08e603982389eff157c31d428f85860b1414782089da330445e5813f166d1dae7bf876a8f0b15648cd4779a38246fc3bc848f0f0a171447847858b52170c24788f30bca388c3b6901e8ef346fc8e0848b0b5217142e189e113c615642f285ff0f7e18747ca878509f613f43bc89dd1da2111489751c389ba25328e0d1c1091e0a9c47451c1a1c627028dfc51711d946f61fb84229e7f00ec19a8f3f010945462ab862b1d2a176a28cc2f31d0e392c7c1879d0a3245428dcc4931c953d4e3c3867a8aa7007c00a821a83a73d4c0d481d300be01848de41d39b8a46e42a9863b1ea60a4c0e981a500f20bf40b081a920da11ec8df8121005d46fe11191bd85720b12097c3f7025d46ee0d781e69ea713ac2788f52a373074c149841b198e22bc03c8dd2a36f03d40f84e158906120409a8e1492b7256c4a482e5128d256e17582e712b546d617782ed13892d4e0b68173039a131a5a8cb53077e2d428d9c01b005204a26ecc0b91bb146c6090811b0ad144c6201851d06b244c424a5165996a0e5c3d9c409076d0f061dd83c10f651abe8b28bd48203040435748cb87fe232a8d7c1a5008e068a7d2c04d0092069a710c1091f4936767108d9ca35b041c0b751ab820e07040b751a981d2469e023809aa34b11342258caca3472a542f789f09cc3134427e8e6109693bf62f98efca34300b4126828d1e71467e2db87289e8b16e42f485ff1e8a3d728cec41f0c35466e1988f3287e319b41f851998586084c09a802ea32f076c75d5195885e3be2374c5bb0bda0a7c2ba8c9f0eea1c443748d6f2327052c11a5047a08e18728c8c2ed05ca25828c7c2a32221463650289f9083e276a893d125224d462e21781faa3132a4c2f58ad2a30f073468e4ea78522176a597c5e50b56156430d8ea70ae51ad635a8b2ea30b05848bd51838bfa2e8a8c0c5f104963ab46ef4db7820636da8bfc32b0af545f61758e98a2f7006408d8aaaa2f317d412185dea2ef0ebc6f049a39346138426e8abaa2eb45d4017516d812645b48bacc81067e4412809c0b5202603dc66683eca2e703b404c50938c82424a5ecc5fb17b145c61fc81bf0ed138e61498e3898af041c62b4de981c637a28b7c611082a177a8b6c077012643728b5c3a91cc717cc70246df87b6398a13dc045197d00361fb81af028209ec00686de84f7050413d51698986459e76383b69f0310541438f8084f706bc13d51658da61a4c8ac51638bae18ea8b0c639021d457e2b3863a8b3b167431d4cb9836632e28aec421077232d48adc4ad0a0d456606d814b00cd0fae2c4835c84f70fac1ac400984f600225a4cb490841455e07a8d968d070fd4099c3110749003e1fb873b001735146e440098376015c0048d470d061b7400782208013002400581329f0f185c7c34cb987f232e27c0c05d01e2033a7a1c1b104e61da2446c31d11193c8e05c80bb0c213c36072861908491ebe202835c8d0309946a041578f5e1a040ab4ed7857639c602681289aef23c460fc5ef123523ae2f588ea981f12442498ab4978b3e0453c4bb994b60bcc5144b2f983e2cbc0a18bc49743050c0a4814b174123b64768e70899313ac2644bb389ee0f9a5c5c3f71e852dee028835496e7034c6bb4b499e1a1ce2585c0df084a35fc0334b0185da137479146df8dbe0fac57fc01106b108b6585822d160208ac57f422d845a08bc5b94b0b97162dec5854b3596762d2225dc1cd097605c2595cc0f16562cd2588ced716222c641148bb896232ecc1158b1084bb17bc12e515583063aaa8a7c2f3222d23061b68586804b3a348a788c10049394621d811508b1225e27684a51ca121d644b887509a221c244bc4d509b6225a7a8c4a51ea1454e33491518e2234b2460c5bd1181453e2dd8024a29b19b48084bb3845a08bc5d9514b89ca19c28a4c5f51b9d451e2fd8caa9c0317a4700500189ba0ba40f09000a28b1a740a9cd45184d05460a881530025009674680248bc3030405f807d00f617828a1c43d093212128a0c17b03cd00968a080bf016601dc00b807b004a16a4164865d0cd60ac4136821aa283231c2dc88d6a27f)))) (q (q (q (ReplayFast.packedGroup 6 0xbc424585a900c601841c683870b8222f46d38ef910fa3f44647888f0c723bd202fc0150a86087c029c1e3093e014a02ec2a71f2d00e62738e26803f3b4c01080150cb2171c00f8039042a208201cc0210b52150c00f88c91da600542458659119a19443ce8711054e031405a82b1043e017c02e8f1f05722c4a00fc0211da6005432c85c7003e1f143dc8542803f3b4c15c80210b52150c76980150cb2234c24586510f3a1c4406280b50562087c02f805d073208545898d6f104d005610f8ed3018a030c05a805f00ba005400f8b4705560ae459281f119760f3c1cc821b1e1e0aac7698021057201740638b1700be087c59280c3016a07c429f8193161200e40bb8543018a32ec1e782a5053e020c34e86dd00c22ce41538399117a0a640ea85a90b8e234c2c4886704420bc40fe8ebb0cca327a29fced30572087c15580c50186017c02e8b2519760f3c1cc8b47016a07c427881a719fe374c43340c7843e0aac76982b9018a017c02e8b2519760f3c03080c7045204ec5db43cf80be017459f905317750aae155821f1da6031402f82b919760f3c29f814902862e9229fc05f00ba3b921e7ced305722d1c06180b5055607c42788543054e0f3c16488d2879f150c153821f0922061c44743998a860a7c1538215104d0aae10f8ed300be017415c91f71e05031e030805f17062f42010ced3018a02d400a801f079e0aac2a982b90436031c1cc88970041031e02e80b5018a0f3c15580611da60ae4588821f00be2cac58981390f9208ac0634399879e017405a80c50556007c00a821b0aa6030c0318d510a7e3dac1cc85850ce10f3e10f8ed3018a030c05a806300c2017415885f5079e085415c88bd1622154c31088d30b761f2459581f10a6e13c41ce8f6b0ce11f2602f805d027205145934621818a02d415885530186018c030805d15ee12ac0f8912110062cac0bf822c8aa7087c2a180c3016a018402e805303f2078c59543cf8bea08542a182a700c2017406280b50562087c76980c300be0ae45888b130aa60f3c59585bd03f207c457b88c28aa7017406280b505620184588821f0186017c5898b2b03f20f3c2dc85af0b76232434588d2879f017c02e8b4102762f4a10fc21f0bea0f3c2a9421f879e005400f821b079e1884251821f1d363b8433e852f192e425a310c6210f8b0bc443346218fd60f3c3ef85bb1abe1e7438885430e5218dc2fe87c50fd20a9c3dc8d6d0fc62d0c3e443cf879e3b843f5806100be0b1c178862109f62c842458f828c430f3c770806100be0b1c17887eb00a62bd4784848b20de3e0c27e87d2879f0f3c3f480630fd608543e286210bfa17fc7a787e2a3970fdc1ac48b989b222e2861c4ad076d3c0e02f805d17422c6c09e8b0e9dc7049491f4e858b8e0e6a6d3c2a7100534be697812c8c9717ac32548a98bd615644544cf589a63a12010c06300ba008400a839d073610bc29b858506a921860d981e690bb135c675484d9dfa18e4723454380c6017c2a1805310ba13ec27e884d088a122242ec8610a862d1c24584a310b9150e430849f0a85219e030805f058d2176433864319ea1e44644806300c23e5433a885d10af17f4861454380c6017c57a8f0309f6150c4338ee30cfa369c2e2885d20c2215a2a1c5431f3a21722a1c06300c2150c2d385a9239515ce2ac85ab0ae5409602790248ecb0d1c89f465b8b8a0d2c254865b0cd619b43b2523f89ea11b291ec3bf0f193dd603c8f74a4772b5427e8ae0a473130c91b4b6580de01d45b244bf897e104c85e523785ba347291acf03245548ce14f82a7140948c631f864115811d861fa83bf08421d84043522f894a13b4236522d990211aa915d0311f1d48a631d9227889a112c01752258b86488e164905890f30c9443c52218b7216ec554521f8bf6462a90ec5bd15bd3c6e78d871ea4370fec30b8424a3db139433e84450a1247b424152198ac247ac8975217a2f2105430052158bea15bc12085daa427090c6cd52118b8a41626b2c63d1ac93d3e2e08f4e9ecf01ec7b34cdd80e233727dfcfbf09c2137c4c3520f8766483a7c3c3fb1f0d483e272850b0995335e66b812ca41b01cc1388d468e433bcc3908c26a417090c5d14f0b9e16137460a4f3787da3cdc1f35209a4122a8c2f789fea41317b42f589daa40f179c3d15205875e398a901c63f0bca33aa16bc23705ad48060e6817099e333c472d51bf8bca46fa688c41f0c45341e6838d10a3ff123478351fd805e15bc75a51fb8c8a16d432651f985e647ca86bc415076d2e9e3ac87570e061eec86b4b15962a050c5d351f79742051c586c141161947d615389aca3e70c146b3cd671abd47c609a810ea3df17942f38a1ca3db153c0e19100a3d7183c70248c186ee23028f2d1e50da547a665a90bd0909479e03884b107fe419a8f2c6b3025934de69b82c2a3c710f432b5101a20207c42a751e1822a0f427ddc4dd1f7518be17987a30f621be431782d4a3bf0bcc86bd0d705a92f260f08d2c92bf44f4179895e97632ec440c8bc8a27b44f427084d912e14066572848f158d316e80c8e4a9237246c2f2891e91c724dc48a81e111c50c1e1838c5b0a992d4e5a984cca28306b48a050218bd240827e8c5eb1fa139462698e50a3a3078c8e851dd806e1aba006c0e300192e2e0718b8aa20717948814eff80e6) (ReplayFast.packedGroup 6 0x263a8a1c4d112fd441e883899109ba2ae2883c4d909c22682234c49b08d1433e1a6804d08d942fe16f82dd02ba0924067416982d2433c2654a1185ba0b7c11d8167019d26e650882eb05ca26e285cc48306de12227ebcfd7150a13545564a299452137c50e4f7d9efa42e284bd143212d414e0928186845f08bc8298a96a12f425c4c64967a17e441c4b9495592ce255417489b892cf0bbc173896692eb46044aa82eb12e9460617682ef139124ce6078932a2eb0b9c506516d816a0aea7decfbd09c2137c4b5514389c2137c4c0513f8576356473845798c6215e289dca4f09c625ca7b5d13b1ed62ad25b4c4a516d144e60f08d6ea24f26942718a9ea24717f408c446789ea04941a184670886223a890d121130a13544cc512189c6135c5495109932e13544c0510785de271a7ecc4d7151d284e50982e505d626ea509c9cb05ce284a7bec2e505d626da4f4cf7d1fb2134c4f44341868244fa87fc049009a06a286ec85708c938ae3358e2aa16342c454c84df156d408e8118ab909b62a22811c4d9204524a68918ab9092624a22bfcd210aaa10d463e4137826e4374012857f1621437609b821904224372878cf2b08ae137c54950ef8abe2c42652cca5023e435286ed0dd0b0d437e86a90dd8ac23e32753c2071d4d161e01285a911a615942c34d89839636227e0cfc104d943564478563162108261418208a17f0bac1768952a173271c1738a0ea163136426d8a86942327241738a10965b2cb42864933926612344924fcb86762c2258ec5eb1639256e4ad8fcb05d20bbc4d750ad805a007410d509789c62a12829c4df156940ee2da9126a02f10fc31d500585f20bec0674fd185d626d2458c4fb11613bc60938ef09f970bb44ad4a2f89a613645174f8f816a06a27b3d10708cd38ae337855499cb190c26884fd19c904de2dd8136999b219c1cf4b2d9c562cb209bc64917ae16f409b80250b52127c1b58f8f127a2b4c3218ccd1ece3e147e58abe999b16f409b849f06d63e3c56985a91fa2333455f4fd1927a124472587930e823cac1958395073610d46da4fcb89da3d8c8849143067604d401785690b493e9e09a8d50999b009421e8c3f199a18ea7c7c5091f9532662f78c989de3047c0174885853e35b22d0c4e109a6265a0a6c285058104de90e864917ae16f40a68137157e29dc2d0893c8b4b088c2d245a183c6190c8e88885148213ec27e84b715a504de1b580250b5213d421e849b030e12147e28ccd026e41bc2d04e87823a00ba117c4db09b22a120a6d21d0b7a269c26e8a77127a0bb40f0814d157e124c324867f1d0e46e42f1879b1de21d9c6018ad2829b078417681150926190c8dc8d7b0f3608bc0a64f839a7e30727bac5e90546453a7b5d13b09c226727b3c5bd134d3d3e17690fe9e7b111c60e4f09820e04a2781c2f122a13bd61e28eea9dcb159c75a4ee1876a45e2769c5fd217d1fa627b87e881ff04e407f4ebb8426397c0b086009d5b19fc62f4e9b8932478a734c2ef1d310d1627583449c73025c27b81a49c6b053c5a24e2f8cfe32aa713c5fd1dd138862f28f728fbf13dc3ef4e158c1a183c0674e0f89ba359235cc6b9097131ce1788ebc88d711ac636c443088231ae1098b91841a00ba5c6c0bb019607c2583cb91160e0efc1dd8b8c960f31ac1e38b8e80c7018c58383bb078e2c125c8cb9118e60f0c63640c7818e069a701ce690aa92ea627a8097034e05846f68213041a2ea25e8c12505ba3cbc1018bd09beb0ab46254dad9ab205ba00ac0152459369e00a8f669b2700547ba4d51802a48d26a1c015245134fe00a92269a5700549154d19802a47f2681c0151a05333600a91d2899300542644cc7802a4752658c015230132b600a91a4992300548cc4c81802a38822b4c0150ad131e600a91b098bb005470a4c1d802a3cf25e8c01522d92efe00a8d3e911b00544464bbb802a33325dbc0151c712ea600a9174974b005489c4565802a15925c1c0151f1d2d4600a8c1c968f00548774b3f802a437259cc015177d2c8600a8ba8962f005486a4b13802a42e2588c015202d2c2600a90ac885700542154b03802a380a57ac0151f4d234e00a8eac919b005471748af802a22ba464c0151c1d230e00a8e34917b00546634897802a364a447c015195921f600a8cb0819f00540674867802a3242017c015005d215e00a8c80904f0a9c410c2ed03b60c2a401c5b91dd518061e786008fd737d426547e9802a025c4008ef91bfa31740d347e387f210823b9c4df0662192c315862d0ee63cca3efc0971bfa069c1d090048fa7175c17147c984960b723e2d0c11a55188620d8d9e8b0b17cc1d791770bba159c6e245539c8e3da431c84e9075e45dc87884ca8a8700549138d43005d14fe31d83cf802a36b210fc213043d0e6678f903b20410aae11b9182843f00540c28c79047e489a063d0df0351031619f8d1881870b6c0b840b5802a0484858406396a22c0a030c30f0669017e3b6857a80a7335460940218bea176a00fc4f11cd900562a180211da6005432c805f003e234c15385c1118617942d4806300c2014c386868910ae1872029c54300423b4c00a865900be234c153886705e2087c029830880bf008400a886705e2122c2d485430ca21e4c3ce87110c6e017c75d830905da0a9c4138543054e008400a801f10ce)) (q (ReplayFast.packedGroup 6 0x4b0655d833115394a1e0639287204d4ab6960897905d22852947d28f25594b4e2158cc4a5a3090c91552cf9d8e0fba966c9a909ba2b82831d0630f51426e7d5909b03494b2e4d584e3154d4a269448944999b127c66652c990ce0e5a963cec70bbd4b161958e90a5872b042478ae0a5830bb417289689603107c58052bf8bb617742b683b6a57b17bc2f48aa8a57700bc640810509052a6e56f85eb15354ae602381289c7f155c71f4faf879e3ebc01752b7879e34aa95ac5ed1295437608f8127005e0c7486e52b39a5235842ca526f83c649ba94ece8125393f6e7ed84d309be2a42958c62b121d45ce20d912e87cf45cc1f352af95ce17a44fd524da49a13842698998a5574aac27084d713b926de4db85e50bda26ea4dbc9b70bd22902956cadf0bd227ca943c04b250d4aae4a684d3129d4aa626f8a2695972b2c2698ab6a54f412c56684d3157106260ed8188a4df076c4a8526ba4d649ba952d2a50bd217b453b52a5939617944e352a38bd619a2950c5eb0bda274a872c5ef21e5132627b83af21ca132294fca6105d6279a929c5eb0bda26fa8d2d1a524a6273273ec63f1cf94a761e79016a4a74694929529b91ca137449c4aa189be2a8268fc32b1a3d4a6627d92978bfa213294ac2eb14d94a4e027804703f54a4627180811ec9474619d8ef0984302540174b19928a380448b4819a4da28142f289fe827f04fc40c8b189783474453b4b4f969e30840a28bc0a4f34a0c93c528f8bda17944fb528d824e215a2e4c56f0b91437609390dca4d749ac2f288f0a3d7159c8f58e250bbd4a2e2f285ed12ad17261e785c900f6497a943d287018d4a262ff8942a50f027405b8d1ca50b0ce42f983ad085e2eca941c2e705d62852940c91705ca242293fc16509d6112c1da84cca4f326f417289cca48f29fc1728a469f633ec49238aeaa34315b47d7d1a124ed17261e785d30b9202fc93c4f6f9f5e3dba929c2ed12b12a1654285eb0bda273a1b0c31f06c244ba923c5e50bd62aa2542c9e10bde2a128e9d2531566135c4c95175a2ea491a60ccc1923a549f64a289431a5224fa0fdc42f0be607ea60fc5ed183d469617782eb12f116ae2d589449f63179c2f28aa290af215c8d240998172026248dc91b0bce17ac49e4a8d89ba2a32487c63f1f61237648788dc849b0934930527b852645ba2f0c5e11a5549e62b6925f19a6184293bc3ad1bc149d620985dca03340644a25273957e3c1c5694bcd86d2159c5e65271a4e217a42f385e513a949c693889fd0bde2a82938c5eb0bda2762937d26b11e949b62f485ed15d549ae2f485ed127949a623882c4a4cf08348b64dcf9b9e3cf2932c20d1e7942de2b485a69bcb15542a6850f1bc92ec61778bab810242da09fcbb1028a04fc5d54dd58be6375279ec5671cd33e3479e802e964f3b2c897481990322c9a638c4e31cd1163e27983ee828730d40a18bca8b17162c2c6858f18e1162e617858b1875498e7a0925ea4c345bc2ed525f8bb6177403e83cea4bb098c171525b805600740945259817203240f94d819b0207ca0f5c0db03d5495e206854ea4ab3bc415d525389c2134c4cd52518576493e0268cbca49b2ac426b8990932b136c26a84e31329492e46191aea493492427184d5129d49264a584d713a1258692484e309aa2582924ca1909ae2572884d1091496135c4b5524792da135c52b45a18b422ab426b898c91373a043ff84d7113525fe26b84d512fd4916526833114b12436486849309222962921c07b1cf701dc73d522f82d60b8a3efcf071e5604443ef517589c248ba884c4e309aa25ba7e8d17505ca3f42824d1092092134c564524189e60d441088219002921d67408874a46b137c4e9523181be019a50bc4db142d48be269896ea45b08fc915c2e31f6e46b21a0c341111d48a6917820d20a545d68ba89c4921f0bb417588d8921b2434246890ea44f0a9c6b6521d828a08d290dc1dd138947b64598e1710090c260ed897683b30764184519782a20b628a1c2ed232d2c8677c8b2117b13ebe17282eb13613dbe4df82e7140d3aee6ec88c898330bb4175894c92fb450c4be497792ee078c4d048e191c23ebc7b78a6c9423034c60c4283804628420a6c28302993a7e8698eba975304945d4421f9d3e087a3b9c48d0ee543ee072921a894312848f64c6781a643ea233c0e318cd04be06d812e83973a3c23340c38396030a2b9c5e50ae50d062b1834096cb01c45b251fd8c7a48c283ec44120f9404e03e8b1082a301c40a84f87811a404a7a1c2751f0d306601d8c18899311142644cb180f632c2080c149020136762228d9c9bd303847a14dcb836637a25d2c2e11749319e1fb8dca933b0b8463348e192e623840f1899ca3ef0bac17288e6a3c7478c4e082e71411478e17582e5136547568ea82ed05ca236a46ec8dd05de23a28eac8dd05d223e28e9c9c105de25b28dcd1b912d60bbc4df51b985d60bb44a54ffb8672462a7f6cffb1fd946c60278354a34b414c7484c1d9cde111460e5199854635b28c1cc7f0a423c7a8c0ca2509a2289a884d0491569414e1a6833b1de2215c7a8446588ca11b42208ef08fbf0cac3ef4965a0a625941768a0ea0a70b941748972933f127c4cf4fd989ea414a159c26505653f1688484e31fb1267e22285091f89263e4c784d909c2267a4c7cab709ba) (ReplayFast.packedGroup 6 0x25dc0ee830914e14c9e4f981e1138d4a1e27a86c720fe48fc2219286a5ff04dc79f51e7a542479a973cfa51e81418e2f29062a21702343104995932a3e5279bc4e90be61fac79b5083843208446e74f198bd20bbc78c8f69a5fe326a0b4c63324324542046c4eb0be60ebc9738f6902d218e4297808c9f9b1a246c54f1985de399a780c3470ac23e6c2fb912f1b86395c05d842906ca0fa40248f189b1719047e643cd8c7e17bc3b686ef0ef63bac1e6825e97430b943d54b33894a3c02592c47b19952c6e57f9083074509ae885826b0a5d16163c987910ea232242c240d781ae483257fc3f507761e82201c6b10e3a100c57f8f20961f0f8c97a48f59b1623d44744b0d964a2e845868b33028e2c6a586cba1161a2c3a47ac2a7053e23d2821d043054e0a844e0504393ca0a7c52f4d8b85420a7c48a4b4d853e410a591c0cd1b152c565a68b15029204f459150c5a18a032465d53258cfa325a991d0bd225d4c8620786109a0b271c68289f2a5db30bc2018c36a5a304dc394489b821e14fa3ffc7ff09c2226c4455235857601341089105a20a34aa6b9ce491ae609b2788c55f246a19ac7c6888d1e2148d62df865c9a030a7c68051cf853e3262295c1e10a55470e2098514a177081c85d82dca20b18e42b1828f851e00ba812c13521ce34dc1134cf7980633dc78350098656473a7fcc34b1d213e462fb85611e6d2da627084d709c62b0456a8b6915453b862b0926096a713a41d78b529d4f1bbc12f4e818ac23bf2730c5e90b6617fc7304e678bd2398673390329a4708047534d178ada3b849684b1d8c7e2c725d3c2f309fa348c0aa8ba68cbf10ec730449d9df22f6419583a11f210306060867d0cbd030674080c1017a127468b85150cc219b47fc83712011353e63c820d1a8503ee04780fa92ff25fc4ef84e112a113262f984c8913b155c44e47878f0e38ea5d9c4f5024640948824b0987522eca1a6c123069a44121a4c34901263aca454cae309b62a9a3b5c63f09be22a22b9c76b0ae511b609a8d1886a703145848353024611b24cacd4f0ae5163e976923513bd0f9e27983e70b1d25f64ca897ca2e717cc72383af22e52a361d08de092ff13648e1497d92fa25fc54653158752401280ad01526294c7e7598cff22ed47c670a889ca25b497c2ef8415176d018689680608dfb18ac37e4599889247c2084ced724a2042416285990c7534962fa88791c09025604a8349243d324610682bb24b649446488d25058942c608d8b209fdf137c52c4fcba56642c25a8cfcb16a10cfe2f98fef067e4a6298ec5f3075a0ce45d9433f8be60cfc1d68bb29ef713dc0498f7a811b17cc66285d91bc202346d3531b8c720f3c0b18e0ca2e745cc2ec5319875a00ba98bc16124bd4c5652b84d114b1188697386390c4143ae2f984f721d637f41d69266a62713ac6418542a6230eb419c856d065110c62188d128b47169c1bd85a286cb17cc1d4840f17650d861b2836086d3171c1b48396a61f3ce444e824b005d4b9e1d78fd48c4313dc1d78efd1ed205940b48620978f2f1c9738a26a61b45442ba52998f922cfa739c5ed121d348e0aa8e728d1b348c94c868c9dd308ec0674d798e2635e2758c5571dd122d62fe8b428b0b046445a8eb08aa7090c70e85850aa53a5e2228e96a3ff47fc739817918053a5e77e8e470bfa3a5a97fc5fd046e2272781c29324bd260e2fa8e1d04863c0a48ec983123a3e14543416f8486397c97f8fb7005605ba985c2bb226a48aa71fce9b1c7e3ad222dc33108b54c260ed8ee69d273a4c61f53078c7a36ca982c1371ee54c0e2fe911ea4ef138c79f5219846e0b4a8f3ca970bde27ca54dc5e51535465e11b919692fb26544be507b8be248624bfc4d112fd11062b69276818b11040624f8789a641ea683c2e91a0d18be172862e9e170bb478546b989ae1ae20dcc1b923cd146617285189973038c65c4c1f89ee3e1a5e8ce8f17a1150e60f8542a433033490c4307820e0c1a104c209058d4c061508c98a5ff45e490b83b6a563127c2a652579f0a24f279fd2b11ac90f161e280df1e7d3ba610e8ee89aef0cc42bd4c1f80f201f426548eb9aee307c475503d826a112481e428f826a0a3a3b0c0d90ec1155692b8554916b17f445a45518bde2a4a111c223058d11be2a8846f0aa91fae1d78efd09d245e4897841b01961faa97ec4e307a53cde1d78efd225e3c8c2078f36857b0bc415e8c8e945727944428a2aa5f72a2c04089e69cf701ec808866f1cf53bc62fa8dce9d273ad42b78ef0817f02cc05f82b11d254be6690839ca5ef3a344474cdf80d6337c136459d863a2dea148c59d05213eee1768fbaa5cb48cc53f923325c9410e17590429b5b0b8c7db8daca5eb3e9455552f389d6058c8bd52f1841a084c6a152ef9d1e0494235834d06762e42976c4db09b2273a975cac10b722b1a159c04905652f1e2498bc6a5d32a6c2f38a968397126c0e552e789222402972c2a11399192e5038a09141a192c50752e38bce179452752e1948e16e45214987a5c2266c26a8986a5c3138c26b8a94a3a33a043e091d10d8d2f361b28bcca5bf17ac54452dd8c721762454c33111514b6e2f585e5144149561069254868713b41a152d995c226a40f08a78a4c7356493152d78b52377a96ad2bd13b6179c5024d7b854e35ea3d9c42f0f65))) (q (q (ReplayFast.packedGroup 6 0x187c2fc858f05e62a04868810916aa1ca427d85fd242a084c989489d848606122dfc22f075a17ec717810885af357c8fc82f30f261e740ea86fb0e2238e41818295029e0b5c757458f821204dc86885fb1c5d0eb611785bf021227a42c78621075a432c179889d09f64a5c968489d845e16fc08489e90b1e18841d690cb05e6197609b8b548b7f279c26c89f8845f08bc2df8109099e404481682c90242046c60e9235088a36ea32ac163089a3832117c5bf099e04241178e6f012e4244164820d111a499c1d58dfc8bf3431c7f78a4c845f17e410a822e8bf3408c2678e6f02120b242fc8fca8c3f187c9548a1a8c3f136450b45f9a05a01346a745bf93d240542df88ad254e042454082152092025c2fd86630cce090c909829506061c24383876d191245442ba82150b7241222dfc4cf021227a454085fb0ce208548248097202a198c333848305e616fc82584d909a20a9c2dc8d090f721c342fc8aae8b7f40544f4848302122a0417984cf0bf619c410a9049012e198c33385bf15720a9c2dc8d090f721c3456585f98d1218742fe85f9223d16fe80a89e90906042454082f3099e17ec33882152092025c2698acd054e16e43dc85f915964c0c2df45f9847a426c7168c430caa31422dfc9e9202a134c56681091502120c1798215209217ec7578d291596159c860829502122a0410a90491bd616e477c832b1e8d120e5179180875b26cc26c89b48213120c08483ad1ed504264bd8483131e441c3318109134604dc322864d0f321a24803841d13123adc1958ce8890704244d18137220e25ec4c4866309063dac3218e1b19420cac2ab931e8907158c4c443ad92f626242b08f36829b19fc76f4109a20e042489e82a7075a3dac2dc897b1312133c164865d189619ac0a68deb1ad20ebc1f6410985920eb48838f6b090604248164483931e16fc4bf913d0906257c3dc45bf9e8a263a241c97b0aa626221d6c989220e0eb42b182c90905158e2af906e8907441c89e82a7131e17fc2d98c77196e312a1d6c4cf12f617dc338913d0b7e194c32a898f0f720bc44af900d05810d0e1648ea0821f2e346ec8d931b2e043a184c30911c508ee11d8215068508ee241834314fa08ec4d582ed113a29145748aed0bca154c56c84d721ea1ed41d644838686120c31f821515d1120e553834315da179c11d92cb113a291453e89ab05da481c64482430bea0eb42fc8561017243047e043ad868629f411d89ab05da22745228ae913062f5c4874343847626ac1a184e1158a135c56c843f259623447f183ad023e0f3c8b943ad847626ac1a184e1158a13745718b3325950d0e5018a7d047626ac176829f06862a9c1d687090dde2eaa1d6ca7d053e08ec24189aa8687280c57682ad06862ba453e829f047626ac176889d148a23441a9864115fa2b1415c924086a717a4700883d19350d0e53e829f047626ac2b8863f19323c64553423b84762b8c576861f154e107c1d6834314fa280c15182eb06a62ba42f2863f0ac5187e11d8eac8ac72f5c73543ad86a62ba411d88d10cfe317c1d6832b1e9211ae27a812508d50eb6576823b15c60d4c5eb8ae90bca29f4153889d148a19fc62f8aa71a221e0464487830eda260c799435395da08ec571889d148a29f410a8a0305d617a41518353174617f41d68aa7083e187c84a878a875b17c411d8e2e86a708dc5768215140617a453e82eb0be208ec33f83230ce22b1426786410f561bcc3bf434384762b8c44e8a45115213443108ad8850b058492e90cc847708ec10a8a7d113a291411d8aed0432234450185e9050a08dc1088b4d05e22cfc2b19030850b0a14553889d148a08ec17181611cca0eb497b4285913a291457685e914fa0a1411b82dd05c60bc40b28ad909aa3f743208cfb15890a1657685e914fa2d3444e8a4504762bb446882f121620b7c56c8161050a190456281250686223a142ca7d05d60a9c64e423b94fa2ba431f823b154e17ac142823706a6280c175829f169a32748588ad8850b2ba411d8aa70bd618fc44e8a4514fa234416e82e305e205940b08ad909aa3f7450182131d3e17d41e7927a84772ba453e8c5f15da2f5c33585e504760bc41428a030c6e2d343848707046e1db4644930c850b227452284f111a2084c04b90cd06a63abc7db820d050a4cba1a9c89d0486291211dc89d148a2bb45748a7d11a2143416e82df15b208dc125816102ba0d4c56284d32666280c109823b265d4cce2f282a70c7e0bac64d435389e2234424c8352a1630bc444e850d14893b8609090b0913b227410a8a7d05e60b9444e8aed1a121c1c64487090df61db45748bd70bca15d42fa8168913b280c46890df14fa221438486ef15da1dfc11b85e9053e1c34344876d05ca2ba45eb9057079a15d42fe889d154d17e62fc82431dc133de0ee8cf6a60318fc980434182d60d0278ccaed054217a41778ae917ae243c2ab8f189287111429f44839042250a236c43d08da120a998c4c31db941a618883c3119641a40424c6f8c26108a1aecdc906ba31bc2c88c2ca5a73c749698cdaa06717a4819532f88562c828e4c5fd1d3d403680691c8a20b08541564f1184220864788910499ef123c67b532d859237ea3dec7bd26571c4468450578bda415a994cd0114ee0a844e34a71853e27ba4bbc31d1a050fc633583f08613) (ReplayFast.packedGroup 6 0x337407781bd18562f7c59b80f9179600cc618810b010e0ee41e38c2d221a332c5dd40d7815a30bc02d8c37010630cc07580e9184a304406b8c3100ea03dc61d82750c2e32e207bcc3101ce2cdc0418c33186e166c07b8c2c8b372bfc39c86a923b503de61880e9182206cc0758c2501ce2cdc0418c330b36308c13880f70d09166e02580eb01ce098c7a085831669035e0748c11036603ac612805b010630cc1fc80d101ae1a5c349873f241a43ec2cd40d781d230440d980eb184a016c0418c3307f2034406b8f0d21f630e461d85d5184648344a18d4511c5250e0748c1101ce2cdc003830f22b230b41c38c3491c7020c61980eb184a43ec61d80e7166e0d6c07bc5891e45035e0748c1100b6020c61983f90e761cdc6a288e31eb6372a056cc3701ae03dc61880ad16ea238e07588e2815b30dc06b80f7186202b459b80f111c7238c61240ad81ee30c44718c2501ea02b2471c27504e2166e4a18c3a815b03dc61880ad010630cc1fc80d10b361a3c34b875b0e7e45722dfc17b17bd166e608803300ca166a07bc08318660fe407b873b0e721a4c354869b0b7e309407580f501e22dd46088b370066166e5e191590b3516fe0418c3304e609c46158c230b7e2dd44718c2d06e239344bfc373166d238e1d18baf095a12c40bb80c317bd16fe14a80e7166a020c619837123b630b207bc0831866034421083bf07762dd461680eb11c6309206bc083186630dc1fc80d716ea039c07580e9184a03dc59b8c11010630cc068831f0296166e768848388ee30d218fc0550e761cdc3498dcb0006019a07bc083186643ec7868c3b1872166c79140d7810630cc61b83f901a201bc07b8bcb00ae06f406b40f780de020c6198c3707f2034405d80b9016603dc60880ef22ae2cdc612805501f230c418f85bf19ba45c45ef84831855238e78685f986e230e2241c10b166e00cc6128083186603440598e4d0bf22f0c348869b0906021a2fcc10b08ee11f461a8d0302922ed22dfc0831866034439b84211c9a120e1e38371185903e659b803300aa3094037808318660fe406880b9077e1d84210824f04a21cdc6118cdd22e238945ef82db185503de61b81b300de020c61983f901a203dc06bc76920ce1cdc256842107720efc06b40f7810602cc02a8b3706fe0df41b9806920e60d8c23e8ccb051d03ce5da80ed931230c206bccb51861020e06880ed01e62dd459b80330bf2019c348869b010630ec0798b3701da2dd401980f7182203e461280d101ae06cc0d881ad035e30dc6158bdf1796074c0858bcf010e30c41e185bf1859079623f8c2e81af1a5436a86910d361a3c35d85f901e62cdc07b8c1101da2dd407c8c2501a202e406b8bb502fe381c0f28c67049e0c046118e25040630ac165885f1b5e2f7a06bc0d70d221a6c347871d010630ec0798b3701da2dd407b8c1101f2309406880b711c6120c617897f070630b46298c371312319c4a1498982ee05ec5ef81071e4925fe348869b0d262cdc02a839b19661754611920d18ce4bb40bd84c317bd25ee5b9895f84a2250e2ea8c22890703cc07c848291c703cc07c8c31191a30bc241c3771669035e07b8c1109060dd4617868f0d6217e40418c3b01e62cdc02a80ed16ea03e461280d707fa4bb4618853108ea2f2c09688d19df62f7a06bc68f0e3a1a4c06b8c231183309c385c5d5186117e60798b3701ee304407c8c25029630d41c68e4c810703cc59b80ed16ea00cc07b80d1010630d42fc8c370e16019c454c4751da11c2e4548c2f080a17e461b80f9184a09d40798b3700aa03b45ba806f01ee3044068868f0e161da40d68bde9153020c61a85f908e630da2fcc083186a17e407c8c250bfa03cc59b805501da2dd407b8c11080e06cc7648d450d26040659b8bc31da211dc1ae8c2e810703e4612827501e62cdc02a80ed16ea00cc03780f7182203448ac868f010630dc20381b30ed1020e06880f901e603b45ba80f7182217e46168b3700664564348869b0d26052c02a8c250e162f7c0bd81ad1422319c04181011d9230c4611824f176a10140268c2f0bae173c4608f408e171a4434d868f0bf230b407c8c2504ea03cc59b805501da2dd4019806f01ee3044068870b1bd21da461581af1796042c04383c31862130c5e7817502ee319c16d8c22810f021c042825102ee3904611470b816e02e40598405080230bc6188ec5098610ac66d45f981f2309413a80f3166e01540768b75006601bc07b8c1101a20db46178405070230d48ac868f0ed206cc0d681af186e2f7c5e585bf821602cc592888c890706cc0d78c3708ea2f2a10fc50d043e0bc427d865c845f0aac76d41098bf2042438585bf1c5e22a424192a70212434c2fc82c9205a048408d83cf261e17f47889015045e199c824913520ae0b743c582f1265522a62df92a7202a17e4117824f0212133c33182cb110a0bcc8d087090e0e1db437d8c8902d2404471782c9162639fc824470b899e04242fc8e6f0caa17cc3948e2e8c3f1c2c7ae45f98bf222a4868822f053e2a0408481371abe1e7438891111ada0bc430f48a9845e2a041278109099e4bcc808872985920aec02689428c3f143430f45bf8be62a022c7c5fd20ad0eb604b8eb30caa4854446422f821208bc1d6858f0b7e434454087290a1a0bc45aa84fb043d1ca611783ad0b7e)) (q (ReplayFast.packedGroup 6 0x22341938c2d20d230c2068c49b24a102ce03281d5029630d445492ed186e06cc0a28bb51da2041406d8055001e01e40e482c101a22dd403780b302ee07747cc816d1c8212b48028c2320ce141c13c875f18761cf46ab8415186630c41df842081a301e4760819518ae401475f91a6816711c4082803300f230bc665804d21aa22346dd8c2d049e3c6c6e440b180aa06cc28f83f900e609c477f8cb90daa3c9a043c3c720d62eba022c17f0089020e239847f0285012e239830d185d00d6291814b1b1e4562007c0831866034404380d7186a003c59b80b116ea03ac0748c251822148c0a580b3006a012c8ac8c2b0d2a0c040d890a481670fec1fb83f5187630bc61884791d71012e0588b7501ce30b402580d7186a003c59b80e91822052c0418c330a4603ac612808701a200d48ac8b0b0d2e185c30c873f187630e42108dc507720c6c2cb403581ce30b40588b7501d230440078b37010e020c61980b3006a2ed407a8c2f025e03bc5e540f581ce30b40588b7501d6003c078c3711669039e06b8c35001e2cdc0588b7501d230440a580871e960402058c00f166e035c61a8087010630cc0788c2d0162050c79a81e4816303c461680e7016602ec04380b9016230444668c25001e2cdc0418c3317862dcc347869704a21c4c39f8c23190a30ec2ea91db186103c607380b30176021c05c80b118222334612800f166e03c45b9824f04a2308c0288f410b063932079c3f5186103c60598087001e2cdc06b8c35028605245da80ef820a03b623d897681cf02cc05d8087017202c460888cd184a003c59b806f00aa13ec0418c3301a22bec1dc83bf07920f2c1e38c31185a0c6486d933117be039c61d83fb04ea185c0768bc30d1e1c9c3b4860b036e191c3d8825302fa1e5a076c00f166e035c61a80b3028605245da804f20de04141e740e78772021c0418c33077e30c41e38c2d21b6174483740b1801e2cdc01980d7186a021c0418c330a4645640a586910d2a1a5c34d86d50e7e45045ef80b1185a039c1dc83bf0d09039e0418c3301a202dc78b808508422ed41fa80ec8163003c59b80d7186a00cc8ac86970e7e1a4434d80831866148c04380b7078e2ebc57f8f1701e501164c48bb4801f035c61a8087010630cc06880b701ce03bc5ba8c110a46011461683c7001e05dc0bf817b176a2f7c4c491ad186212b41fa8d790745003e0738b75010630cc0228c2d078e003c61780d7186a03bc6088523010e03445d7869f0d461b5439f8421015e36fc0a0847f179501160078373185d003e0738b7500de03bc60880f1184a035c61a8087010630cc06880b3001e30b402280f507720efc6188319097e436c99884ad17be05ec0d680b102b203f429f40b187ee016c29186c10d7e1aec39f80b10d9e2e2c14e81e881eb020c61983f701de304406b8c35010e119c39d87391a8a1aa434d80f5000e0d6207ac0e716ea03bc6088f17176a034405b80850b3605dc0bd84ad235a2f7a007c0ef1822039c5ba808318660f1c007846681af020c61980d101ea30bc2808b7501ae03c461280f9185a0f1c1c98c390c3223023aec00f084103e61c480d78a022dd407a8c2f010e02ec05c80b3166e1d7460888cd184a03e472680d71822020c61988c90f5e1a72464c0b3017602e44668c25010630cc068878d0542230600791bc8f5f351461440f9816602ec04380b901ea30bc280875d182223346128b3716ea020c07c8c328ebb2cdc041830d18651c2e5ef8685a1ee30c22cdc0d1016e3c5c0428ef301e5140604380f501ce03a44548101185a03ac211c38716690c3623a8297825e2f2a080c0e7166e30bc068803700ce1a3c0418c330e3a30a207ac473010d02b61fd8c6e810f020c6198c37010e147c28d8c11186a03bc07a8b37184a02b4617837b1c9902b605b80b90176020c6198c370a3e30444648b7501de2cdc07a8c250a3630d405680f9878e30b41c38e4c815b02b461880b7017202ec0418c330a3e30444648b7500de03bc59b805501ea309407c82511846175461d85011e8503e605b80b90176020c619851f182223245ba80ef166e03d4612851b186a1e3434e8d451c9a30a406bc387185902b60418c330a3e304407a8c25016e02e405d88c916ea03bc59b83f9062a02b48a2923c815b020c61983bf01a20e9438987370542108a043c083186630dc0568c2f01ae2dd40808c1101de03d459b8c250066021c61880f9052e1d82043c0ef166e03d46128087010630cc1fc80d1061a108439c869b12be1e32186c083186602ec1dc83c70ba230b48378eca820301bc02d808318660fe406881b3061a32e46e58d470e6e04042108b37078e03c46168c250c320e2c61c430d810e020c61983f9061a2cdc0788c2504e2308c2cd873b1a8a23022cdc0831866034421083bf0e150c360d9808318660fe406880bb02021cec3ae842107720efc1e38c31185a456c7654101806601940ea8083186602cc6a28693178645647688145186a2ed4082847123960c3468140f7862a0efc5a440879876021c61280f101ea304402d8083186603dc302879f0e7618246a287ae81ef2cdc0198c11036630ec037808318660fe40688cb91b96351c309868f1a8a30e48ac8c35070e0402043c06f00b6020c61983f901a202ec14a82750c2e43ec65c87390e6e304434d876922e2) (ReplayFast.packedGroup 6 0x2f2a0bfc00b02ee06646f38b7482fb09bc14e82b1184905ee65e8bca82f3002c1f083d516ea020c618416d9a72309a09cc00b182604bc66a8c11025a44ac5ef40f99a6203ae5ef819103ed0186075849b186a04e4619844f0016373407c8c2f00c2048c08e86e107160cec59b8c130e9612542918c1123522dd40418c3100fa3462030c139093603ac07c8c2f1b9a30d4619844f0016003c8d38b7500c230b41c58b3718261d2c24a85230a36304461b81c703e50186614803b078e018207ccdcd1866113c005800f06fe0dc459b8c2d0f821b8401b8d7d196a469c3488c31160e1c5c07c40eb893604e46e6816d069603ac80e866117ae30e2075c49b02723734075816d986a30cc0058c2d073e1f041ca8cb518620eec48c85230a36304461b81c70dc2443a0accc7d166d052e0a59129127d052e2d685aa8287003c63e41398272050c6188c2d0622113c0058f63033e2dd401d83c3066a1c5438d871d0d2e309c5e18c2f028b0de459b41439b9a0506007813c827337340078139027b102421b4139870a2cdc6e6800f06da30bc2318c35089e30c409c8c37081a10da09cc315001644c40418c11020346a45ba40f986220cd2073c083166d03760968bde810732345e1400b8016304407c8b370202050c61a8149176a04140e180831866003c09c842d0582037403c8191200a05b206ec0e7184a002c60880f9166e04040a181c3010630cc09c842d001e0b044578c2304e214e461b851701ba2dd4069805517be3c140dc8c311d8e1eca09cc00b182203e459b8101001e37cc0a14101810630cc1c6800b1822151407c8b371c9a431461240f98016330460840ef9a42304206ec00b182203740cc8bb501de2cdc09d8bcb029230d404191ab186503be077800b182203740cc8bb5010630cc007838f186a04f407acdf3179503be0058c1101ba06645da80831866151461a814901dd03760418c3300163044007806b166e03740f98545186a050c0a487a7176903760358b3700aa020c6199051185a002c60881ab0382071c0e281c317be30dc6158bcb00e204ec5da8269235230941dc83d701ba09cc618831107fe1a9c46540ef80d62cda041c00f01ea002c60880ef03e2020c035800b1822070c5e58083166e050c09d8547176a46a464b8d3a81df020c03580ef185e002c608800f01ea07cc0e18bcb03822f7c03881c5185606ac66c925907ee016c0418b3701be04ec5da91a91bde0ee46128f4304e630ec6a386111a8a0faa07ac083001630440078199176a03d459b813b1796070c0fc8083001630440cc8bb501ea2cdc0a48c35033a003c2a3867101f20f9461640f98106002c608819317be06645da80f5166e052461a8535186e151c28b80f9186212c458d40f980163044041819d0ce206640c983df161d03d6035808281df020c0358083083a002c6088b3701de03d45da91a9033234ec2fd87a7028603e41ee86710a8e07d207ccd3b23521e3c6d240f581ea2cda077c0830016304400780ef176a03d609d814909062f2a077c19903e2070c1b7814281d7003c13d40838106039e0058c111bae0b02041c083185a2dd4007827b166e00cc073817701de03ac59a40ef9d8e0c5c6188e09185d03ae0058c1101ce003c0418c2d04f62cdc0758c3502922ed40a1804f020a05dc5ba803306e230bc7048c3100fa0b040778639087a160c9338b7b1e820f6489640ef80fa340a075c00f010630b413d842281cf003c0418c2d04f62cdc0058c1101ce30e41c38cc90285039e0078083185a09ec59d40d192524062041cb75078e0cac20e800b1822034404180eb1bae039a075c00b1822009c59b83c701d6093c6fb86a30e7e1e8428b90c481d7002c6088dd71856009c59b805501b201bc00780eb02ee2ebc34c8713055e360c13782810ed245c40dd81b7186e476c5e58bdf1862042c91c40eb801630446eb8c2b004e2cdc02a83c701b201bc00780eb0e721cdc35482af04de1da48b881bb036e30dc8ed8bcb17be2f3c61840eb8f42145c6c040e7985601e403d807d05c22f7c61183e905a220ca041c0d1166e2dd461280d70e32034459b8c2516ea035c7268d45078e00ec041807b00fa308c6188251062230a43b08335185e123c1bd8c3481af0f1c34e872b0e761e3462c82511876308c2ea86831861020e6128b371a8a393406b8bb5009a30a461780e7010611f423b8ccb06424aea073c37b0285035e0a4813b186a2f2c6148477185d034602180b2804f0fec1fc8c3b168e30da005c00f00162cdc0138bcb027231f45da40b3801e32fa013c00b166e003c0138c3907260342013c02700162cdc06b80b3071e30ca06bc00b166e003c068cc35028e1df45da40b381c6072423b838908ea30bc6168c3725da30a428f8d450e763c343cf8421184a184c1dd8c3b1f0230c2013c00b166e009c5da8147186a0e246168bdf176a05e423a8c37071e0df461992ed01c6147c043806b16e9009e0058b37001e1df2005c1d500ca052c7688c3508ee02cc03281d5029630d445492ed186e06cc0a28bb51da2041406d805508e242bc0138b7500ee011c2b28077185e332c67f8dbb04ca22346118c25185a002c9064027820a42bc2388bdf186e036c0ea803302f6034403f8bdf0242417406b81a5004e01f401284f7186230e4834857d06aa30b206bcccb1a06))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30c4000800b06ee30bc0068c3100020ddc61783fd000a30b400780250efa2cdc01b805500ea01dc01a8177033206546088bdf01b645648ee81ad0d1e30dc3b4840d03a209bc0674035808e018465e80259862001461680010016003c5e58035071a0ddc1c88c35185e2cdc01b80250106309c5ba87230e4a469c66a8697077204b48ac872117be304425681c118ad00d65e58c31006a30d402680ea806b0004005838f06ea2cdc6178083184e2dd43918b3519aa00d46a640eb979630c40028c2d0002002c0758379185e309c38f87230d3633540968bdf01da05dc0c8819518222dd401d80d51e2903b6005800106f230bc613872319aa04b45ef80611e1103ae5e58c3100c2002c59b802500961a3c358812d1e122f7a025cb3700162f0c59a8d4d16e900960028c2d006e002c0bb8a1116ea06640ca8c1117be34bc8ac40058002002c1c2836d166e30bc0028bcb004a30c40418c2716ea1c8c8288cd5006b065406e4025966e30bc0bc8140800b0004007800507aa04f2002c00106da30bc1c28b37001630c40028025032a0032012c00b20a200360418b74800b0184082804f0252003c0008383187200946f98c1117be06b41b68c2f18620ff41c28b3701b60e0461a800b02ee001461b840d03a2033c13786a4800b05b45ea400180c230cc0258c35020630b40278005186e00042918c11038e00340828cbd0322066c592831d1776334c6cf400d820630b4005800d00ee01f40128b75186230e41c58371166e020c617400d979630cc0258c350002148c6088005186e040c616800b001a30bc01a838b166e04e460984ad19aa04b45ef84c318621c8404183b9020100d65e5804b186a003461980010a464be4608400d9866040c6168001009630d42918c11006a0fdc0138c2f06e20dcc59a4001800a30dc0818c2d1866002c00680eb179600041fb83f5185e30c41b8837300fa009c59a40eb820a1f740764001801a003c01a8c2f000206d40754035800a30dc0e38103185a30cc005800f06e20dcc20b8c39166e009406f80cf04de03e2000cc3300160004008868f006a48c459b40359a4200360818c2d009630d4619800b001e304401a837307161df46178c3917960fdc00681af04de004439b8f0d1e9a3092008c71d0d620d640088d52806b30cc6088103185a013c0258c35166e00d407e813116e903f6071800f234e0ee41ed8c3107ea108439d87390d261aa48ac8007800e0e9201acb37186630440028c37020630b40258c35001605dc07a8b75032a2f7c0d68dbf006a47945e540f581c6002c0198bc30d221a5434d86d5010a233c8a083b90e1500d60bb8b37000a30dc0258c351866002c0ca8bdf035a36fc36a847f182630ba002c103185a012c61a8c33001e00d40bb800517961df459b80f501fa304207ac00f000a03d207ec51b00162f5436986d70daa1d2439f8c13092e1e7c61785bd0bf1001601a817718660fe40258c350a36040c616800b037a05f459b80fd0d6205fc6a98c11000a1aba0bec04b025613ec081817d185900d661983f9009630d428d84fb020630b40278061006a304465e8bcb02fe03f459b817d86e6121a07ec00b01fa05f42fc8c2e82ff06f400586b10eb604b42838bdf095a44aa0bec0df07f2146c39b8747084a16f424b40fd81be06f400084031ea900d661983f9009630d428d84fb020630b402780610016038c0d980351796015c3ed8f09090e2f7c1b8837301fa04b2098c06100163c242df88de806b06cc61980e307f2012c61a851b020630b4005800f0efa2cdc02a81310f3e10841dc8e0b16ea01bc0198bc3006a1a3c0be8dca826306cc071800b0e761cf418f86930daa2f0c0f58b75053235346124103809630d4619800b001e06ac61b851b07f205fc608810317961df459b8d7d23ba1a5c0bb873f036e1e82081c1b301c60fe428d800b02622f7c081812d1ad61adc0bb873f036e1082098c00b039206dc210873b0d6604c20e4c177032a021c5ba417f801e03ac0d58c37009630d4619817f1796146c1958061001604b409786b719aa30bc3828695092e35f459b837f187241cc81d417f801e070c3be817e835706ac6088d21001e06ac60881c7186605fe59b817f03e506ae195804b001e06ac5e5877d08fe0e5a0d5c1ab0377050c59b41ab835e30cc0258c350a46038c005800f006e35f401a86950d2e1b5439f91bb02ee06dc3d0842707f60a9c61d8d911849014e61c8357166e002c6a286931786019c5ba8007166a0d6c2c582871ad1012e619800f00a6012c0ac412f99ae30a2025c12f185a3044071800b1afa1a5c39f81ab036e012c61b851f0fc506de00783b9078e469c5ba41ab801604bc6168d7d0d2a1b5460880e302ee379c5ba819517be06b40f3851f009630da097cc1101c6002c1c4836f166e30bc0d58177025e2f2c23a8c370366147c0f386d5182504be1b78c2f071204bc59b41ab86de30bc1c48b37009e30440308129020a0a5a07ecb3700161acc66a8d470d2a09bc5e18b751ad22cd2029cc3300c2002c00781ab185a013c1c4836f070e2cdc61781b71b4204a465e8c3701fa2f2c0298f20836f30e40128c33166e037c005817703322dd40198bc30d221a6c04288cf077230c418c8b131d8506ae0d58d21166d06ae005800f1afa1a3c358817f03e6070c0e0819d81ba) (ReplayFast.packedGroup 6 0x441dc83bf186201f42088cb5004e2c2c0298c3b0c2617e2029c517001e0dc461c8f0d184a0a1c35e80ce804f0fe42848c368023002c5e186970e7e1a5436a80d3000a000428b842107f20fec1fa8c37187630c47b6807d12f62f7c6129141004e3042003c0050016003c8d3905107b60ee46198c3107ea0dcc59b80df00221cec39c86930d52001c033403b800a000428b800f020a041c5e58bdf00ae01c40da803b16ea469c82880531865004600290511866003c8d380010a2e037c008405387b630c41fa837306e22cdc61c80df00221cdc3b4826f1ad22cea01dc1051796041c5ef800b06e62cdc6978bc2804b014c007800518fa2cdc01d8b750066034c012800b06ea0dec1b78067186630e461686970d2606dc39f80d7015a30946ed8c3a80a700ec5ba8025001e31f459b800b049e014c619836f16e60f1c616405386ea009201dc001001e00148d384ef1ffe17ec63e8b3700163534131803b07c63094611853d186e151c5988c330162304201dc52d0a660f8a012cc2f001e000463e8b37001612ac0128c330a8a0e04298838d182230b49768c3901b60d7c6ef814a804b0004252800524b6003c63e8b370a2e0fdc06f8025185a013c1c38c3900a61cec21084251e1a0ee43098c2506aa30ec1438ed4804b00140008517001606dc6be8d7f0f4100160008517001605dc0028b75008e06640ca8c1117be06b40128c2d007630cc07181e70da61a4c6be80b3166d00ee0128c2d000a2dd40cc8c11032a2f7c0d6800102ee145c005803b166e00dc06d81e70da61a4c033403b86f20004617842f004a30b40028b75033230440ca8bdf035a011c0bb8001001e027413285170016309407081e70da63514629826b186d00960028b75033230440ca8bdf035a05dc000802506da00ec1c28b368077145c00580db03ce1b546a083e10d02098c1358c2518464bb477f4025800a2dd40cc8c11032a2f7c0d6807102ee000428b800b1866038c0f386d70e7e0094617805b07ee34cc008842505360acc612402592fe00145ba8199182206545ef81ad0002145c00581771866038c0f386d70e7e019400882b301e100461dc83db01e61082002c00102ee145c0028c2d00222cdc0128c11007630cc069800b178603d434a8c370daa218201dc03b17be00946088011166e0014616800100f20e0461a407980f2034c0bb85170016003c5e186910d2a1a6c36a81e717aa06c461b8c2b081a331c44b8c2318ce309201dc02500fe00042788fa8804b004459b8033000a30b402781770002002c0c88bdf1e0a0094619831d00c20ee41df849f186201f465a90db08da120443e91b0804b034c02a8517001614e46598c371862020c0dc84b1185e09bc3eb840b11850046077803b186600040028c2d004a003c0bb851700160dcc61783f700221df45e54011835e46ec00886ce807700141c28c2c804b0364006c3851865001600280d301aa03bc59b400582ee000428b8005186a00945e5800d071e0df46198c2f07ee021a006c1770a2e002c59b8de718661514608800d237500960028c35000205dc28b800b001e11d461b877d166e379c6198545182206cc0f3800d8da61a4c5e1400582ee003c0028bcb001a009401acbdf091600ec0008517001601846f38a1117860ee46198c310d2a102436a9141182214e48868f05196a1202006c00517960cac0bb80010a2e002c0078191182200346178035078e0f0c6198c310efa2cdc8ee8bc3186e1a3c34a852f0e3a1b540f385cb015e0d7201ac03b0016003c03080258efa2cda006c191182200145e5803b02ee000428b800b001a0ee4042869f0daa079c0d980ec801b0644608803b02ee000428b800b001a021434c869f0e261b540f380af036630dc7628133186100361e383c3186600946184005800200ec0bb800b001a1c8c34f8005175e02146178c3307720f0c6188cb5095a00945ef81b51b6d00960bb8ec5032230dc60891dd028900360bb80010a2e002c66a86d5025a46ec5ef819118210016187803b0a2e002c6148c5306b2309c6198c37015e1014618853918763044368824f23b2257c61240018016003c0008005185a00340128177006a0ee41eb8b750076018459b83790efa30bc5e580a3010a1a7434c86b3080604b44688c3681470004005802502ee00d41dc800d07ae2dd40028c2d0076018459b8379185e003c3be8bcb014603546e48c110e46064466a80dc80c32f0c0698de2806b00040a0800c804b0034000800f004a0f5c8d34025801e05645ba8001001a10240028c2d001e00942d48377185e0c3c21b804d00162f0c348869b01a60014616803b00c2042457d83b916e60214776824f05de15c42f68f411846094411886e50f5100965ba8025003200a4005800500020034204800f086e0ee45b9824f1bbe086a012c0611ce100360308025020a39c40028c2d001e00943be8b37006e30c40058177001a2dd45e180d30786378a006c025001a30d423a8c37186200041ba8c2f07fa0e3461c800f0efa2cdc0028c2d0016067c0cc819518222f7c26580db09620d7c2d9892e801b00d45ba8061004a03ac006800f004a1df4002848b073600d45ba8b37185a05dc0cc8c1123ba03b623f8c3681d7011c65e4035801e0184012877d000a2cdc6168c31001628440bb924e801b003c012877d166e)) (q (ReplayFast.packedGroup 6 0x48a4106928c81c3131464340dd8922394206bc56122f2083c10b9137076a00ba06ac2f30d19034e21d8584816710cc68940b18caa0ebc2f98f1d17b2132404983cf1f5e091c8bb40a385e63422046c5e50bd2178c33280a3103e49ac93889e10922190c74487930f3a1d043a88711254a34046bd8d091ada208468282f1136e254c16e82df011a0574124814f13d610ac70890091e5502be1a4931b1d2d028e2f385e50cca028c3218e890f3a1c4452782a71a1235b41788e1d1439028e05180af0c86034c05880b321d5034e2f280af0c863a243ce87110f321b9c2de89250cca296c15391931dcd02ce2f2888b01620ce493340b18bca199452d8d7b05723e8a057c0a3015e198c72587930e821d44056879d0e2202cc069832b08ba044405840d3818a02c640081d50161031615c90ea81671e4c3a084f70cc602cc088845908ba10e419590e91bfa0eac05ec2b924cd02ce3c98741012e198c7598f2d09ee37b41d688b11c8d02b621d87de8147020c05180af1c961e643ce86e70e2202b432185e50166265c53281db016102ce2f286650c9e3e144b985bd1af60a9c90e40b18bca19947738a64815b1794725879d0e2224442f28665054e34246b680ac815f179433284910c863a24488879d054e1c446b68303015b22b448140a38bca1994492898d0c863a243ce87112612296a041c74f0c9218d433f40798b8232c2033c09104d901862778e5c80b72d2c1148c4c80a7084c15d8053041a3cf415d820d04263204695856d051d015e2e1905880a739ec74140338066296201ac7d9169500ce55c803313be00ec1648215156a08344438109006a099c591826104ca012c17282ed144e262c16e8fe922da40146f58ec7063a344c5838a8280970a9c2dc85e521ea1b8c38482311ac2342201acab90066277c02585b90069012e153803b00960b2401d804f8b86312a025cab71572296401989df0f720bc41798e1d144d011617992d080772aec52c803313be00d409b804b144e01148fc81091ee600cc4ef85eb15060b5c01d898a8097011401989df0bea04dc4438109048638741788d5f1ee64b443ce85fd0e22482c2ee8303156a0a542f592131506023c98a40458066277c17682e51316289c74f8e1d008317f417892d0806b085455a403394b200cc513803515720424013c2c9004d00d601a85e9157100ee0ed8922806b2aec09b82eb02123dca019c2eb02122ae42f48033260a2aea019cab90546093c08482c9055a2bf47ba402785460bac12782ad15fa0d4a012c6ef0bca0bac8be8f1f04be460c0718183010d00462f687930f321e743b686ef079a1b9c3888eeb04be08d46b7803703060182007c419081e0e52006c02300523e9a005c5b3158d001e05e81cd22c200ba002d1591aaa36c2000c2bb000200140038c2d001a2f2c082800b186606dc74d8041166e004495c8b748017001c000800b1d3600345e58007185a009461a800500822cdc01380351821002e0078005000210bc8d38b750d2a1b540068bcb004a145c0058033182245045ef800d179600048eb80051bfe09247f44033838614e42a08549220100360068c2f000a002c019810717be050c01d8c3306ee34bc025403b82862cdc019810717be001c616800b1a5e35f2019c03317be00ec0dd8c11000e30b40128c35000a000428b800b001e009c34a86d522822dd403b80471ffe469c09480c524a900ee0198bdf0016003c0968cd50d2a056401ac007185a0014000800b001e35f45e18c3316ea15247ff8c97234d00ce0038025000a00cc89587c11ce100ce0198025186a00346178007185a00140008517001630442a68379166e009c34a874b092a113c7384033800e009400280011946195c7384027806e4562006c001001a001c74d400d800a00345ba804702f600940958027001e00140068b751ffe17ec1ab8007185a000400584870a12143c62b852f17be04bc619400d804a0d5c00280010a2e002c0068c3300662f2c24385090a1e14e48d68c11006a2f7a019c0270002001c03f84ef006617cc1f74027804e30c40078005234e2dd4005808302b1009e0078005234e2dd40068c3306ae000428b800b00662f2c01392ed0a72304401a911917bd00d68f29140806700346198025186a001c61680050002002c0208b3717861a3c38e8c53186e14e40e88bcf1822011401a4027801e00148d38b75001a30cc0038c2d0002145c0058dc90e461c9466a875f0d2e04b45e18bdf166e041c7b68391186e06f428384ad1bbe4c2c0b9400d800e30b400280010a2e0fdc0db80d90eb9001e002800b000e30bc0138c3320a22dd40198c3101ce009c0064033804e30cc1c28b3706320f5403e800520a22dd4027800b17861a3c34a86b10e9600cc2278355111e0414083819c8067009461a80010a2e002c24a4027800e30bc002800b001e009c39d869302a630c40198b7517860562019c3db234d009e0038c2f004e00cc01283f7083a013c000851702862cdc06f842107720d542c1839c8067001492d4027985e00941fb80050002145c0078027063203146188e0b16ea036407b402788be113c6178025186a0fdc0008517001612543a387490e3a1cec6138c31090214242098edd1d9a0ee45ba80d90841001e4bf800706da30ca003c00716ea00cc01d80010a2e002c5e186970e7e) (ReplayFast.packedGroup 6 0x299c67e84fd14ba244c238847b091e31d2157c23b13f6087c56842ab8bee38ba14bc4eb21fe4c4a148c1370c860a442f68ea51d69070e0e1803885231924148824f0ae20aac175867f055e25c414b8c1912b625ac3db8edf12dd0abe15582eb121a04dc2f68c9f0aae41bc2f6813705560bac486857105ce327c2ab8651049e190c1578fd123c6282c32585f301a50abe324813705560bac48686510f261db433f8eeb18be49141578a5f1eb22922157c7730f6e292a155c13702120a762f68f72852305dc17785ed026e3cfc6af81090bda1e4c3ce876d0e2215d42ab81f3202e298a0f9c1f31add0a0e14185eb026e0a4414e82ef24ed0a761488283026e0a5c4b882eb053e054c1e68792852f17ac09b84db0ee64bfc60c895b05d6190c0a98f310a2618c4814896e85230a0c09b85eb052e254432184db0ee63cc41488d64852f04dc2f584e325fe46d432187731e620a4660c85571d690a0e1dc89671fca0a0c4a989c7264e4ca41dc863d06161c24938877a850717bc1dc8fe512ce4c1213dc79302a509e609284f520be30fc138c67f1cd909be5eb8e7c84d300b42fa856f048203da130d113005d082603e931881ef176c86b85de804717d421e82130c763b942b785610ada03dc61f8023041204d42cc80071df6098416382690bba446c72442698526349c0b58faa84c3081c14885dc81ef10f431d82130bea03da011c43d0c7615b410982610046126c2364261887a18ec10985f502f1082629f929d201d03de08f8178818709a42cc8449026a42e40e6826f01ee126c6cc82091d7e104c20d817104c217ec70e80c30bb9082600c820904de11246dd4209826a008c1348599089242e40e68271019e03dc24f826f0936366425185fb041212ec6d5427181ee127c137849b1b320e0409a82690b32112485c802304c217ec04780b9039a3bec969426184de3562104c2f9050503de09a844904d2166485c81cd01ee30fc363903c81ef04d422486ab04d2166413780190052008c6958d3d06da098413890b9039a36646dd8209236e03da104d02d09f62c3413c820905e22f5c5aa927c84f317cc0e680fb019e09e411e82c704da0a441ed85dc84f3401466388bd2402130c2ee40f78be603dc0fa8cc50bae366a138c373071234f2137c019004600a42c08d2a84d3112409a82b91a6e439c8af8e5884cf0d3c0d6c36b0b82157c0d68e6884cb15642d78e7284c30d9c6a8400f801e407a129d187090d09461988f9f0369091e9169228848b2bf4657421785da36cc410420f841e236447481e111dd083e937921b129107fe747846a83e70bac2f686ef22aa43d207bc0f703262e320f8c1f1094600420f8c1f1004a00440f988db09ba23e48ea81e1206a241c773870903f2240c2e2801083f318fc6d441f383f207cc0f8801111f247dc67e82c90212241c02585c5120507e60f8802500221f2c10a890303e6170c48289070f7e3e5427d84fd11fe320c39441f3a06a00420f8d32d002102be24d8b50815b13b482984648023004448185610f962c42008c90903e2357c3c9876d03e60044370843d065615dc2ab863a802307e40f9801111ce025c47e890903e2357c3c987510e821db43e580af11fe134c0568bc7243e241c19585e50af5004648481f11abe004447c41f983e624240f88d5f0f2623ec0fb8fd911f907de2f5876d1aed07ce48481f11abe1e4c3b687cb11b607cc47d85eb18e2239c39a820d04263cf448241f3a3aa242446d81f10c8607cc6b28e0f09ae009431a88fe83e7179448341f18b6e241a0c4c2a7031107ae30f863680230bac00840538592014a0f4ca5f0bca16e42fa8517021219247b9867f1abe1e6c3b381e90e9a32ac76c8a4914ae107c27e890d0a4907a66af87911912190c2f281e7930632820f2d17f1dc5072610c8564838713d40b286211cbe409a0ded0ef246906ee21e8ccb21b906e616e82df0576080c103816b009a3e0a06bce8d01ad03de0e080f6801b006400641b7822a33da0dac4df08b506be27a92ee82ff0bac0bf41ad8ad616920d5c4d321c1067e306916a833b21d4084419b8bea1faa0c4c5e71a21060e176818882ff17a4718417d981e4b0a0bdc56d06c105e62b385c882e7434c85f405785820b0c1008057133905b68458ba282d30bcc0b441598df648620a9c1371abd052e6ca92691b750516222915e82870a5490941418c4a3b6a09ed0051c3904ee2fe8f5282731d043a880ac8267316c0124131867a3a8a097ca9b25d104b617286690e0618bc16a8e330a0607fc11c412b875e17cc8f584e9240a32b42cb8341099904a609f82bf169d040e5e98b4102762ef2080c63705d63d7c3844057a0da42ea012ca0d00ae28f409b8d5f0f261e743778711004a28dc10a89b51fa20a7c6b781011ee6097c08481830396258a080c5e9147500960128a3a80231e4c14f80111d31009602b8a3d026e357c3ce87110f321a2437387930c8620e4153805d0bca19fc42980f90bfa180c51c8567120220844b18d711c3608d4012821d065601944da85a30bea3494978914722ca381202bc2c901e6015c51b82c914764acc51c40fd8efe0aac81040f98bfe16c480540d985e629fa043c0d9010d03de0c98eba81eb0a9c8a740f38b8a488a078c921163e2392077c9bd05e62732076c2451fd103ae70a8b4281cf))) (q (q (ReplayFast.packedGroup 6 0x1cc00487c50a3e146c5f18bdb17da03a43298bb717e22f9c30c80a48143427c001807100e6172c8548bdb0012147c6458bea801301c4037807310aa009440d8e330dfe1bcc0bf88b280070334001815b16ca01bc03a80731702029c0048b931b7a331a004c07502b601bc0018009025a2e72004c0cd01d6029c001815b16ca05d4054807500de36245c980090946121a004c07500de2d940ba8b5700e62e0480f80a1015601d403785890b3e00245bb412d815204b2066c0eb014e000c0ad80a900de01d40398b81019a2d940658d1d021a3eac5c981630ba618ea0b1c07500de058a0adc0a9014e03ac0ad80cd0196105417e819707520aba0adc0a9014e03ac001815b0326427c0e081d11d5e1af40e641d1855e427a0e6cd1d0056041c65d8801076d07061438d9a8327000c84f80a7032635d46cd4193800602a40c9415b814e17540ad8e49032e3cec8b141978152000c038806f16d6065c5b7415b8baa000c0369215039a13dc79c815b016a069a0adcf39242a000c03681c102b63cbc026802e839b03ac8b340a981d6000c05480cb039a071c0e88b651c72128c8f440a981d6029c00191c316ca347426080290c7614540378075019a106c20b8567015206020cbc67316c1029e053902c832701bc0398b87170a19cc5bf4163973a04b63398b9a81532e5c1138b76814f000c037807304860ae45be40a590c60bcc41f40038006025c12780a1014a029c054807100ea01cc07581630326065c42a8873112a00942f384d51c6604b438086271c3d065e038807500de01cc07f872d05c1064e0018e5e82c722cc72f830081d701b4816811b0e51000e0cb866b01d6000c0af8163011602440bc85d90bbe09046d39312800703ac0c98195012e093c0bb807100ea01bc03982d102ea000c07f872d06020b86721884510620b84437430180e201d40398863107e227c170ccf11c6503fe03880730df203fc4278e33106d03fe677807100ea396a001c0a10006029405380a900e201d442a88731166225401285e709aa04b43208af915e603fc57842d181d6065c335809102c20ac60bc917881d7065c77d866b0122025c0758c83076605e48cd40eb812e03ac77d82af82ea32d4244916701963cea075c08b012201b40ae816101d618046dc8e1c843f36d41cb4197832e39b2002cf0f205a2bdc2f9867d095613c42bf812115ee145c0bb82af043e06442a7855522d20012157d1a91c05087e038806f00e62d6c2e78b64800b000c053807500de2e645b880051609073e0c0807100de01cc5ad8b65051217545ac8b6f0b2216345b1837716d906f60bf90711e3d050e19888c4820b085446241038aa622042f580d7118903b6081823b205a013416490d301da083485d82c50582073c082802f1d8e0c841a1866b0cda050c33e84471faa087c171819504da2c8c0de421f9faa098c16d81a51d9e06f628a8f928287040c11d80ed0046083481682c92176493c16240ed8286040c11d902d009a086c10280ed1e820d0c33592608287040c11d82c921a606f2081c10305660c02081c1370286040c321864d0f22322410f898319421794552421f826e040c321821f061a3cc210fc103043e050c109820d026e434c0118d2b0aae3cc448e8a908207087c0a18215020604dc1584143843e085408181530f3a1c440a1893b134a20841538ae68287054c3ce87110f22322432185fb020604dc8698243130638747db8fe905e24b442fe85dd19420ea433280cf0606023c0a1421f862a2ea410f813702a61e4c3c8876d19120abc170831905a22b0a18cc793012e134c09c9125092225042f2921f062f0cac02f42af975208541278649055e24ec55e84d3092204e218ac213042a093c32490d3062a0abc0118abd0f6e2b74278820d050a4ada18ac13702a61e44644821f0426434c011830f15222a1c3db8a9909e2083414283cf0bc10c3e32189831e610c06180830f09d614340b282f121921972187c3010c86040c09b830f13f611148378dbb0aae01440248f311d66275a187c1530f3a1c44187893b1f862692187c643026e17b4650830d8aae41ba180c30d0206054c18081370c920c3c4798dcd13c61edc24889f5093e171c1568a01054e3192188c1e318050c3e08181530f2a1e743888301061a0c3c3c9876d026e0bac1488e990bda134c26b8e3f0f321a2437387930dde1db44938ac30dd20a7c7758eab18fe156c1e28234861f18f44fd893b053e35bc31b82eb1042075417889a517a22af457384d323810c36081815306021e5431e830d13f62a7c17590e4861b040c0a987930eda04dc186830f1c7e3f64148828313ad0c3e7ed917d13ae07dc4f1430d8bd617b44eb43018f3a1c443c986ef13da2b4414f82eb0c6e17b441142e195ae0b462f289830ae90ac64d28a9f224e0bb47b985e715cd040e08190d3042a08341098a751a56155c15882c9047604dc3218ca10bca29ea158c1030426434c1068d2b0c7242ec873853e82070ac45378103265a08ea081c2b114de272432481370c86054c3c987990eda1b9c1598a750bda3bac650832b0aae29ec2e382ad0542312c74d8235057229740328913177a115408190af18c90ace86990de856327248698517056208ec14890df14e90ac686982c9037a40b40268dbb088a40b40268f41059236541628dbb1b5a) (ReplayFast.packedGroup 6 0xb0202bc00905da00e4002800300da01c4037807300ae0a8c0bf82ad0de61c3418182f105922fd416182c11bfe06e47cc405780120bb4002800300de01cc14f82550dea1b2c99691ec8013018400187f500721fc414f80570ff21904002807500e60b2440282ad0012311c61e81090b9e3972030c0030fea015c3fc864100721fc4267806081430b2489f40618012201202bc003100a000c02b87fd0fea00e43f8829f05d601bc039817f0de61c347e787c280af001433e84a71a1500e6053803900ae018405080230065028644a885505da01c403a806f08761ae40ed87da80c3085402b80390142226401c884f05da17d4002867d1cda0184276886f01d2220a050c0050cfa015c053807100ea01bc05080cd05da035c73684ed111210ec35c81db0fc1035e17684d700e201bc07481050d9a062c73681db09da1f42066c07100ea01bc42c80d70bd6384419880cd0ea9028605084d700e201bc17680ff0eb21b340c581db0bea001403087ce81ff01c403a8e110bea001433e8e6d00c213b443640d78046212202bc03900061fec02b807100ea384401187f8814f00e4001807100ea035c3fd8e5b00af1d6438180a700720014001805681af00e4002800301ae0ba41768057105d035e26e803900e201d403780d7109e396c3ac86cd031607743e640d7807200140018e170d8603fc02bc21505924c2a01cc005000601b401c80570fea137443180d709d2154c1d7882f05d211146ce8e4716a62fa427d80290032212431d8f3d0c8215840c088590bfe191c2f28d8c81af015c431803900061fd44228e190bce1cc439687330ede322437c812d105e035c4c18e7f10b104b626e807100e60ba416c86290f5503a603a806f0bd60cc46c580cd8e664bf202bc03900e201cc02b82ed09ba385c36186cd0df238cc06680e910fe041441f80d7117d041631f92a28207090c2fa8e5f1c3a12f41788e950bb903a6066807100e600e402b8e170d861be47198553107d033603880730072015c70b86c30df238cc36487330d9a1374176800300ea01bc72180ab019a154c41d85610ac6066a066c83101ae21da055c63f1ee1015e01c800300ea01bc02b85530fee2014721872d191238741788f77028a060202bc03900061fcc05386fb0e1234b40f187c2807317d400280390156215201cc5f5000a000c02b855301ae02ac43988ab0bd61ff417684e30c7e01c403a806f0f5619a439986cd07a606341958331022200e401940578bea001402b80ab0049015e02b807100e638cc37d8709244d02ae33e914a80af17d40028057229622ca053c00300e201cc3f98e330fe902860028845264a215202bc67d11650016001880700ae001426e84e3116e18d4440400590d22354001880705da01c40378073014220ac0bf86f50d960012050c05711aa21a4001880705da02ac05381031082028437d8709014502ae31f8104814f21a4001880705da30544348003100e0bb4038806f0009015e001880710d201c403788a309ae0bb400288d510d201c403a806f00e61b2436186f319de05fc70880a7105500160c581db0fd9000e00180ab114600143768cef00ea01c4708889319f6015a055c0050de61c3437686f9000621a4055882b05d601c40398e33108223541518fb90a19001600180ab105621a40378073000902ae066889d0006228c05587550e66000c074888109aa01d403788d50bce0f4c19581ff042a050c44940e9819a000c02b8869042a231407488a301561d4c3aa876f0d1223542f28e2320aa03ae45a818081d3025c036816519da38e45b2909f03da0e9c77440cd800621a4036807500de210405087010eae02ac45182f3019a220404b83af075a2e4c6c48b64819b000c43480a10df20b9401188930c82137c90388d48157000c03880751c22029e0118892814321a403880731c65015e0018057105622dc434806d00e201cc3f681e30142228c0528841167a38ca052c4eb02ca06141098285047e34fc1308ec71fa9028600188b710d21fb402b882b00e201d472d84fd0ea21d8c13c8eef11250026175806f00e6002202bc00310d20bac45b806f00e61fb414f8fcf0e121bbc002c17f11a9000e0028002801317a4826400381d6000c0378073205a0b24090805705f600241718c5716f90026164902d0242015c038807505b602845fe40038592000c038807500de2e3c0528bfc800700240018efb014301b4038806f205a046c1648b5f1d8e223c67f400980063bec038807305922f92001c00300120284052c19520590286037807305922df2001c0090006175c71280c91e7618ea004c0a10baa0284001807100de173c2eb80a516d630340048c8b180e1f145fc8617014d029605080030512029405582811be102ae0558c8b00e201bc5ac8b6d04562d72055c0031916170c0e740a58142175c2e7800300e201bc0528b671816002405387c517ee185460480ab17ba03a40cc90a90dbe2eb4329923f1802301422a877905462122055c0710a3a301432c8bfe8013000c00440a58142175c0018009014a029e1a28300814b147c20f80a7014a211427e80a99dfa213a053c8111dfa13f440a40a580de01cc0de40a1814201cc0388bf3213e000c64582ad17d62f8c30b8829053e218a050c07100e62fbc84f8003082a17440508c8b17d619ac84f806d00e2)) (q (ReplayFast.packedGroup 6 0x297442590ee82ff297c2ff819514b608544e0817f14c2065452d858914be17c42b08d230b6640cc3c08c891eee0bc40c9417f82a61e643448a5f026e05fc81989c082ff05fc0cac1951a52297a0cac2f114be06345308595043a064e16482c0831b17946ad418189fa440a0bfc21514b505d61338ea282db3f4c1824003800634ca0b1c0030d59004e001801282b7000c6c3414580061da20a1c0031a8d04e6955863722e904b610c82110afa3a34695412b8bca18fc1538216823f083c14888e0820b10f46dd4101842639a207fc4db083e17a41758e750f5617f4379816c81e3447411d40eb888e0d8c7c940e994e229a206bc0b901762c0a066c5611bbe1d941a59081193502be2d9903281532b443458ac8814f0a8415389c280df31241bd8c4480b3171c2c18396804f4cb40848a57004e28940798ab1155a18fc2f280f4804f295c996810900a627740138ab0807305842cc40159d1a3292004c00903e2245c94082f30072016449589451a121c4400a89310c6a01ba00ac00903e2245c1799281128a342438480591256005426981f9042a24fa041c2a5056a08e2037c9210bce01d202cc023002900e600a8023125624e448b800903e200e44728ba7126219041798fbb002a251433f85e70e9e248201cc64100de00542fa8917001207c44a28e2f01ea179c4904015802a24ac320891711ee00240f882f31632016400a892b00de134c31a8930802b016448b800903e223dc442870905e600e44728015127e18fc2f681eb10ba2d3411d8931046e159c8bb401580b213cc01c87ef0bee0d4410c8211002a0f9c08f820880b3245c00481f111ee22143888709053e0bcc94089210bde016449f8075125600e447280f109c633ac0808625045d01d63208dc680b3248448b800903e223dc44287090ae245f402c84df125501ce175826480b324fc01c88e500b223da038c2a11ed2399a037d29b00720422004c07100e617cc037893f11ee251415085b90bca18fc48b82eb00120d4c3ba878b099e3bac82a8c7f0ce20cac2fe841d07e20124931407380de24fc47b8945054218fc4908c9911ca00e4495891709be01ca038c06f1c3a17d4178820d0426373c93e406f80de17c4841894500e208ec94482a10b6618743c08c891c760bc416e82370f061bbc3bf891680e70bac1a94071928a17a4037c21511ed01b62dc833100be1e0c0c44055827212743b18e3c807304943f7894500da072c49f863f093600e471488f7250e4b94846891700aa0d4a036c1250fde41f42f98e931c5d016649093011289015617589168073084c10680ae801317b4175829f0e221bdc442830304ae20f40f8400580b201541194003800609ec004800500da1bbc041400580e201b401c872f0dde0014001864900ea01bc039817f0cfe206c6ea8e43102101c603680390f3a1c443778cfb00e1020e002806f00e640dc4144071800a01bc03980710f1242d44144071800a01bc039817f0fe2209c3e3406d804600e2030c5f307520d942ec40398006001403680610f22322405386fb00e201cc3218e33106a387412182f100722242036c7911912018405387510df601c403a8e11015203340418899000a000c036807100e6083410985bb1c6620dc70e824305e2397c220802f02c21f543fd84912285020e0418002819b1bec002800300e201cc3218e331062090c70e82f1007221fa054c215014f1d44036807100ea029c2b080a91c220334408881509d23a048bb828d1c4a442c0958f90819b1bbc002806f00e640da054c6ef000a01bc03990371025029e377800500de029c0548eab102502a605386ef000a01bc755807500e21d4470886fb000a01cc40888151c66202c88588290fe217947a740a78dde00140378073103a05fc45f40618f22322405380cd01ae1bbc054881d00ea01c43a88e110dde02a440a83b90df600140398e33101601843f88f4f0bce20a2030c06d00c1035e03886fb000a000c03982150c8638cc41d82431c3a0bc401c88be819b1bbc44480a9042a204a054c00500de01cc175825c814f000c09b872f014e17ac3ce87110df60014036807100e638cc41a80a9019a3dcc27187f924fe059459682e3049602d2066c00505d60bb4409889d0ff102a600181370bd61e446448795000a18f444190f305d60c3c409400d82ea003412940a780ea01bc2f58d5c80c34bcc02bd27f111d00e633b8f770bfa447c0c04005800601bc0398863000a20342f482a102a61e4c3778258800b218c00180090f2232240028e1d05e24b447bb80ea800b0014417400982a6000a002c003026e218c036807100ea01cc10a88590c86054c2f287930df61d4400282d90cce08341098ca10aae18c425c8d43109d00164318003042a21642f28643026e18cc650400380ae218c02b800310920014004865b10b1002602b800900c21bdc3c586f10ede00e440685e905de16e4055857520ae4c0426b85570bfa02a4422406180ae002401c880d05de01bc03985e90542096a001c0570f9a002401c880d05de0014001807100ea01bc2708115031a1b0c6778e11109e12840fa885503ba123c2518863055a0a8460d40578072015c00282c900c237ec40d40618072015c00282c90f8e00240ed82ed00da01c403a80731c2e1b0c3658cef0df21c3c72d8e33060a205440582f10372) (ReplayFast.packedGroup 6 0x3360ad8a3514d627c456d82a305ce024c8d180cd047617fc3238090819b15842f881310b8203dc11b80cc81ff29ac56785f115b627c40498a9500ba03fc33f864106462aca0adc5610be2024c45280f10496056c0988ea3069e2e0a0adcadb047627c4049805d03962acc840864120ea3982078c5610be2370c5d180f7026236e416e409395b601740498ad5042a27c42f485f7114a15847cd83470eca08ec21881bb0b520a842ff861d0f161c440608a351ada29aa060d005217d024e02e80f1146a03043358093037610c40ad8172837710a4584415b81e228d4060866b00ba024c21888a52009024e2f280930eda0cac83c857a81e3024c3b685e501e227c402e9079018b025c2f985750af6155c195819b018903c62f980930dde1db42f2805d05ce32ac83c82a11dd6097c195807f03f619fa049d0790f06179402e809301e217ec77c841d0c3603a411e80c5818a1fa2078c9f101261e0c2f2857100ba13dc81982a10c4610742f980e91a9633fc1f84093812628d4195815b046e03c44f882e71dd6413c28841b5a2be429c08681a681e3056c02e82410f0603c45ec85d7114a0144695415b8f06179402e815b13e2025c2fd826d052a03a430e415b8f0617cc074905681e30cac2f2841d1966186c59785fd1cc608ea074c5fd0bfe03c2049c0c10cd601743c185e509ee03a400d80191ef643fc0498fa500a2107460f815d07de186c5df85fd0bfe092407840e9818219ac02e87830ae203a44f88f4105c605842c7925e81d3030433585e500ba025c1219213052a187472f85fd262d030662f805c8147053c0c140a1866215e40da405d80ba028c0f382c9014212a40608d0b0cda06ec0c3405d80ba17ec05182c9248603a40118c9081532b443dc82f105e60b0485d8a3080bb028c0f3805d02b6265c5478a6515a60a9c0f4858920ca02a42458b0083d32b4c2f38a65054e2b4401185b30bfe009c7e6861c82b7028c02e80e903d225f4164802303d62b5c2d7815a83d718fc025906314cd07a699680a282b72a4c56b876b156103a691280a3814629ac05181e715aa18fc4cd805d01d227c42f6829f239e2a546e691d302b6326c17982371b5a28d2074c0a30012008c051899b03ce2b548e9812b15b5029e05380e883cf0854051805d01e627c44cd8adb002a0a848e98ab30c82398411d8f9b19322a520c9c09f15dd03ee51889eb110a2992051c0fb0326028c02e81e713de17cc73c93050bda437c56941e7832617cc73c80fb0146190c02e8d630bca17a486f89ea8133093404c918a81f7064c05180fb02a61e740f387111b9a3fac44291748327028c07d86430326492489089611d121e7438888852211064e0c9805d2609064e051805d0317198c321818b213217a44e8418b8aa227ba051c0a3032617940a9879d0e2203ec519818b1332471449740a381f6017498280a300463faa051c05d260a064c0e880a300464932051c1530f3a1c440c680a314cd0746109820d1de1064e10a899701f628c40a9879d0e2229948e2892c8317179453440fb8c86017486981930ae204dc0a987910f3a322438881d10bea3874121898305e20bec17c92d10cba337c2fe84fb194217742f281e903ea062c57a83a9019e03ec14a830314d107a6869886714d247cc0ea92b083a3064c0a987930dde15c402e8dad046e074433181e704ae0a8407441e7a492373495541d18326054c3c9805d03f23a644f741938326190c159899714ca3a24153879d125a1c44410419395a6158410a863d13de26645348a71239e2a4c0c98d5f0f3a1c44410892e80bb074402e82ed14ca079c0f5805d05da29aa0f3c153026e017417682ef03d219944e187911912190c0f3405d92de07ac4cd81d1132e054c3cc868903d20bac4a7899900ba06342fe8b4301d907ae16481d1261607a68c881e905d2282a0f4d19112dd074610a81d1042a0bbc17689c283a3253c175896e839f0454560418b8316084c86985e31c3a090c72f82f10cba4b4427d85fd0bba18040b58cb51f15062e2f585ed0cc6190c0a9879d0e221e6c3b387930d8a04dc8f3894b101e494c0f08e3706160bdc17a82f1054a0b7416f8f41029e00c40c588eb0f4a124c67183f91c89073695a898083830a0c8dc41bd8ade00a41258ce122ee3eca0dcc5b1238d066e11e90c11b350156247805483330b948a9405589fa01520adc63f0bda3f72048c2a321d9022e04580911c3a401472f921702c20f3a072c27301ca056a03ec24b0432373a03dc07b00fa37820cbc05309a6270a0cac4d70ef5064e2d4876482ff47bc520416f863a4b3a029c04f042a296c0b7817f0066014c53081e9009d05be52f80951492179c0298a6102a61e4c3b68137009e212c4b68fbd240615d45048557042608346a1816e82ff13c452f80951492179c0298a6102a61e64344813702fe297424f836b133e064c30d8f79083a13ec2a681ef0b3a087a0c9c17f14ba0dac0278095109617f40c9800d0ace17d41348d250bb216747348d4922c9064e027817f116a297204ac05314c2013c0bf8a5d1096085452d81e90066083404a8f3c80a7013c0bf8a5d0d16014a027c1950326296c4e0817f14ba297c15682a10b720b2402741958326296c52f89c10bd205fc52e8a6102a604dc3cc8689054240cc32185fd19423ac46b8419382fe)))) (q (q (q (ReplayFast.packedGroup 6 0x41653c810515c227fc1658bc5029633ec8fe8e0115d5052e5708aa309aa137c0138ac1093238a2082c14313fd0156570814b00aa2a8c13c810923fa2b0401c8a4315c234b40cc87090e1e1d443b38105004e48ec21d84b3077a14a2082c279088a24fc5608ae1118e3bbc27d8c83042614fa02ac2790072290c5708105127e34b402a87090e0e009c37d8c8902b500e601c821715c2231c0f5817d15c207ac01c821703c62a8c90484db0296083e1828d3521b21c1a0f1cae103d600e410b85f32216009c7f981e3060a1c243838751191219ec33c85fd0c5a3ed488a84b283c7052c570417d913a397c0458027029e484c1078d0c807324fc17589ff04f20b94521821315c207ac3338217118e078c0be86eb1f6a00e41068d2a842f0bc45e282df029e14340138ae1127e078c7ec8ac102fa197a107c7090e0e1d446448c94841307fc0b088c70486110463541ff83fe19ac00f81ff0cd642240138aa309aa3ec45758a7902ba05840a781f109e227fc70082a305d60bc43bd87090f063c7c0ea92370b9a3ad431d8ac108de424c20e900283ff422401382091c9e07fa104caeb14f22a8c844802709aa3ec40f8814f02c2057467d8ac10876082425a8e110742019c4ff82eb1c020a8c17886731cea48dc1df82371ec9019e0b08243056245e42ee80670ace32da104ca791546009c26a88c70eae1eb417589ff042609a495b41ff95d629e455184d503e2380472f89fe83e333ec8fe41e7824a41fc636928683b327fc0ec81e7135220640eecac1022a0774177851702fa13648fe81b703e219a401384fb0d9a3f1c72a41d995d6482456089ff03b22a8a0f8c2ef1d3907ae28b84fb096e48ea0f4c43b09b20f020f3c5171582079c7568aa283cf206457589ff03b3107c45c8a7880ab145c0848ac1036e01544d441af9ada0a9c575418b95d60b9438387111912428411d85671bf20ebc5518fb100ea405c560416f804e29e417989a900462b040b78d0702e7076c49f416f822a24fa0a5c1e3127d003653c82f30596127c006836b04761ee4575414394f20bcc1758517053e18dc38487071912050c551814b24da40043bd89a91fb204220adc4451c1a391c0a784fb23bd052e53c82f30c4a47f433c843d09f6391c91d41438e0e322438486fb0e2229e417982eb0a2e17bc26d80750ef62b0431286290cf20b5427d8e35247504f61968012823718fc8df410583c6002207ecdcd021103ee31c8d2a81ef17d48698e1d048604f445e9274800f00a47c6903d000e330a079cca500460412075c20301ed03162748026817f3cac01340bd853e0a9c4ec40a9995a1182053c5e525bd024e7f08dba80bb0bc40dc404b8f922e92013c0270126128c025906514cd012e02e8093004e012c5328a691e8a270c83084fb01d6214410680b52059012e0798092804f024c013805d205a046c0258ad311424352025c0930592484404982c9004e012c2e18ad101521ee410082f10581012e9118092804f024c02e804b014e40b4109811b004e228451980bd048617d40bc92c6804f024c02e8cfd004e012c0538213059203f40628143205a046c08880bf0a7e10e42dc8250818b0174049902d059221c45498a19017a4acc70e8e9f048617d47638a9105f218346e840a780ba024c2b88cfd205a0b2409080c5055a029c6ca814b1bf60b04832810905e2091417589ef0f7227b2025c09300ba0bcc172804b19fa0b2406282ad014e37ec08482448097017404980fb0592009c07e804b1bf60422025c093028640b408882c905ca18fc5d087a90ee21d0c050804b1525050e2b885e5231103f627b85fb012e3c3c0b7901124cd03ee09284a9035e110c83f40c58bda17944f740ab85ca0b5a049c09300ba054c09b879d0e2202ac062821514ca2b4c1538d6d146238747698e9e818b02ac05380c50126054c3ce87110f321a243c986ef026e050c07d885121be299207dc0931ada444417582f10316095c11b82dd01f603f451941438156029c062805d0126054c3ce87110be638bc73c9285085e3dec0a182f12532437c07d4143812644445348a6503723e6c53340c593d6205c86f40ab8ae2024c0a987930eda04dc02e80ab0ab2388c6ad8577018a178c8c4832b232a38ba055c05d0126054c3c981370156228456b85670c7603142fa821318da083455881f7152613dc7178097033e05bc58b80ff8336230a062ca690f3a1c443c986ef014e27bc6b685ed22220bac4118a328157024c32181530f321a243c9876d026e179470d85750aae157405580a71f2e188c2fe86030c0a0312066c08704bd031604981530f3a1c443cc86e70f261bbc09b805d02ee001411a823101be087411086db0dba1b6434d81430d1e2ebc6be80c514ce270c2d38259046e2f32062c2f703b102ae04981530f261db409b85e50aea155c02e80bf042603141348d2a8127024c02e80ab1fee33ec84040ab81fe27c40ad8a3505ce033456a8093152a17ac31f8adb20f20a840558ccf1cd61bdc1e3825e82b701740ad8fd91565056e0668ad501fe27c40498a950bd618fc26f8a6b20ea40e201cc56918f200e207fc0ff115a083410980cd15aa2b6c6948ef1047503fe07f81d1047503fe02e8279146a024c54a80cd15aa17ac2d787350ee218fc8408ba114d5033610a805d01fe03343208cfb1565) (ReplayFast.packedGroup 6 0x1c443c88c890f261bec09b8155008a47e477b8d6d05aa38cc203827503ae077c15a8825047103ce09b8093008215c414889c5004a047c8fc409381260a440928109024603cc4a884e31b9a274a079c09305220494084866302a61e54020863d023a009c6e680f28247042426d84d109ba009c0b6811d83860474091929c82db37344a541258126054c3ce87110f361d9c09b85710522010409285eb0bca05b40be928b254a49ac4128fcf092634547228ebd01cb0fe40df80e482fb024c09285e5052227da0b6c1250bca024c14889f7024a15c4935812502da009c86981530f361d9c3c987510e8204dc249817d24a613dc6728c0309fa3e2420e81d519ea0bc419f805282fb124c188416d812604dc02085710c421434950925318e623aa092c13700823dca049c5bb02da198c04981530f261db4092917f02e717cc86980b303760302092c093211205b433181530f261db471f802709a61354092416d808205b42db8e2082db127c04990d30ae23f6484480270082054c06e816f0f261e742f9842f250a45f43888f7b13ca4a647c382f109f605b2092c9cf024a2a220b7d2a500aa014a049c0931d360c748698e9281bb49c498240938126009c0a987930e8201042b8863d02de135c0ca81f91d3249ac06e89e482df024c013804125164c1402a92ab024a4932049d06f1e0a155c0a780930c6a054c3c986c50eda04dc2b885750cc617ac542925311d6073408a8182812710fc27685710125050e19590f31ec2009a099c13725163dca092c1530f3a1c443c986ef00a6463c082c2f121160b72079cddd21e6274a02ac4d326090106020805513720634509405581e601048f1864902a61e4c09b81f71ede1db44ad86650ae242b42ba857b0aae0cac2f9931f23d610c471787b31b6a127c8e6404182a61e4c3a0876d026e03cc33386650ae2434c0208c1911ba07dc02f849123720cac08289750aea155c31881bd0be63cf498f84590092009c08a918b0f6e0152082c6651ab5010608282bb026e054c3c9876d0cca15d42ab906f004e356c076836b0af60cac31890d30ea203cc33386490082010c15e82df05ba053c0ae8249096a0484148867f18be13f401d81f713a5048624f92c8808319946ad80ed06d615c48568d5921a6365485b80412531041615c81210cca15c410d82050402356c16080ed05e23fd4162847d191d03ce2b88dcd01e63f640e040f38c8619942b884a501fe16ec079864d0f820c5c3c940ff894a3a2c05640f38cca15c400d864d0f261db40f28f411b5a256a043c32b0b7615c47b7808724e203cc07f8d6701d503fe02988471d223dcc052843f221103ce7b7829113a626fc4d8851923e614745aa40879ede16ec2b8927101e626fc0438517052103ce05e80eb0d0e114c98340878ae249c42dd8a53137e467c15081530c863dcc30188530f2613840438ea681d702f418140c78bd635da052c4a503cd027e27a8dcd219e2d44016856f01d50156148895080a304cc536403997c22fec1148b28801b29e402a8051135200e400682091cbd003602a803900a226a40528027118e290c5e282e515d634243dc85f50e2208ec2b38cfb03e2003456084d30cd23ec404b8e39033e03fa02ac0511352015401cc051135227fc04f8ae1028600e4521409f813e27fc14f82eb00a226a405284f101e6290c442870910321bbc6ac825f00fe031a079c9ff00a226a407981f1010103ce052802709aa134c5518dcd1581027e4ff829f05d601444d480a5004e04440928009158247f40ec84d308762b8404f88191ca61e8c3d48caf091633bc3a182f103560b7c19581ff085e421a04fc0511352049405280271582134c8fe89ff053e290c5e28819222d02061758819207101460bb80a5004e00240ed8081013e01445218bc5020a073c683409f801202940bb816f1486076c04f408181020024052802715c206dc5608dcd00464822040c00903b6029401384d705da05dc079923b041e2f14040805081e700240ed8177014a231c079810500a2084c1238856820b02940138a43178a3ca468340f38012076c1768ac11e9e1c240c3409f82ee0144109820d15d6231c53c82ed1dce34ac3838567191222b47bb823a8103009c57081b7035d0146079809f13fe2bac150926d13520bbc0138dad09ae08dc7a080811936014478991fc813f2bac4ff926d13520bbc00480f3004e48ac26b8237010237340ee91fd23662b8473085f32526373c11d408193fe2bac150926d13520bbc551809f01024a441568aee81e729e4052c0a5135205cc08280f302fa02944d482ed03161c243628f4f158210fc01189ff16d23d446e68111031e2a8a0c5c0a513520bb40c3cee715d503ce0c382f115c2111405289a902fa0b7416f820b029e00240798f0b23fa126c8e840f3814a26a4463811515823f8c0794187814a4b3496c8ae113520bb418287090d8a05f47dd820f23fa13ec2738b450012053c7fe8111030d0416521810513fe050c0c58ae0820b290c05289a903162b845e48709020a3d3c0d7c02315810416521818b0cfe1d3c7d840a594f2041402a88c7020a02945218a790317062c0d7410583c613ac0828a43030b0594973818483c729e40f18aeb054e442c53c8a43031635b20f1ca7900aa2b844ff86210286290a0bec8190aa63ec20a5d177004d)) (q (ReplayFast.packedGroup 6 0x18ec21c80cb0c8604dc0448109019a4a3c6b2408986d602f42b3906f004e024c00280690c7610e40cf85f300f6054c24f842f2652022433389671efa230c8428d0e811310bc24f84ef20de009c75a863b02a61e74388816f06060c2c17881d50a9a143c23d80cf0446022469540cb8be6159c013858502a501a62b3906f004e3ad431d8439012600147eb8069019649c498280cd02a6001427e8d0f1ef903360498005252a27ca065c56720de032a034c56720de01a4065d14904d201ae1098d2a80d3024c2b38eb520de00147eb9271260a16741b580bd093e40c44b38f7d21a6030c1db88c3018202dc21a81211c56153403580691c0a074c94c40c386d602f405d80cb1b6a048205ec5670c1e08942d340a78446428c243409384323a340d6408780524092042c4e50a12127c737844518b9015e7f28f7280ab269c92b8abe804300141728d6d1ee60a9c5508abe80271234725879b0ece1e4c3a8874123fd001e9798e8d00ad001600380230009001e09b81530f261db402a80c70026015400285f51cf202140038a21031a287c2b392db02a61e4c5038f4f12ba008413481008043001c510818d143e159c31d8005140e4b6c2fa8e7902a61e64344864909d63b6433f8087241e41542fe9215004234fc11e924a810f159c31d8a0702be3cec70285fd20a9021632180050bea054c3c88c890f261d4470e82431cbe0bc40a792d10cba17f427d92150bba0e847088027020605ac1098542802701540a987930eda04dc06380050bea39e402a80070026198c2698027010a294c0c68a510ace4bc2042c0050bea054c3c88c890f261bec3b68137008b05a42ba401382a61e743888793000e18f404282e50ef607e443d8013130a471448f4013800e15c40a98793008a1e74388879119123bdc0028d2d0bfa48540ea84fb0df617d40b482f305ca190c3a0863d052e009c48d843b0c9e12bc24890f1022e044c1978012810b0014529818d14a2020e109926480ab001c05381530f261db409b800500aa084c10685750aae178202ac1d100090106176879d0e221e6c3b3848d03c2149c295830501ca0c2a009c1530f3a1c443c88c891ada011477b82b5054a0a642038505002500de05b80d68023267c0134007800a083400285fb1cf24c442b88649006e171c0a9879d0e221e4c3b68137042603ec017828f026a001c70e824301da397c0b382b905e20be466f8e230e6a058433280c3199a07d4184813f060a2452003c0050bf639e49888037042603ec14782b9000a17ec73c93110c9204dc0a987930eda00dc003806b011e025c109802f026a34ac2ab80fb0ae2171c3ce87110f22322437d824f1136043c0a7813f0aea00442f2891512821f9c0ad8ef7008a35b416a8e330c0e182401385050105001e2fd8e792622084c01781351a56155c07d828f0ae2171c15c85750aee226c2f2832b1d6607ec71781f5000e0c2490081711f16032435e837d044e2caa01bc005042600142fd8e7924c9001601b82910a2e01042dd800502a61e4c3b686ef1dd63aac195807f03f5010601b82910082009c31a80548083015402085711b9a05ba02ac0370522145c002403781260104324863d017a00dc28b81530f261e7458e871100aa03ac6e681090ef62f242f18e2f2515015601b85170b7601042b892a5010e03f47b940378b7601042b88037254a272c4e28f73000a37340c68197133e272201bc037017a16ec0208d5f05e61e743888303010a01540024085854e27da02ac041017a0bcc2dd8d5f0f3a1c441818dcd21c623d4248808500aa035401340bd8b76024c0208571137626dc40489af054e190c6af88531a363dcc3ce86030c0a1c446848ee70a42038c0b180250e7e3614002408780820a444e28153137e2c743c94005806e021404381530f3a1c443cc86890dce1e4c377876d0b7600dc0bb8041000a014c0fb890b137e294c15090570922180c77580cd1c2500162dd8093000a02f40fb8a2a817b288405e8d6c800b024c02080db01d60a8c8108c7f231e3c7c1fd80e3084209fc0d88737000a0512075c9b105e603aa06dc76d0126010431e81f70ef6049477a8c7e810f024c74780a4810b15c493885e3012615c44db92a5008a10bc7bd85fd24c500de07980410ae200dc07f8dcd094a006c7a08205010a036c2f5808681b7054c3c9876d026e18f42bd832b0f82065401340878126178c2f692530bb626c42fe8044810b00dc6e68571010a17ac0e640858c7a010409b81530f2a1e4c3b680371b9a0214049857b0286021c179895c810b2524929896b02863baa01bc1530f261db409b811d023600dc4a4811f1dd6347c7de40378236054c3ce87110126010401b894705e634244ab403782a61e7438887990dce1e4c377876d026e17b477586371eba35bc14f8dc11d5615d41e68257046200dc06d80850aba09dc35082208237054c3ce87110f26048c0f9811d0246054c3ce87110126046c27081259366410c6b6411b8126048c0a987950f2601042b8863d02361dec4dd81530f2232240228ef70bfa13ec42692708247054c3c9809300a6138408f89af2406272a08fc13700820a7208ec11d0126054c3ce87110f26010408f81331fd60bcc09c411fa2ea3a644a4411d804e01042b8816f004e135c04981530f261e54020917d0236009c4dd81530f3a) (ReplayFast.packedGroup 6 0x9040cd916e800f00ec0189271000e054c3ce8711026e000403480051efa03745148021138e29dc80d8a74806317cc0098649000e00ec03485c71c5e10bc0029329055a00047be80391cf2054c3ce8711026e02c424f802718ca05bc2488bb90605001e7ec80128003004c0188e8d0be215840038001068e018405980c0800300c400982151d1a001c10884f1000246144694001802600c410a8e8d000e072c2b085f100d24b5c6af87930f321d44373803d017202dc05d912f074200040a78165004e32d47089043046a01940904001806217c403485610c92004c10a8e8d007a001c21a8f2303de377c10884f10082348c97a81a5057202d401f80ed0002016c0bd8059006a1644245822900dd00f60188013042a3a34003821909e217c404e90cd111e49fc0788249007a219c29b8fa0807b00c42f88013042a3a3400384f104320274866888f02f619c401e92f5034a151c847403d802600c410a8e8d000e13c410c809d219a223c93f80f1049215840ae80cf07620ca2003c013006208547468007004e00f42f8848b013e010c246849111de19240688069203624d2021c01300623a340348007004e00f42f8848b013e40ec0218d5e800f00c400982152216001a01ec0130062392c3c98741007a3c1c0e5804380661e44644879500863f7a01ec111002600c472587911912072c01e804f0066010e1d091231cad00f6018821900d2085472587930e8201042f885611a4600140218f2b07420cac01e8f011cae41ec8978ddf1e464c841f9809d066e0f0c1dd8b8916f22e7c114839300c5013e2568649002600c42b085f100d20144155804e80a3004c0288161002600c42f882190422072c2c38033205e357a028c4ad0062004c10a85610be201a40d181a109ee13d4024809d006602ec16f8b2705e24b5c7c44043822212b43248013006208542b085f100d23cac19592d71abe1e4c3a88e11029e19fc62f80510342012404e80bb0085014662f85f10ac2013e7678043a64618ea020d105006100e60348005019a24ea018c01300d2434c021804100d2192401885c702a61e643738137000a00e2021c0690c9200c42e381530f321b9c09b80050bea00e699482ad01da033462582b9046a2ef40a4849f18c900c60098069000a00c42f1866f0bea17cc99480ed030a3fb406e80f913fa0bac53b4031800a01a40098051009e092c09b82cb02ee19240188f8d00aa18ec021885f226a00e415f85c726520ab40ab8bd28087081c86982c708e211f444680431d090156034801300a200c4027824b0bc100c6034801300a235640184039840e010c2e382ad007100c600990d30ada00140348051009e092c01780310ba6175c10381370c92012444680430b8e4ca4156822d18c231a462a83c308020cda027c1530f3a1c443c98751000a004c17182dd029e05840b282f1004e4b442fe85db0bba497c31c83a1069a38444f08637009d01468698041913a090c0458e5f1fd2484c0b09261196e2c8c6f581791ef64afa009c01300773a3486f401380a2004c09b81530f3a1c440028fe50f22322401d85f50c9219fc33880551ee604bc321804109ce040c0bf8005123602345e04041826e009c7c482f11c3a010202ac00512ca190c081802309f1014600281530f2618f402a805d00a2259c3bd405180d2015c076864521a6004c0a987990eee04dc2fa821301ce38741218e5f05f20bec93086390aae05e42ce922f0216337c028405d80ae434c00980690bc649c410980e71c3a090c17c926102f248bc02e405780aa001400981530f2618f44b2877b0bc649c473c80e700ae01760138005123602344d391e1157d015e938820d0426021202ac0690c92171c0098137000a425c3ff913b0196039c68082b91be9014624f80d7090a164c95f404182a61e6c3b38023000a2384013893300a100ee00280570506479c4ea89812272293a009cdcd0772054c0028013042a0154084803b15be22ec4d38abf008229da02ac6431b9a004c10a80050c6a009c2d08055007708540a9879500d2001431e808d0f522594076805d1c39004e2f98e791b9a054c3c88c890f2601a4002863d007603b44aa809902121dec00980a9255d004e034803b01da255431e81530f26373404c81090ef617cc73c802721be001455e928f0026269204cc069007603b46e685f301a603542b0821904220d1c04c403b8be639e46e6803b01a6437c06ac0270c8600144b385a1260a023402a40d38be610bc73c81530f2232240348f37015233a431c9076807717cc73c8dcd0772054c3c88c890f2601a4002863d00763cdc05483af09d218e426384fb1f3a27f456f88bb134e2afc8998041254900ee3218dcd02a61e446448649004e034c80d85ff023200ec06a895081a7009c6e6800501a6158456f80e3134d034e01385f31cf2373406d80d281c7004c55f40db804e001406d8b1115bd036e002801316222afa06bc367024103560098f8511de406c49b40d3a3f6035406989a12036254206ac99120362532066c00511e2406c49e40cba12e3f1425286c6819317cc7bd931d253102f62b3807b0172032412491f08127287450781891481015e002896700ad02262b38097036901ae31d921722f242f48bc82431f9101a62b3806900f60224106806a80a3300c02840898ace3ad4837809300d2))) (q (q (ReplayFast.packedGroup 6 0x92c12480ad10ce014404f8079001a167419880b7189e0bfc60b40b783de030c6c9409f8c820a9c01f86690ef632bc84987110f0619cc18580f903aa00340ba849f1c5501de02f804f0b6601041dc80cd0156010c01f86470bfe1ee430e82f10f061e0416e876d1912092c33a84fb015a127c02880a10f0a086400640038206000c5d984f5020603746708e871555010e33f804280db416c777404380be00fc62f80b700ee009c19180af08760184020809f00da010c2b083a10bbe40c47c6824b043200ba05bc05f0199010e02188ed172901de02f80610082178c2f8809f00db017c0068043009e01b403b81811dca03b2036c05f00860034027806d00a102be02f8051000e0a8405b80ed0c8e17fc057878301aa014c37781051db502de05b805309e2017c02880271cf2033c03184d5000204c48c2888e800347f400040cf8ace18ec003805f00a202dc02982a309e239e405e819f1f3610bc461800d01ca05cc7bd8c9306563d5c03d40b7800e017c02880270066159c27e82a1016e38bc1568063083e21e431d811f097e318a05bc05f0ace009c01984fd021201442ec85df0bfa08dc06a8007054217a405b86250cea41043da40b7800e0a842f48c9a804f040c86980fd016e009c67080dd019e03fc16f82e3005e0a2c92540cf81fa18ec31c87d30235009e0888117004d02de07e80cf016e045c013811b08364b72067c24905c502de07e80dd19c202dc0d191af005e0b8c07f811b0bae429a05bc0fd016e009c0e38d9e816f03f406e8ce1019e02dc7d28b3f005e374c07f9162819f033c0e282de81bb0404089811a80ef3a3c27a81030006046c6708bb302262ce202fc05f09e2434c72f81611c3a0be403b9213197643fc1e7812300d5019e20b839680bf017c07e827080bf397c033803d0cfe01a48a38279042a00342dc85e501ba017c3c191c901f1019e27e80670eae1eec70e8e9f05e217f433d4067829e396c1d085f500cd042e02d82a700b9009e08180fd004d024e2fd8e2f0072036404b84f70bf6024c0048213041a04840f68cc11ae614dc6d18ee11642069c0858b148243083404b84f70bf60482091c09709ee17ec1428213041a3fec01741219ff63e3a08fc4092185047626884d500b1009e2658026823713340134119875e009a08bc3b3004d044e1da80268223142c013410f82d6009a081c165004d0406225802681ff113401340fd89d6009a07dc445004d028607d8c5c811717ac050407780ee022a07cc5e520a902b625280ac81b718fc83140b98bca411203dc07b261d029620f919d19ce1bf43c140998c8e03b204acf4f0e1203c2025c0991dca026404a80f901b610fc7fc80ed001a03e406d8099012a133c05280fd087e02e417884a51d223d9c19d804a81fb03e4052800d0132036c21f80ed012a12947a88e910656265459784fb083a0c1c5a240f99b9a026205cd2c50ae5029602b84e300b5026604a80a50c6a02e204ac099029a0252079c12b001103c641080088103076c004400180020202006c001001903a600080e88013000400440d980020362005c001001503be00080ee81db000411d40eb80024bea073c0012465039600092ea81c7000497040dd80024b0206dc001130d035e00092ac81ab000494f40d380024692068c0012579033600092d48197000492340bf80023ec205cc00123a502d600088188167000493c40b180024a0a055c00125c902a600091f4814b00047df409f8002463204ec001216502660008ff0812b00047f340938002235a046c00110c90216000886a80df000450a4069800229ca032c00114fd018e0008a8a80c300044ed405d8002295202dc001155101660008a9c80af00044d6405580022562028c00113cd013e0008a04808700044fc40418002273201fc001105900f60008ae48077000451140398002291a01bc001145900d60008842806300044bc401f800225a2009c0011325001e0008ac6800b0b6c7d64003887e009a000c007042a000428b801f0c9219fa000c031000a000c53687930e82001c2fa801300d2001453a8a771f3a13ec10989110002025c6e6809523160834248832b262602fa000c007002600140348a7514ee0004507891104263e7427d81b910b6190c3cc86890f26029452792e300a6137c84c900709220b3c01a8027041a4c4a01ac7510e823cac1dd8e10806301a487e8d5e8007004c7ec879d0e22001c000801300d20014324800317ae00dc01a80ab148202340184037800201a40028ae7244e28fa01ac791191200dc1798ef709f600d201bc001000a29048f78030806b001c00982130bea39e403486490b8e2f5c3ce87110f261d04000800525a206e42fe8a41157e24f490a8d2d09224c4c0ea803724e632fc08881290575000e3ce87110f2232243c987410df6190c00385f50002004c0bb8069000a18f456e88a7004a00cc2da80ab05ca0bcc77b81691a5a35b454b92d109f6101c0d98275054a17f40018213126648549898027095e0f4479582b7056a045c09e401f800a001c0099147000201a43248bd71abe1e64344801f01261e4464485f51db2009c01a84fd02323bdc2ff8a74803f004c003801f0bea0c8c08491470002001431e8adf004a29b409780f4806b000403480050c922f5c5208a7705e63e22018c2a701f100862fa856f242a) (ReplayFast.packedGroup 6 0x46643838c89214203b4019c4d3002100860048005004a17cc73c8e2f085e4a147bd80211f3600f410d80330be6009400480211cf238bc217915f033e43e4461836b093e029c23d854c804317cc717842f1ef64a1473c80051a96437c021809700422c5c6d1853b0141010e076800d0ab22f5c0558ea924c500f60448b90806717cc0014009800e19040328005004a0004065803901b2002402d8093009e02ac7ee86370212134c384842f0dde097c03f85f302320fb2004c00100720364065800900ca190426f8d8b0f5a445c0cc87710e8a039c10a800d0662022c228814708ad00be2dc802c805702040cc4025804a03340128215017d009601580250cc6001c05a80650032024c004803900ae04540ed80d9238a341c38480c501f6046408d86c50145008e00c802280570d1c0968dde804b17940068215019a1794006802507523c02012c5e5001a15842f18025202644ba012c0cd0bca3e6c006401980be397c00c8107009a00aa00cc0192426090c7f48f4d1c3a0bc472f8fb70bea085402f82bb19762c8c73b80e10c76159c2e38bd70252002200cc05f0032009415d402b9cbe090c7f48fb70bea39e41e782b124c203848af40259cbe17d473c81071a2e011c01783cf037a01aa00cce5f04863fa42fa8e7900be009400c802b021e00cc04d80bb015900ce2fa8e79004a397c0868e1d057e090c047900501ee0ea42ee841909110096121805f004a06f42208c20804b01ac02483ce8047008c07690d300960094027806500e6437c00640258046434c0198641004a02d40668561043206f46954033804603b400a801300a2002c02985ff004f02041cc4025815603b402580d30f561a243f24023804a157c7bf8f8d01f6008c2f8807c804b02d400a91fd001a159c7c6863b01f6008c11b804b01a602ac012802700aa03cc02040278096034c64d4025809e40e403240239f6e42ac171401d801a09bc0764015802a008c21e801d024e36ea00ec023087a41dc234401b846e03a2002c4f7000a02fc10a80cc800b03f427b84f109ea007401380250036014c02e800500d10096013801d09e203f4337800309ea13dc01d8025006e0016320800503d1006e1798027003a03f427a801b0c82189400387bd0cf1006e26787b100360262014c06300b6190407a401b899e1e8c64487b10c5a006a013c01d09e203f4337800309ea13dc26784fd00d20164012803305e6190401386690e22342401e40278bce00f200ec66f000613c407e802709fa19bc00184f1004e02cc27a84f701fa00a4037803b006e08540068331003a0022014c66f000602cc014802d842a0032014c4f705ca017427a80530cde000c278802701fa133c1988009091e33e420f8064804f01a41728024803b123c036401b899e19bc654867b0bfa4452000c0010be2000a002c48f0011000e00282df05e2017c73c8001007e000c33282eb00ca02ac0ba80ed0b6617fc3c34003800a39e4000803f000603442b08ce109ee3e946954003800602bc320802709a6001416f82f1007e000402f8e79003602ac657401b80ca17a43d18c891eee05d407640179cc20192002c0172062001200bc1611cf20724000400582c239e4447800080070054000c017004e00040028003007e00342f6863f00be006c057843b0156010c64d823705ba0b8c178814f195e40ac27e80688037005c000867f0645005e02f866f00ee017c000866f0052007400b801b000a000c01f800d0bda18fc0248f8f1fb202ac7d281d5029e010c334802d0e2210ec1858052808702ac17580d500d201740328331083e16e405c402d8cd21eb438886f70eae1d9c185825f097201a402e83bf0a5100a6016800521a6010c01380291b9d010e02f80010cde01dc055802d0ace0014001803f001a17b431f8f411b2a0b74178903f001a01a402e806509fa16e471380a4805b00040028003007e00342f680ed0ab22f5c48782eb1e8a0192014c029005a15bc03d400580023ab2001c10900be04740ce8002800300242788001093e010c335805f000a33cc0c882b90afe153c59286b4800b13c400085f3093e33ec02181610cd6017c0028de50a9e09ac0d44005a1a613c40f780c1085a42b4660854b16f6019a000c00100be39e4021816119f613c4338802700f242b40f785370a8e33045bd80c106d20e7a000c05f0002003401f82eb00ca3d140768e79033e10bc06485b9015603040b98ced065600140748f4680030034013803f0bda18fc6e680af0002134c03282650b7203b42b380708003017c013803f015e134c00040b78662200a04fc4d3194d01ee017824b24be177c20a90c280f343fc7a0817924be0b742ef829322de10548af83252185010e278805f008501de0818043a5ce0b8a01fc03f093e010a01fc05f00ee01840278041007e01e407687b905e20b7c16e815d04922bd4064407980be010c03b8061009e00fc05e819f11863e6c00685b9016a159c2f980ab1f1a10bc2a680c91ef613ec178813b00f501de02f804f008613c402f80770206009c17185f125cd01de03b80ed00be0ee402184f1013e45ec171807925cd027e02f803f0086027c17d82f910ce01dc07683b9000a43bc24f906d19f6167405b80c31c5602b68618e76813f135402f807701da0ab42f38041054e0ee4021803f05be0b740a7815d02c2)) (q (ReplayFast.packedGroup 5 0x94000804b0006001c03280570c82001400c802b0071001601280010006001c02b806501ce0252001c001009600940018053054e002401b800501ea35b42fe862923fa1c240ac8ba28013000c029800100260064028800901da17fc005802680130004025800300a6004c176801900a2002415682a706a63e6c0758192801300948fe90388007000402580250c82000c01880a901ea007c00c80d306a60152001c0010006008c00080d700de00940258009001a03b406d802c801b003c14d82a90bea00040258641004a1dec3da86690e061ea43b78567042a00342dc890f19a2031c3158633062615741958333021600442ef83a10232055404f4011811a08dc13182d9243e054427f8068801f17d4000804b0c8200943bd87830cd21c0c3d486e5011a085400685b9121e334473582310c3a08d431981fd06260ccc1fd827d01d2037c8cb40098c8201bc02080ab1cc203b42b386410f4633bc33486f71762326c004805d046e10ec0aa8a8d0971002633486f71762326c02e82370295000e0128f4f00050016029800100260bb40258025006e0274153814101e9000e38482a701e100060108009004a000401f8003000a02cc172803700760a9c017800f01da17fc30e87830eda1e14016400f806a020a002c003000200fc0108009004a003c002801105e600bc68487090e0e1db437d8c89042a00342fa8044800b003c0018001007e00840048025002e0014014803a802f003c0018001007e0024012803701ea08548fe4005854e362c34480750e22084c0028d6d061600d40ea802f0c3a17f42ff80ed22be34946498b90801f000c000803f00420094028806101de02ac320909c8007014c010805d004a000c26f8001008202141098215001a0cc4932801c800700240008041005e084c01f806f004201740298085000a39b410a867f001a167424f833124ca03b42e385730bfe0b3463d800f18810006000800300a6008402e80250162362c3b884df0c820214004801701da43bc05b800c80070bac0108009004a000c00085f1001a47f400d87ab1c021dc404e82f300760cc40718eea8037000c2f8800105d6002415180210212006c2ff80ed0066003417582a3006e018c8cc80e5079a1c2200dc00d00420024012801b09be02740729046803700ec1799221208d004601b84df0075000e00182eb0042002400280251cf2004401b803b0c82137c03a87110dee3c7c73081d501da159c31d8c930036399c0718131111d006e17582a301d208dc12b401185d600948cc87090df600443bd86250c52024400d82d2802346643838c89214203b4084803d00c61354008403d8212) (ReplayFast.packedGroup 1 0x20b2400090590b86021c00a8ea11dae000c8a6902d009a19ac1e78d2b1a46080c1608f0324c1000e6fd8001802a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29254 : (runProg 6 (evenMask 217) (s29254,get4 s29254 0) p29254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h91 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29254 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5304 u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1993 7),Z7372,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2831⟩,⟨⟨Z267,Z4547,Z267,Z267⟩,⟨(R u71 Z1158 71),Z5709,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R u107 Z2236 107) u123 123),Z3319⟩,⟨⟨(R u1 Z392 1),(R Z4819 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1614,Z6720,Z1614,Z1614⟩,(R u63 Z2411 63),Z3595⟩,⟨⟨Z664,Z5006,Z664,Z664⟩,⟨(R u100 Z1855 100),Z6976,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u82 Z2596 82),Z3826⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z943 u27 27),(R Z5539 u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2052 u36 36),Z7459,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2903 u64 64)⟩,⟨⟨(R u7 Z302 7),(R Z4640 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u20 Z1195 20),(R Z5740 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R u107 Z2274 107),Z3378⟩,⟨⟨(R u90 Z483 90),(R Z4857 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1700 65),(R Z6754 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2469,Z3645⟩,⟨⟨(R Z699 u94 94),(R Z5039 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,Z7038,Z1871,Z1871⟩,(R Z2660 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4415,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1056 117),(R Z5574 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),Z7665,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z326 71),(R Z4684 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5777,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2334,Z3449⟩,⟨⟨Z553,(R (R Z4895 u76 76) u120 120),Z553,Z553⟩,⟨Z1744,Z6837,Z1744,Z1744⟩,Z2495,Z3708⟩,⟨⟨(R u71 Z733 71),(R Z5237 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1930,Z7143,Z1930,Z1930⟩,(R u100 Z2695 100),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4458 u96 96) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),(R Z5615 u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2175,Z7721,Z2175,Z2175⟩,(R (R Z3121 u122 122) u123 123)⟩,⟨⟨(R u7 Z342 7),(R Z4745 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5841,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 Z2367 62),Z3505⟩,⟨⟨Z631,Z4971,Z631,Z631⟩,⟨(R u100 Z1792 100),Z6923,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 (R u117 Z2538 117) 121),Z3756⟩,⟨⟨Z774,Z5271,Z774,Z774⟩,⟨Z1963,Z7330,Z1963,Z1963⟩,(R (R u117 Z2771 117) u125 125),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4197,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5511 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),Z7390,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2843 63)⟩,⟨⟨Z286,Z4567,Z286,Z286⟩,⟨(R u71 Z1167 71),(R Z5714 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R u107 Z2241 107) u123 123),Z3335⟩,⟨⟨(R u65 Z422 65),(R Z4824 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6727,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u107 Z2428 107),Z3615⟩,⟨⟨Z675,Z5013,Z675,Z675⟩,⟨(R u100 Z1859 100),Z6987,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2613,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4243 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z976 20),Z5545,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u100 Z2057 100),Z7587,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2937 57)⟩,⟨⟨(R u7 Z309 7),Z4650,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u20 Z1201 20),(R Z5750 u120 120),(R u20 Z1201 20),(R u20 Z1201 20)⟩,(R u100 Z2282 100),Z3385⟩,⟨⟨(R Z488 u76 76),(R (R Z4865 u76 76) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1706,Z6777,Z1706,Z1706⟩,(R Z2478 u64 64),Z3663⟩,⟨⟨(R Z704 u94 94),Z5045,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u117 Z1900 117),Z7049,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2666,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4431 u96 96),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1064 117),(R Z5598 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7693 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3071⟩,⟨⟨(R u71 Z330 71),(R Z4698 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5817,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,(R Z2344 u125 125),Z3455⟩,⟨⟨Z561,(R Z4924 u96 96),Z561,Z561⟩,⟨(R u100 Z1751 100),(R Z6846 u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2500,Z3727⟩,⟨⟨(R u71 Z742 71),(R Z5242 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1939,Z7200,Z1939,Z1939⟩,(R u117 Z2746 117),(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4463 u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1118,(R (R Z5629 u96 96) u120 120),Z1118,Z1118⟩,⟨(R Z2186 u122 122),Z7732,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4771 u76 76) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1510 62),Z5855,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2382 126),Z3515⟩,⟨⟨Z641,Z4977,Z641,Z641⟩,⟨(R u100 Z1797 100),Z6928,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2547 121),Z3763⟩,⟨⟨Z782,Z5285,Z782,Z782⟩,⟨Z1972,Z7337,Z1972,Z1972⟩,(R u62 Z2787 62),(R (R Z4038 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5516 u96 96),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u71 Z2016 71),(R Z7413 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z290,(R Z4579 u120 120),Z290,Z290⟩,⟨(R u71 Z1174 71),Z5727,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2258,Z3352⟩,⟨⟨Z440,(R (R Z4832 u76 76) u96 96),Z440,Z440⟩,⟨(R u1 Z1666 1),Z6735,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u107 Z2438 107),Z3619⟩,⟨⟨Z679,(R Z5018 u120 120),Z679,Z679⟩,⟨(R u100 Z1863 100),(R Z6996 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2632,Z3858⟩⟩,⟨⟨⟨Z35,Z4379,Z35,Z35⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5560,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u100 Z2069 100),(R Z7591 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z317 7),(R Z4662 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5765 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2310,Z3422⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4881 u76 76),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1729,Z6788,Z1729,Z1729⟩,Z2485,Z3674⟩,⟨⟨(R u7 Z713 7),Z5224,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u117 Z1909 117),Z7080,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2671,Z3880⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4440 u96 96),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1079,(R Z5603 u96 96),Z1079,Z1079⟩,⟨Z2145,Z7703,Z2145,Z2145⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨Z1461,Z5823,Z1461,Z1461⟩,(R u62 Z2351 62),Z3470⟩,⟨⟨Z602,Z4930,Z602,Z602⟩,⟨Z1755,Z6857,Z1755,Z1755⟩,Z2504,Z3735⟩,⟨⟨(R u71 Z749 71),Z5260,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1948,Z7244,Z1948,Z1948⟩,(R u117 Z2757 117),(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4524,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5635 u96 96) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2219 107),(R Z7753 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z366 71),(R Z4778 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z6145,Z1553,Z1553⟩,(R u126 Z2390 126),Z3530⟩,⟨⟨Z649,(R Z4984 u96 96),Z649,Z649⟩,⟨(R u100 Z1847 100),Z6940,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2560,Z3780⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5290,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1976,Z7341,Z1976,Z1976⟩,(R u126 (R u117 Z2803 117) 126),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5534,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u71 Z2022 71),Z7437,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2897⟩,⟨⟨Z294,Z4627,Z294,Z294⟩,⟨(R u20 Z1187 20),Z5733,(R u20 Z1187 20),(R u20 Z1187 20)⟩,(R u107 Z2269 107),Z3372⟩,⟨⟨Z462,(R Z4852 u76 76),Z462,Z462⟩,⟨(R u65 Z1692 65),Z6746,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2458,Z3635⟩,⟨⟨Z689,(R Z5033 u120 120),Z689,Z689⟩,⟨(R u100 Z1867 100),Z7023,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2643,Z3862⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4396,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),Z5567,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2083,(R Z7595 u28 28),Z2083,Z2083⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z321 71),Z4675,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5771 u120 120),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R Z2320 u61 61),Z3437⟩,⟨⟨Z547,(R Z4887 u76 76),Z547,Z547⟩,⟨(R u100 Z1739 100),Z6814,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2489,Z3690⟩,⟨⟨(R u7 Z720 7),Z5230,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z7105,Z1924,Z1924⟩,(R u20 Z2679 20),Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4447 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1099 u18 18),(R Z5610 u96 96),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2159,Z7713,Z2159,Z2159⟩,Z3117⟩,⟨⟨(R u7 Z338 7),(R Z4734 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u61 61),Z5830,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u62 Z2360 62),Z3498⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R (R Z1787 u36 36) u43 43),Z6919,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u57 Z2509 57),Z3741⟩,⟨⟨Z764,(R Z5265 u120 120),Z764,Z764⟩,⟨Z1956,Z7261,Z1956,Z1956⟩,(R (R u117 Z2766 117) u125 125),(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4535,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5641 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2226 107),Z7804,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z370 71),(R (R Z4813 u76 76) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1590 91),Z6325,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2396,Z3589⟩,⟨⟨Z653,(R Z4989 u96 96),Z653,Z653⟩,⟨(R u100 Z1851 100),Z6966,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2585 u18 18),Z3787⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5296,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1986 7),Z7350,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2816 126),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4110 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5305,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1995 7),Z7373,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2833 63)⟩,⟨⟨Z268,Z4559,Z268,Z268⟩,⟨(R u71 Z1161 71),Z5710,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u107 Z2238 107) u123 123),Z3322⟩,⟨⟨(R u1 Z398 1),(R Z4820 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6723,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u63 Z2415 63),Z3596⟩,⟨⟨Z667,Z5007,Z667,Z667⟩,⟨(R u100 Z1856 100),Z6978,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R u82 Z2602 82),Z3827⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4235,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z958 91),Z5540,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2053 u36 36),(R Z7568 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u7 Z306 7),Z4643,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z5741,Z1197,Z1197⟩,(R u107 (R u100 Z2276 100) 107),Z3380⟩,⟨⟨Z484,(R Z4861 u76 76),Z484,Z484⟩,⟨(R u65 Z1701 65),Z6755,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2472,Z3647⟩,⟨⟨(R Z701 u94 94),Z5040,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1893,Z7040,Z1893,Z1893⟩,(R Z2661 u123 123),Z3873⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4416,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1058 117),Z5575,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u121 Z2119 121),(R Z7688 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z327 71),Z4686,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z5780 u120 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,Z2336,Z3451⟩,⟨⟨Z555,(R Z4896 u76 76),Z555,Z555⟩,⟨Z1746,Z6838,Z1746,Z1746⟩,Z2497,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5239 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1931,Z7189,Z1931,Z1931⟩,(R u100 Z2700 100),(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4459 u96 96) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z1108 82),(R Z5625 u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2177,Z7724,Z2177,Z2177⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z343 7),(R (R Z4748 u76 76) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5845,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u62 Z2368 62),Z3509⟩,⟨⟨Z632,Z4972,Z632,Z632⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6925,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,(R u121 Z2541 121),Z3759⟩,⟨⟨Z777,Z5272,Z777,Z777⟩,⟨Z1965,Z7332,Z1965,Z1965⟩,Z2772,(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4199,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z5513 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2010 71),Z7391,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2848 u53 53)⟩,⟨⟨Z287,Z4568,Z287,Z287⟩,⟨(R u71 Z1169 71),Z5715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2242,Z3337⟩,⟨⟨(R u65 Z424 65),(R (R Z4827 u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6729,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2429,Z3616⟩,⟨⟨Z676,Z5014,Z676,Z676⟩,⟨(R u100 Z1860 100),Z6990,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2619,Z3832⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4247,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z977 20),(R Z5548 u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2058,(R Z7588 u28 28),Z2058,Z2058⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z310 7),Z4651,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5761,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u100 Z2285 100),Z3386⟩,⟨⟨Z493,(R Z4866 u76 76),Z493,Z493⟩,⟨Z1712,Z6780,Z1712,Z1712⟩,(R Z2480 u64 64),Z3665⟩,⟨⟨Z705,Z5049,Z705,Z705⟩,⟨Z1902,Z7051,Z1902,Z1902⟩,Z2667,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4432 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R Z5600 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2126 121),(R Z7695 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4699 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1447,Z5818,Z1447,Z1447⟩,(R Z2345 u125 125),Z3456⟩,⟨⟨Z564,Z4926,Z564,Z564⟩,⟨(R u100 Z1752 100),(R Z6847 u28 28),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2501,Z3729⟩,⟨⟨(R u71 Z745 71),(R (R Z5244 u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1940,(R Z7217 u28 28),Z1940,Z1940⟩,(R u117 Z2748 117),(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4464 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u82 Z1121 82),(R Z5630 u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R Z2187 u122 122),(R Z7742 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z363 71),(R Z4773 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),(R Z5860 u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2384 126),Z3519⟩,⟨⟨Z644,(R Z4980 u96 96),Z644,Z644⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6929,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,(R u121 Z2548 121),Z3775⟩,⟨⟨Z783,Z5286,Z783,Z783⟩,⟨Z1973,Z7338,Z1973,Z1973⟩,(R u62 Z2789 62),(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5518 u96 96) u120 120),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u71 Z2018 71),Z7421,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2884⟩,⟨⟨Z291,Z4583,Z291,Z291⟩,⟨(R u71 Z1175 71),(R Z5729 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2261,Z3353⟩,⟨⟨Z444,(R (R Z4833 u76 76) u96 96),Z444,Z444⟩,⟨(R u1 Z1669 1),Z6737,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u107 Z2440 107),Z3620⟩,⟨⟨Z680,Z5019,Z680,Z680⟩,⟨(R u100 Z1864 100),Z7003,(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2634,Z3859⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u28 28),(R Z5563 u120 120),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨Z2071,(R Z7592 u28 28),Z2071,Z2071⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z318 71),(R Z4663 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5766,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R Z2316 u61 61),Z3425⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4883 u76 76),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1732,Z6789,Z1732,Z1732⟩,Z2486,Z3675⟩,⟨⟨(R u7 Z714 7),Z5225,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u117 Z1911 117),Z7096,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u20 Z2673 20),Z3881⟩⟩,⟨⟨⟨Z88,(R Z4442 u96 96),Z88,Z88⟩,⟨Z1090,(R (R Z5605 u96 96) u120 120),Z1090,Z1090⟩,⟨Z2147,Z7705,Z2147,Z2147⟩,Z3114⟩,⟨⟨(R u7 Z335 7),(R Z4722 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u61 61),(R Z5825 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u62 Z2354 62),Z3471⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨Z1756,Z6858,Z1756,Z1756⟩,Z2505,Z3737⟩,⟨⟨(R u71 Z751 71),Z5261,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1949,Z7246,Z1949,Z1949⟩,(R u117 Z2758 117),(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4527,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5636 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2220 107),(R Z7754 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z367 71),(R Z4779 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u63 Z1557 63),Z6209,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u126 Z2391 126),Z3531⟩,⟨⟨Z650,(R Z4985 u96 96),Z650,Z650⟩,⟨(R u100 Z1848 100),Z6960,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2581,Z3782⟩,⟨⟨(R Z806 u76 76),Z5292,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1977,Z7342,Z1977,Z1977⟩,(R u126 (R u117 Z2806 117) 126),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4227,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5535,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u71 Z2023 71),Z7440,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2899 u64 64)⟩,⟨⟨Z295,Z4628,Z295,Z295⟩,⟨(R u20 Z1189 20),(R Z5735 u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,(R u107 (R u100 Z2270 100) 107),Z3373⟩,⟨⟨(R u90 Z472 90),(R Z4853 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u65 Z1694 65),Z6749,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2459,Z3641⟩,⟨⟨Z691,Z5034,Z691,Z691⟩,⟨(R u100 Z1868 100),Z7024,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2645,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R Z5569 u120 120),Z1051,Z1051⟩,⟨(R u57 Z2089 57),(R Z7596 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z322 71),(R Z4681 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5772,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,Z2325,Z3441⟩,⟨⟨Z548,(R Z4889 u76 76),Z548,Z548⟩,⟨(R u100 Z1740 100),(R Z6829 u28 28),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2490,Z3691⟩,⟨⟨(R u7 Z722 7),(R Z5232 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,Z7124,Z1925,Z1925⟩,(R u20 Z2681 20),Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4448 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,(R Z5611 u96 96),Z1100,Z1100⟩,⟨Z2161,Z7714,Z2161,Z2161⟩,(R (R Z3118 u122 122) u123 123)⟩,⟨⟨(R u7 Z339 7),(R Z4737 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R Z5835 u120 120),Z1487,Z1487⟩,(R u62 Z2362 62),Z3500⟩,⟨⟨Z626,(R Z4966 u96 96),Z626,Z626⟩,⟨(R Z1788 u36 36),Z6920,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2515 57),Z3750⟩,⟨⟨Z770,Z5266,Z770,Z770⟩,⟨Z1957,Z7295,Z1957,Z1957⟩,(R (R u117 Z2767 117) u125 125),(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4541 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5644 u96 96) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2228 107),Z7817,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z386,(R Z4815 u76 76),Z386,Z386⟩,⟨(R u91 Z1591 91),(R Z6409 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2401,Z3591⟩,⟨⟨Z654,Z5002,Z654,Z654⟩,⟨(R u100 Z1852 100),Z6969,(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R Z2586 u18 18),Z3789⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5298,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u7 Z1987 7),Z7351,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z2818 126),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4111 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5310 u120 120),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1996 7),Z7388,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2834 63)⟩,⟨⟨Z269,Z4562,Z269,Z269⟩,⟨(R u71 Z1163 71),Z5711,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u107 Z2239 107) u123 123),Z3328⟩,⟨⟨(R u65 Z415 65),(R Z4821 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6725,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R u63 Z2417 63),Z3613⟩,⟨⟨Z673,(R Z5009 u120 120),Z673,Z673⟩,⟨(R u100 Z1857 100),Z6979,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u82 Z2605 82),Z3828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4241 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z961 91),Z5543,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z2055 u36 36),(R Z7578 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z307 7),Z4644,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u20 Z1199 20),(R Z5744 u120 120),(R u20 Z1199 20),(R u20 Z1199 20)⟩,(R u100 Z2279 100),Z3382⟩,⟨⟨(R u90 Z485 90),(R Z4862 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2475 u64 64),Z3651⟩,⟨⟨(R Z702 u94 94),Z5042,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1894 u53 53),Z7042,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2663 u123 123),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4427 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,Z5579,Z1060,Z1060⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7690 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z328 71),Z4687,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z5781,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,Z2339,Z3452⟩,⟨⟨Z557,(R (R Z4901 u76 76) u120 120),Z557,Z557⟩,⟨(R u100 Z1749 100),(R Z6841 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2498,Z3713⟩,⟨⟨(R u71 Z739 71),(R Z5240 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1935,(R Z7192 u28 28),Z1935,Z1935⟩,(R u100 Z2706 100),(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4461 u96 96),Z141,Z141⟩,⟨(R u82 Z1114 82),(R Z5626 u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2183 u122 122),Z7728,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u7 Z344 7),(R Z4749 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1504 62),(R Z5850 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u126 Z2377 126),Z3510⟩,⟨⟨Z635,Z4973,Z635,Z635⟩,⟨(R u100 Z1794 100),Z6926,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2542 121),Z3760⟩,⟨⟨Z779,(R Z5274 u120 120),Z779,Z779⟩,⟨Z1969,(R Z7333 u28 28),Z1969,Z1969⟩,(R u62 Z2783 62),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4203 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5514 u96 96),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u71 Z2012 71),Z7396,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u117 Z2863 117)⟩,⟨⟨Z288,Z4571,Z288,Z288⟩,⟨(R u71 Z1171 71),Z5725,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2254,Z3341⟩,⟨⟨(R u65 Z431 65),(R (R Z4828 u76 76) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1659,Z6731,Z1659,Z1659⟩,Z2431,Z3617⟩,⟨⟨Z677,Z5015,Z677,Z677⟩,⟨(R u100 Z1861 100),(R Z6993 u28 28),(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2620,Z3835⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z980 20),Z5549,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u100 Z2061 100),(R Z7589 u28 28),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z314 7),Z4654,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5762,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,Z2295,Z3390⟩,⟨⟨(R Z514 u27 27),(R Z4877 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1717,Z6782,Z1717,Z1717⟩,Z2481,Z3671⟩,⟨⟨(R u7 Z707 7),(R Z5054 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u117 Z1903 117),Z7063,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2668,Z3878⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4438 u96 96),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1070,(R Z5601 u96 96),Z1070,Z1070⟩,⟨(R u121 Z2128 121),(R Z7696 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4702,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1449,(R Z5820 u120 120),Z1449,Z1449⟩,(R Z2346 u125 125),Z3458⟩,⟨⟨(R Z572 u28 28),Z4927,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u100 Z1753 100),Z6852,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2502,Z3732⟩,⟨⟨(R u71 Z746 71),(R Z5245 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1942,Z7223,Z1942,Z1942⟩,(R u117 Z2752 117),(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,Z4515,Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5632 u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u122 122),(R Z7743 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z364 71),(R Z4774 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1516 62),(R Z5866 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2386 126),Z3527⟩,⟨⟨Z646,(R Z4981 u96 96),Z646,Z646⟩,⟨(R u100 Z1845 100),Z6930,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u121 (R u117 Z2550 117) 121),Z3776⟩,⟨⟨Z788,Z5287,Z788,Z788⟩,⟨Z1974,Z7339,Z1974,Z1974⟩,(R u62 Z2790 62),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4223,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5519 u96 96),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u71 Z2019 71),Z7430,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2885⟩,⟨⟨Z292,Z4623,Z292,Z292⟩,⟨Z1182,Z5730,Z1182,Z1182⟩,(R (R Z2264 u36 36) u43 43),Z3355⟩,⟨⟨Z453,(R (R (R Z4835 u76 76) u96 96) u120 120),Z453,Z453⟩,⟨(R u1 Z1672 1),Z6739,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2451 u127 127),Z3632⟩,⟨⟨Z683,Z5029,Z683,Z683⟩,⟨(R u100 Z1865 100),Z7012,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2635,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4383,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5564,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u100 Z2074 100),(R Z7593 u28 28),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),Z5768,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2318 u61 61),Z3427⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4884 u76 76),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1734 u36 36),Z6791,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2487,Z3677⟩,⟨⟨(R u7 Z716 7),Z5228,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1914 117),(R Z7097 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u20 Z2675 20),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4443 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u18 18),(R Z5606 u96 96),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2151,Z7710,Z2151,Z2151⟩,Z3115⟩,⟨⟨(R u7 Z336 7),(R Z4723 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1470 u61 61),Z5826,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u62 Z2356 62),Z3472⟩,⟨⟨Z609,Z4932,Z609,Z609⟩,⟨Z1763,Z6869,Z1763,Z1763⟩,Z2506,Z3738⟩,⟨⟨Z758,Z5262,Z758,Z758⟩,⟨Z1951,Z7247,Z1951,Z1951⟩,(R u117 Z2761 117),(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4528,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5638 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2222 107),(R Z7763 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4781 u76 76) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u63 Z1562 63),Z6269,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u126 Z2393 126),Z3533⟩,⟨⟨Z651,(R Z4986 u96 96),Z651,Z651⟩,⟨(R u100 Z1849 100),(R Z6961 u28 28),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2582 u18 18),Z3783⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5293,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u7 Z1981 7),(R Z7343 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,Z5536,Z917,Z917⟩,⟨Z2030,Z7442,Z2030,Z2030⟩,(R Z2900 u64 64)⟩,⟨⟨Z296,Z4631,Z296,Z296⟩,⟨Z1191,Z5736,Z1191,Z1191⟩,(R u107 Z2271 107),Z3375⟩,⟨⟨Z473,(R Z4854 u76 76),Z473,Z473⟩,⟨(R u65 Z1695 65),Z6751,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2461,Z3642⟩,⟨⟨Z693,Z5036,Z693,Z693⟩,⟨(R u100 Z1869 100),Z7026,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2652,Z3864⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4403,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u117 Z1053 117),Z5570,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7633 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z324 71),(R Z4682 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1372 91),Z5774,(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2330,Z3445⟩,⟨⟨Z550,(R (R Z4891 u76 76) u120 120),Z550,Z550⟩,⟨(R u100 Z1741 100),Z6832,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2491,Z3692⟩,⟨⟨(R u7 Z723 7),Z5233,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1927,Z7126,Z1927,Z1927⟩,(R u20 Z2684 20),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4450 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1101 u18 18),(R Z5612 u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2162,Z7716,Z2162,Z2162⟩,(R (R Z3119 u122 122) u123 123)⟩,⟨⟨(R u7 Z340 7),(R (R Z4738 u76 76) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5838,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u62 Z2364 62),Z3501⟩,⟨⟨Z628,Z4968,Z628,Z628⟩,⟨(R (R Z1790 u36 36) u43 43),Z6921,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u57 Z2516 57),Z3753⟩,⟨⟨Z771,Z5269,Z771,Z771⟩,⟨Z1959,Z7302,Z1959,Z1959⟩,(R (R u117 Z2769 117) u125 125),(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4542 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5645 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2230 107),(R u126 Z3302 126)⟩,⟨⟨Z387,(R Z4816 u76 76),Z387,Z387⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z6493 u28 28),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u63 Z2404 63),Z3593⟩,⟨⟨Z660,Z5004,Z660,Z660⟩,⟨(R u100 Z1853 100),(R Z6972 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u82 Z2590 82),Z3818⟩,⟨⟨(R u1 Z827 1),(R Z5300 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1990 7),(R Z7356 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2825,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4115,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z5510 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z7389,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2842 63)⟩,⟨⟨Z270,Z4564,Z270,Z270⟩,⟨(R u71 Z1165 71),Z5712,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u107 Z2240 107) u123 123),Z3333⟩,⟨⟨(R u65 Z418 65),(R (R Z4823 u76 76) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1630 u64 64),Z6726,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2423 u43 43),Z3614⟩,⟨⟨Z674,Z5010,Z674,Z674⟩,⟨(R u100 Z1858 100),Z6981,(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R Z2607 u122 122),Z3829⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4242 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z5544,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2056 u36 36),Z7586,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z308 7),Z4649,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u20 Z1200 20),Z5745,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2280,Z3384⟩,⟨⟨(R u90 Z486 90),(R Z4863 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u65 Z1704 65),Z6762,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2477 u64 64),Z3661⟩,⟨⟨(R Z703 u94 94),(R Z5044 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1899,Z7044,Z1899,Z1899⟩,(R Z2665 u123 123),Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4428 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1062 117),(R Z5584 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7691 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z329 71),Z4688,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z5786 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R Z2342 u125 125),Z3454⟩,⟨⟨Z559,Z4923,Z559,Z559⟩,⟨(R u100 Z1750 100),(R Z6844 u28 28),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2499,Z3725⟩,⟨⟨(R u71 Z740 71),(R Z5241 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1937,Z7198,Z1937,Z1937⟩,(R (R Z2714 u84 84) u120 120),(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4462 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u82 Z1115 82),(R Z5627 u96 96),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R Z2185 u122 122),Z7729,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z361 71),(R Z4770 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1509 62),(R Z5854 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2380 126),Z3512⟩,⟨⟨Z637,Z4974,Z637,Z637⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6927,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,(R u121 (R u117 Z2544 117) 121),Z3762⟩,⟨⟨Z780,Z5275,Z780,Z780⟩,⟨Z1971,Z7334,Z1971,Z1971⟩,(R u62 Z2786 62),(R (R Z4037 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4209,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z897 82),(R Z5515 u96 96),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u71 Z2013 71),Z7412,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u117 Z2864 117)⟩,⟨⟨Z289,(R Z4578 u120 120),Z289,Z289⟩,⟨(R u71 Z1172 71),Z5726,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2255,Z3351⟩,⟨⟨(R Z436 u89 89),(R (R Z4831 u76 76) u96 96),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u1 Z1663 1),Z6733,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u107 Z2434 107),Z3618⟩,⟨⟨Z678,Z5016,Z678,Z678⟩,⟨(R u100 Z1862 100),(R Z6995 u28 28),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2623,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4371 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),Z5559,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u100 Z2067 100),(R Z7590 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z315 7),Z4655,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5763,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2308,Z3413⟩,⟨⟨(R Z515 u43 43),(R (R Z4880 u76 76) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1720,(R Z6783 u28 28),Z1720,Z1720⟩,Z2482,Z3672⟩,⟨⟨(R u7 Z710 7),(R Z5222 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1905 117),Z7078,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u20 Z2670 20),Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4439 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5602 u96 96),Z1076,Z1076⟩,⟨Z2136,Z7697,Z2136,Z2136⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4703,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1450,Z5821,Z1450,Z1450⟩,Z2348,Z3469⟩,⟨⟨Z599,Z4929,Z599,Z599⟩,⟨(R u100 Z1754 100),Z6854,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2503,Z3733⟩,⟨⟨(R u71 Z748 71),Z5258,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1945,Z7241,Z1945,Z1945⟩,(R u117 Z2755 117),(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4523,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5633 u96 96),Z1129,Z1129⟩,⟨(R u107 Z2216 107),(R Z7747 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z365 71),(R Z4777 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1520 62),Z6057,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2388 126),Z3528⟩,⟨⟨Z647,(R Z4983 u96 96),Z647,Z647⟩,⟨(R u100 Z1846 100),Z6931,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u121 (R u117 Z2551 117) 121),Z3778⟩,⟨⟨Z799,(R Z5289 u120 120),Z799,Z799⟩,⟨Z1975,Z7340,Z1975,Z1975⟩,(R u62 Z2792 62),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z909 82),Z5532,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u71 Z2021 71),Z7436,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2888⟩,⟨⟨Z293,Z4624,Z293,Z293⟩,⟨(R u20 Z1183 20),Z5732,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R (R Z2267 u36 36) u43 43),Z3359⟩,⟨⟨Z455,(R (R Z4836 u76 76) u96 96),Z455,Z455⟩,⟨(R u65 Z1689 65),Z6744,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2454,Z3633⟩,⟨⟨Z687,Z5030,Z687,Z687⟩,⟨(R u100 Z1866 100),Z7016,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2640,Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5566,Z1023,Z1023⟩,⟨(R Z2080 u120 120),(R Z7594 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z320 71),Z4667,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1254 57),Z5769,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2319 u61 61),Z3430⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4886 u76 76) u120 120),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1735 u36 36),(R Z6808 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2488,Z3689⟩,⟨⟨(R u7 Z719 7),Z5229,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1919,Z7103,Z1919,Z1919⟩,Z2677,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4446 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5609 u96 96),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2157,Z7711,Z2157,Z2157⟩,Z3116⟩,⟨⟨(R u7 Z337 7),(R Z4724 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1471 u61 61),(R Z5829 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u62 Z2358 62),Z3475⟩,⟨⟨Z620,(R Z4934 u120 120),Z620,Z620⟩,⟨Z1765,Z6911,Z1765,Z1765⟩,Z2507,Z3739⟩,⟨⟨Z761,Z5263,Z761,Z761⟩,⟨Z1954,(R Z7253 u28 28),Z1954,Z1954⟩,(R u117 Z2764 117),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4531,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5640 u96 96) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2224 107),(R Z7768 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4782 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u63 Z1563 63),Z6273,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u126 Z2394 126),Z3534⟩,⟨⟨Z652,(R (R Z4988 u96 96) u120 120),Z652,Z652⟩,⟨(R u100 Z1850 100),Z6965,(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R Z2584 u18 18),Z3784⟩,⟨⟨(R Z808 u96 96),(R Z5295 u120 120),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1984 7),Z7348,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2815 126),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z924 20),Z5537,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2044,(R Z7449 u28 28),Z2044,Z2044⟩,(R Z2902 u64 64)⟩,⟨⟨Z298,(R Z4639 u120 120),Z298,Z298⟩,⟨(R u20 Z1193 20),Z5738,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u107 (R u100 Z2273 100) 107),Z3376⟩,⟨⟨(R u90 Z476 90),(R (R Z4856 u76 76) u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2463,Z3644⟩,⟨⟨Z696,Z5037,Z696,Z696⟩,⟨(R u100 Z1870 100),Z7027,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2658,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4411 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1054,Z5572,Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z7663,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z325 71),(R Z4683 u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u91 Z1373 91),(R Z5776 u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2332,Z3446⟩,⟨⟨Z551,(R Z4892 u76 76),Z551,Z551⟩,⟨Z1743,Z6835,Z1743,Z1743⟩,Z2493,Z3696⟩,⟨⟨(R u7 Z725 7),(R Z5236 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1928,Z7141,Z1928,Z1928⟩,Z2694,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4451 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z5614 u96 96) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2171,Z7717,Z2171,Z2171⟩,(R (R Z3120 u122 122) u123 123)⟩,⟨⟨(R u7 Z341 7),(R Z4744 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5840 u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R u62 Z2365 62),Z3503⟩,⟨⟨Z629,Z4969,Z629,Z629⟩,⟨(R Z1791 u43 43),(R Z6922 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2535 121),Z3754⟩,⟨⟨Z772,Z5270,Z772,Z772⟩,⟨Z1960,(R Z7322 u28 28),Z1960,Z1960⟩,(R (R u117 Z2770 117) u125 125),(R Z4026 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4543 u120 120),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5650 u96 96) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2233 107),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z4818 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1609,Z6718,Z1609,Z1609⟩,(R u63 Z2409 63),Z3594⟩,⟨⟨Z663,Z5005,Z663,Z663⟩,⟨(R u100 Z1854 100),Z6973,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u82 Z2593 82),Z3823⟩,⟨⟨(R u1 Z828 1),Z5301,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1992 7),(R Z7357 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z2830 63),Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29254 ok29254)
