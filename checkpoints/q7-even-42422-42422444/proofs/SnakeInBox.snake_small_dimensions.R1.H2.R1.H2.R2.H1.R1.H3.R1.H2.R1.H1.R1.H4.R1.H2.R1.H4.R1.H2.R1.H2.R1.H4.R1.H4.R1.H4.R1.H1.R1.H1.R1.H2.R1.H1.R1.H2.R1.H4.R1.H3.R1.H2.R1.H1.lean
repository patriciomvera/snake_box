import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s38716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375405) (lf 999917876880851032) (lf 90117)) (node (lf 56628540203047) (lf 1026937269984591883) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027664488512367419458) (lf 954857684640202796) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 6913024067) (lf 765688907835981836) (lf 6913024067) (lf 6913024067))) (node (node (lf 95118293082253) (lf 3244383) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 7896161326730020814902) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030076604459) (lf 720658409120333846) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 945853788618670227) (lf 123154362793995) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11437512784544503578646) (lf 1026906483658653724) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 65426780905495) (lf 1053954470104891456) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023635) (lf 747685504442744864) (lf 2023635) (lf 2023635))) (node (node (lf 6375858207) (lf 136348502523944) (lf 6375858207) (lf 6375858207)) (node (lf 105015844192414) (lf 954857684640038952) (lf 105015844192414) (lf 105015844192414)) (node (lf 120960373571738) (lf 9150611997831264501844) (lf 120960373571738) (lf 120960373571738)) (node (lf 3547567) (lf 855775194034716710) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3440955) (lf 972885277557784644) (lf 1204359)) (node (lf 1400875) (lf 10469310492) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 9150503889449974857772) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076771388835266596) (lf 7453376395475658784780) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 385035) (lf 3408231) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 15033172032) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 963872580610555962) (lf 16040714443) (lf 16040714443)) (node (lf 1071985919098699946) (lf 7305766419586253045782) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 819742003734659206) (lf 13422362635) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 7379517370382741323804) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 1117015860944044096) (lf 122609976533143) (lf 122609976533143)) (node (lf 974903) (lf 7969849211738563002400) (lf 974903) (lf 974903))) (node (node (lf 53330676293661) (lf 100059853537291) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 116553870213160) (lf 6644359235) (lf 6644359235)) (node (lf 14832804045) (lf 891789699885613068) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 855777393057972266) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 1071967769371213898) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 12482723880) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175202411205714526218) (lf 9150611975841031946284) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13208400238163494748198) (lf 101166210138132) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433759) (lf 3482023) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681310224) (lf 125358016593996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5839151123) (lf 8412634134196832010298) (lf 5839151123) (lf 5839151123)) (node (lf 15906676941) (lf 7305649328194964455450) (lf 15906676941) (lf 15906676941))) (node (node (lf 102815008776339) (lf 16644137080) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584825526706189451290) (lf 1008892084880932892) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332287332425) (lf 8412679177889687191624) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130777) (lf 7969759141945038684196) (lf 16712130777) (lf 16712130777))) (node (node (lf 2886000675) (lf 1053944574500093963) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 1026937269984591912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926440472734) (lf 855760899175251980) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195163) (lf 972878686393663536) (lf 3195163) (lf 3195163)))) (node (node (node (lf 145140367032336) (lf 3375437) (lf 145140367032336) (lf 145140367032336)) (node (lf 90673421238057828838834188) (lf 116559775957036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 954863182198341686) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 108857020432404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3375485) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 126458870415456) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400518164) (lf 9150593969139103825978) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105583) (lf 7453340374375221149722) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 1116978478555529244) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 8634031075386093895708) (lf 1564735) (lf 1564735)) (node (lf 1008925627905638600) (lf 8634085144969901506636) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 210014640652382) (lf 8781623046772594769956) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 88255274378863047984037892) (lf 954873077803057163) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7822239236948668891180) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 8191048000041778364428) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 891817192172601406) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155659) (lf 3522861) (lf 7969876249829001691198) (lf 155659)) (node (lf 10847144912193109418018) (lf 1026943869403299936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118211393167559) (lf 1035922479140831276) (lf 118211393167559) (lf 118211393167559)) (node (lf 15369789635) (lf 7453277316283856453644) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 3375457) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 112162668904506) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 8265105215404137693238) (lf 5436465227) (lf 5436465227)) (node (lf 13355929156955920744490) (lf 7010510428015306260502) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1243039678521843716) (lf 327691) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 105015777091751) (lf 6862963500321660567580) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748167) (lf 1026937269984591936) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 7305676353091263610912) (lf 1728691) (lf 1728691))) (node (node (lf 14966595743) (lf 94562295316491) (lf 14966595743) (lf 14966595743)) (node (lf 35738356260897) (lf 100059853537320) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321741) (lf 8634103164865969160278) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 7969876236634862157862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3162431) (lf 8781623064364780814404) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 10469507100) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933703852101) (lf 8486457131592242069548) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 8781559983183671934988) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593105864873607178) (lf 3359083) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040583343) (lf 16643981376) (lf 16040583343) (lf 16040583343)) (node (lf 44535523156041) (lf 1053944574500143162) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742765) (lf 7969876227838769135638) (lf 7315742765) (lf 7315742765))) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 8486322014807327686684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1117019159478976576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 7969876233336327274528) (lf 16712130791) (lf 16712130791))) (node (node (lf 87046201075363972919820304) (lf 963870381587218443) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 136347495432232) (lf 14161584323) (lf 14161584323)) (node (lf 53332690001999) (lf 12348989520) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178773) (lf 7453376411968333201450) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 14227767336) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 837769590544482358) (lf 13893214411) (lf 13893214411)) (node (lf 15504007335) (lf 891809487940616212) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187857) (lf 3473779) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 117661971955796) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 7896161328929044070458) (lf 14295916691) (lf 14295916691)) (node (lf 7449960551) (lf 7305658335394219212826) (lf 7449960551) (lf 7449960551))) (node (node (lf 6862900449933387776138) (lf 900805692213133323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 1116978477548437532) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691792317210438565960) (lf 9150593976835685220424) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956054201) (lf 855785095276511268) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11476967587) (lf 112155286831115) (lf 11476967587) (lf 11476967587)) (node (lf 97926090784102505085681668) (lf 1117010363385823272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 76971182817292) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326235) (lf 7305793455477668479024) (lf 3326235) (lf 3326235)))) (node (node (node (lf 352267) (lf 3178833) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 126455380754476) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140365) (lf 1035927976698970166) (lf 51132727140365) (lf 51132727140365)) (node (lf 16711999717) (lf 111056043720724) (lf 16711999717) (lf 16711999717))) (node (node (lf 1543675923) (lf 3473789) (lf 1543675923) (lf 1543675923)) (node (lf 12349489316) (lf 128658162139236) (lf 12349489316) (lf 12349489316)) (node (lf 990910679573217476) (lf 918844280247222336) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140753462198448) (lf 7453376403172240179226) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 120956816408716) (lf 102263909990440) (lf 120956816408716) (lf 120956816408716)) (node (lf 35738356211759) (lf 8486511165991677591580) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867454554312) (lf 9150611993433217990732) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018081) (lf 7305703377987562766374) (lf 17249018081) (lf 17249018081))) (node (node (lf 15369281699) (lf 1035937874518523976) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 837764092986343468) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942040) (lf 7969732107153134878732) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260711) (lf 891820490707484740) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 7969885257028256448574) (lf 548883)) (node (lf 1035927981061849222) (lf 1053965467167572064) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023109831) (lf 7822320301741961707564) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007331) (lf 101164465651724) (lf 15504007331) (lf 15504007331))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 9150593966940080570422) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962059) (lf 828759098526138390) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669479) (lf 7822194192156302082076) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610110881943) (lf 1008923970718318656) (lf 122610110881943) (lf 122610110881943)) (node (lf 958549) (lf 792721500716531744) (lf 958549) (lf 958549))) (node (node (lf 12819095703) (lf 954857684640038923) (lf 12819095703) (lf 12819095703)) (node (lf 11806208975238779502624) (lf 1116992771199516712) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6241755165) (lf 8486529217773582450784) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 8191246172719034187814) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3375425) (lf 972886377069412422) (lf 1597603)) (node (lf 102815948431523) (lf 117658213859356) (lf 102815948431523) (lf 102815948431523)) (node (lf 12101460473106039095364) (lf 8486466138791496826924) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1062975421309026468) (lf 82468740972564) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1433745) (lf 3506539) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 123158724870216) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553310987325458780586000) (lf 7896107285733515526202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13429720636300764741676) (lf 909809593470238742) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10404224882845128286218) (lf 15301640203) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 16644513974) (lf 7822257242551085383708) (lf 16644513974) (lf 16644513974)) (node (lf 9076798001593970114710) (lf 8265060189303468556360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 972865486348484640) (lf 16577781943) (lf 16577781943))) (node (node (lf 1008894837821505680) (lf 102258876825611) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235342531) (lf 1026930672914726952) (lf 15235342531) (lf 15235342531)) (node (lf 6510338079) (lf 675616911396077580) (lf 6510338079) (lf 6510338079)) (node (lf 3293461) (lf 7969903260431649685546) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 15435874344) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 7896044233139708969014) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 108863999754260) (lf 16577781959) (lf 16577781959))) (node (node (lf 5435957261) (lf 3408249) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 128657088397396) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 8634031091878768312378) (lf 1728707) (lf 1728707)) (node (lf 13503516619794991923246) (lf 7231889373497756303386) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 51129505521691) (lf 954848892238331932) (lf 51129505521691) (lf 51129505521691)) (node (lf 102816283967642) (lf 8412616103305648078876) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622509769) (lf 8265096220299510841420) (lf 123709622509769) (lf 123709622509769)) (node (lf 892989) (lf 7305766427282834440228) (lf 892989) (lf 892989))) (node (node (lf 12013854883) (lf 117653516058635) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1117015860944044072) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332555735073) (lf 6272568601973985820684) (lf 53332555735073) (lf 53332555735073)) (node (lf 3490077) (lf 891809488611885104) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1400971) (lf 3342673) (lf 1400971) (lf 1400971)) (node (lf 130304007577765) (lf 12214337590) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947084) (lf 7822320307239519846454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16711999689) (lf 5903651740395191353366) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (node (lf 120960776315076) (lf 1035937872303685696) (lf 120960776315076) (lf 120960776315076)) (node (lf 974947) (lf 7969903251635556663322) (lf 974947) (lf 974947))) (node (node (lf 2214846487) (lf 116557292929064) (lf 2214846487) (lf 2214846487)) (node (lf 4362592287) (lf 8634103132980131954716) (lf 4362592287) (lf 4362592287)) (node (lf 14832722075) (lf 8412679184486756958292) (lf 14832722075) (lf 14832722075)) (node (lf 3195139) (lf 882806693175001126) (lf 3195139) (lf 3195139))) (node (node (lf 15369281669) (lf 1117002667811340360) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 7896044227642150830124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564909216) (lf 7453232280287582666764) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457321) (lf 108863999836230) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 8781623061066245931070) (lf 1138821)) (node (lf 2751782949) (lf 1053967664244621323) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 8265060173910305767468) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069))) (node (node (lf 139275) (lf 3457381) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 13422362688) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 9150639002936354357302) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690250) (lf 855785094336987158) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1252047979033116695) (lf 12483387450) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 100617327796375) (lf 8633850931400998748188) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976631495) (lf 1117010363385823296) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 972878685319921696) (lf 8121147479) (lf 8121147479))) (node (node (lf 35736342749213) (lf 1035922481355735084) (lf 35736342749213) (lf 35736342749213)) (node (lf 4765294659) (lf 954865381221548072) (lf 4765294659) (lf 4765294659)) (node (lf 1810589) (lf 9150639026026098540640) (lf 1810589) (lf 1810589)) (node (lf 3293453) (lf 8781623047872106397734) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3506497) (lf 8781623065464292442182) (lf 172037)) (node (lf 129204361715875) (lf 128653330300956) (lf 129204361715875) (lf 129204361715875)) (node (lf 14564270277) (lf 8634085127377715462188) (lf 14564270277) (lf 14564270277)) (node (lf 61029808136231) (lf 87966299193364) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 3244399) (lf 1695883) (lf 1695883)) (node (lf 35737416572945) (lf 136352864600136) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 15906726061) (lf 8781623039076013375510) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671595675) (lf 15704342539) (lf 10671595675) (lf 10671595675)) (node (lf 32439015923739) (lf 900805692213428252) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 8412670170690432434248) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583256) (lf 828753601907441700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 123156108116112) (lf 963872580610506763) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 1026932871938015272) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 747674506507747340) (lf 15101321431) (lf 15101321431)) (node (lf 3277079) (lf 8781623050071129653290) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4899282961) (lf 3244363) (lf 4899282961) (lf 4899282961)) (node (lf 33538393350157) (lf 102266124582956) (lf 33538393350157) (lf 33538393350157)) (node (lf 8634004080183119200394) (lf 8633913996089433210934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143526567) (lf 972881979022753812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3506553) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (node (lf 51133264076869) (lf 9150548933142830039098) (lf 51133264076869) (lf 51133264076869)) (node (lf 131407411994831) (lf 8781415875692177211418) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 33537319477261) (lf 1008892084880637963) (lf 33537319477261) (lf 33537319477261)) (node (lf 4094124061) (lf 8486421093999130017820) (lf 4094124061) (lf 4094124061)) (node (lf 136904298930389) (lf 9150539935839179931724) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105565) (lf 7969885242734605287460) (lf 2105565) (lf 2105565))) (node (node (lf 8338730055520019054755) (lf 126452897726528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 6863008545114027376684) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738332016672) (lf 6272586616372495335436) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 972874282441506864) (lf 3244321) (lf 3244321)))) (node (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693907620) (lf 117659958689846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130305886871693) (lf 9150485880549023481910) (lf 130305886871693) (lf 130305886871693)) (node (lf 136354878750920) (lf 7305604289999667413014) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 12013723795) (lf 3539327) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 85766202261532) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106488855) (lf 963882476215304256) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 6272640670563140157472) (lf 811059) (lf 811059))) (node (node (lf 4228112411) (lf 125351036780555) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 837764092583575592) (lf 105015911309487) (lf 105015911309487)) (node (lf 14161633435) (lf 8634085149367948017748) (lf 14161633435) (lf 14161633435)) (node (lf 3260675) (lf 972878685722574886) (lf 3260675) (lf 3260675))) (node (node (lf 30239724216359) (lf 1026932871938015243) (lf 30239724216359) (lf 30239724216359)) (node (lf 56629748359235) (lf 8633913990591875072044) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181475939) (lf 7010528436916257636364) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 1071967774337515594) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 1071975470918910040) (lf 155653)) (node (lf 10846928735012546469922) (lf 1053958868151468043) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12027736546106405347394) (lf 963864884029161516) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7181459523) (lf 7969759128750899150860) (lf 7181459523) (lf 7181459523))) (node (node (lf 112710479126669) (lf 3277151) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (node (lf 8707854107422429315212) (lf 8265096208204882935862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355938164705535475786) (lf 7305649325995941199894) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1243008891726479364) (lf 10470088732) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11437512784544503480342) (lf 1035913683047612444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038939215151174) (lf 1117004865827602496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023603) (lf 8191102054232423186464) (lf 2023603) (lf 2023603))) (node (node (lf 10805829787) (lf 136347495235595) (lf 10805829787) (lf 10805829787)) (node (lf 105015844126878) (lf 1008900880973791272) (lf 105015844126878) (lf 105015844126878)) (node (lf 122059885199514) (lf 8634112170965712289876) (lf 122059885199514) (lf 122059885199514)) (node (lf 3383707) (lf 7969849215037097885734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3473723) (lf 999906875724660804) (lf 1335431)) (node (lf 58827831877675) (lf 94568469331996) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852103) (lf 7896161321232462676012) (lf 48933703852103) (lf 48933703852103)) (node (lf 13134604257418382180388) (lf 891789697402585100) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 15301640256) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 1008908577555349562) (lf 14966972615) (lf 14966972615)) (node (lf 1941613) (lf 7969849206241004863510) (lf 1941613) (lf 1941613))) (node (node (lf 963857191810515078) (lf 13422911560) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7010591510958326464662) (lf 7527091322972686172188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804653068439) (lf 1035953265466703936) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798679) (lf 8191210140623480274976) (lf 7986798679) (lf 7986798679))) (node (node (lf 53330676293649) (lf 900819990092513334) (lf 53330676293649) (lf 53330676293649)) (node (lf 97322144410151951708749891) (lf 123151745286184) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832803997) (lf 7852392468) (lf 14832803997) (lf 14832803997)) (node (lf 3260687) (lf 8191210146121038413866) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 999917870841004112) (lf 4630618117)) (node (lf 8633913991695816810634) (lf 524328) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 8634112148975479734316) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13208400242012120989734) (lf 891803990382395412) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695903) (lf 3359091) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 126457528238156) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 8486421110491804434490) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 6272640667264605274138) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579283) (lf 774704900767711243) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 1026906483658850332) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 9150548940839411433544) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130745) (lf 828759099465662500) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422871587) (lf 1116994970222805003) (lf 3422871587) (lf 3422871587)) (node (lf 55530505183301) (lf 1117009263874179112) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 882782497342128140) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 7305766433879904206896) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138699) (lf 3391821) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307602444) (lf 117659287601196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 963870381587300406) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805189808295) (lf 972886377069330452) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 3391869) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 128657893703776) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530437) (lf 8634103149472806371386) (lf 119311307530437) (lf 119311307530437)) (node (lf 1958065) (lf 8781505947684724785178) (lf 1958065) (lf 1958065))) (node (node (lf 121506840682637) (lf 1116978477548142603) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 9150539909450900865052) (lf 35738356244535) (lf 35738356244535)) (node (lf 1117015867454570708) (lf 9150593979034708475980) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 210014640652350) (lf 828755801064947750) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10773348921001831055364) (lf 963880280480464968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 8264961094718503436332) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490593) (lf 7305631306099873546252) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162407) (lf 909831590682116158) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3178801) (lf 8781532989073698357310) (lf 286731)) (node (lf 127005875298467) (lf 1026943867054456843) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023060679) (lf 1053936877918748716) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369789603) (lf 792710505600253964) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552835717) (lf 3408225) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 8412724203990356328502) (lf 5436465223) (lf 5436465223)) (node (lf 13355938164155175485482) (lf 7305658333195195957270) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1237015) (lf 1138728) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 774704902110019612) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748119) (lf 1035944469373550656) (lf 119311441748119) (lf 119311441748119)) (node (lf 135255098540210) (lf 7453250305681208459296) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10671579287) (lf 900814492534374444) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 918834384642424872) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 9150611998930776129622) (lf 6510321693) (lf 6510321693)) (node (lf 3260681) (lf 7453376409769309945894) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3244351) (lf 909835981749305414) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 109961632350236) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416069) (lf 8634031084182186917932) (lf 5436416069) (lf 5436416069)) (node (lf 15906676933) (lf 8191327223218675843084) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187979) (lf 3391851) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 1116994970222854202) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315693645) (lf 7453376400973216923670) (lf 7315693645) (lf 7315693645))) (node (node (lf 1269787) (lf 15033491552) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 837755296893321244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 1117021358502264896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 891800692518862880) (lf 16712130775) (lf 16712130775))) (node (node (lf 10625756967207516225552) (lf 1008906381149601846) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 15235326147) (lf 918844280247222312) (lf 15235326147) (lf 15235326147)) (node (lf 6510338135) (lf 909831586185822270) (lf 6510338135) (lf 6510338135)) (node (lf 3195157) (lf 891806190077001770) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 14362001448) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 7379535399074901999670) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577847527) (lf 96762392346644) (lf 16577847527) (lf 16577847527))) (node (node (lf 139277) (lf 3506547) (lf 139277) (lf 139277)) (node (lf 3959873587) (lf 123159530176596) (lf 3959873587) (lf 3959873587)) (node (lf 1761491) (lf 8265096210403906191418) (lf 1761491) (lf 1761491)) (node (lf 7449960495) (lf 8191102050933888303130) (lf 7449960495) (lf 7449960495))) (node (node (lf 1286173) (lf 918820090991050763) (lf 1286173) (lf 1286173)) (node (lf 104466155454634) (lf 7527172387765978988572) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709622509781) (lf 9150620998433449492552) (lf 123709622509781) (lf 123709622509781)) (node (lf 16711884985) (lf 891813892295540772) (lf 16711884985) (lf 16711884985))) (node (node (lf 12013838499) (lf 112159514787904) (lf 12013838499) (lf 12013838499)) (node (lf 97926681079912863791333380) (lf 1026943867054456872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 972854491231715340) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 882802289357127728) (lf 3375389) (lf 3375389)))) (node (node (node (lf 614411) (lf 3211601) (lf 614411) (lf 614411)) (node (lf 130303739125925) (lf 128654404042796) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162573) (lf 1053942375476887606) (lf 59928820162573) (lf 59928820162573)) (node (lf 15504023753) (lf 118753162035220) (lf 15504023753) (lf 15504023753))) (node (node (lf 1812111379) (lf 3506557) (lf 1812111379) (lf 1812111379)) (node (lf 1507506) (lf 136354743648356) (lf 1507506) (lf 1507506)) (node (lf 120960776315090) (lf 954873077803057216) (lf 120960776315090) (lf 120960776315090)) (node (lf 974965) (lf 891797393983979546) (lf 974965) (lf 974965))) (node (node (lf 120957017759884) (lf 109960223064104) (lf 120957017759884) (lf 120957017759884)) (node (lf 35738356211743) (lf 8634085118581622439964) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967087307) (lf 8634112166567665778764) (lf 14967087307) (lf 14967087307)) (node (lf 2105569) (lf 7969786164642314584102) (lf 2105569) (lf 2105569))) (node (node (lf 11611185285) (lf 1053952273028038728) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 7379535393577343860780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764448) (lf 6272640659568023879692) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309863) (lf 107764488208452) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3359031) (lf 972881979022901310) (lf 548899)) (node (lf 1035927981531652230) (lf 1053965465221333003) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 8265042159511796252716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772442819) (lf 7305766414088694906892) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046280383705464964) (lf 3375461) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 8486529194683838267446) (lf 6375989323) (lf 6375989323)) (node (lf 131407411962027) (lf 7010555464011580047382) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1252030385236402194) (lf 12214255627) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 135802102669463) (lf 8264916049926136627228) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415303) (lf 1026938369496236096) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 1008900883591462956) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 102258876825640) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843421) (lf 8634103170363527299168) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 972868784883367974) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 999907975236288582) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 123155772080156) (lf 129204227498147) (lf 129204227498147)) (node (lf 119310502125765) (lf 8634040091381441675308) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 972859988789870612) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 3539307) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396576851988690042896) (lf 8265042167208377647162) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1941739) (lf 972859988790345750) (lf 1941739) (lf 1941739))) (node (node (lf 10404224882845061103626) (lf 15436144742) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8486421118188385828936) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1071944679627030560) (lf 16577650871) (lf 16577650871))) (node (node (lf 123156108132508) (lf 918836583665713163) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161633475) (lf 1117002666804314152) (lf 14161633475) (lf 14161633475)) (node (lf 6376054863) (lf 693631310173995020) (lf 6376054863) (lf 6376054863)) (node (lf 3162391) (lf 972870983906623530) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 15704342568) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 8264979114614571089974) (lf 13893198019) (lf 13893198019)) (node (lf 16577781927) (lf 12348686356) (lf 16577781927) (lf 16577781927))) (node (node (lf 270353) (lf 3424633) (lf 270353) (lf 270353)) (node (lf 3959840787) (lf 136353669906516) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 9150539925943575281722) (lf 1728659) (lf 1728659)) (node (lf 16040943847) (lf 765696604417376282) (lf 16040943847) (lf 16040943847))) (node (node (lf 15944730714125) (lf 963856091224653852) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 7822338307344378200092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904298930391) (lf 8412670172889455689804) (lf 136904298930391) (lf 136904298930391)) (node (lf 761917) (lf 855774094523088932) (lf 761917) (lf 761917))) (node (node (lf 15235080355) (lf 123154362794048) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1035953265466703912) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 7305586270103599759372) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522845) (lf 7969885249331675054128) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1663115) (lf 3375445) (lf 1663115) (lf 1663115)) (node (lf 130304007577741) (lf 109963377180726) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 7896107283534492270646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2040037) (lf 6272586621870053474326) (lf 2040037) (lf 2040037))) (node (node (lf 3422740499) (lf 3408255) (lf 3422740499) (lf 3422740499)) (node (lf 34638307680295) (lf 774704900767809564) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 1053952271081603136) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 8781650062872800903194) (lf 974931) (lf 974931))) (node (node (lf 4228128799) (lf 116553870016523) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148527) (lf 8634112140179386712092) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967005387) (lf 9150548947436481200212) (lf 14967005387) (lf 14967005387)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 954875280517398604) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 8264979109117012951084) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214430691488) (lf 747674509326467084) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3522857) (lf 972886383511928902) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 891820483728162884) (lf 1204357)) (node (lf 3288670247) (lf 1117018059967332363) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 8412634126500250615852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426180) (lf 7453367388276404027404) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 13690830912) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 900822184887844922) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458690218) (lf 891813891356016662) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10256777044239291965458) (lf 1105984) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015642742935) (lf 9150359765465805717532) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631447) (lf 1026943867054456896) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 7305766425083811184672) (lf 8121147447) (lf 8121147447))) (node (node (lf 53328528793629) (lf 1053936877918584843) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 1008908577555300392) (lf 5033730115) (lf 5033730115)) (node (lf 15101305045) (lf 8634112179761805312100) (lf 15101305045) (lf 15101305045)) (node (lf 3326221) (lf 7305703380186586021930) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3522881) (lf 8781650087062056714310) (lf 303109)) (node (lf 129205167055019) (lf 136349911810076) (lf 129205167055019) (lf 129205167055019)) (node (lf 118760746303684) (lf 9150593961442522431532) (lf 118760746303684) (lf 118760746303684)) (node (lf 65427854647335) (lf 972865486348091412) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302663) (lf 3285391) (lf 1302663) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 116561923440716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 7822338323837052616762) (lf 5839167571) (lf 5839167571)) (node (lf 1941733) (lf 6272613645666841002010) (lf 1941733) (lf 1941733))) (node (node (lf 102814874558611) (lf 15704612970) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584834534455804051498) (lf 918820090991345692) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332287348809) (lf 8486457146985404858440) (lf 53332287348809) (lf 53332287348809)) (node (lf 206716307161204) (lf 7305658340891777351716) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 1335331) (lf 1335331)) (node (lf 42336097181763) (lf 1035940071326973992) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321423) (lf 765688905285664780) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 855785096081817648) (lf 3293463) (lf 3293463)))) (node (node (node (lf 145138219352068) (lf 3260747) (lf 145138219352068) (lf 145138219352068)) (node (lf 90671650296583557193433100) (lf 11543248940) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 9150422830154240180278) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 891820483057057812) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 3539321) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 128657222615126) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 8412724206189379584058) (lf 48933972254741) (lf 48933972254741)) (node (lf 131407411994799) (lf 7305703371390492999706) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 51129505521677) (lf 1008892087766876188) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362575917) (lf 8265096193911231774748) (lf 4362575917) (lf 4362575917)) (node (lf 136903762026697) (lf 8265105227498765598796) (lf 136903762026697) (lf 136903762026697)) (node (lf 1941725) (lf 972867685371740196) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 128649974513675) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 819749694476828716) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944727638820388896) (lf 7010456379322219577356) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277089) (lf 8191327243009885143088) (lf 3277089) (lf 3277089)))) (node (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907596) (lf 123157516910646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 7822338321638029361206) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 828750302432985110) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 1105931) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 918820090991149084) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232641470535) (lf 1008918473160097856) (lf 52232641470535) (lf 52232641470535)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 6375596059) (lf 126453166161960) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 94562295316520) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060556353738) (lf 9150593983432754987092) (lf 122060556353738) (lf 122060556353738)) (node (lf 3318163) (lf 999900283486847014) (lf 3318163) (lf 3318163))) (node (node (lf 56628003282983) (lf 1053954470104891403) (lf 56628003282983) (lf 56628003282983)) (node (lf 47834058006599) (lf 9150422824656682041388) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778806339) (lf 7231889365801174908940) (lf 6778806339) (lf 6778806339)) (node (lf 3260715) (lf 118759604551760) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 7305793463174249873470) (lf 286725)) (node (lf 10847144907794660253730) (lf 1008923973335646294) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 12027736550504854519879) (lf 1008900880973955116) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15504023779) (lf 7231916387398939181068) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3318163) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719399) (lf 12482773050) (lf 3288719399) (lf 3288719399)) (node (lf 1062970472097415308) (lf 8412670160794827784246) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13355938164705535475754) (lf 738672807629848598) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 10182981046450943836164) (lf 10469212171) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 1116978477548240924) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151126) (lf 963886874261880896) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1859795) (lf 8781397864592202580000) (lf 1859795) (lf 1859795))) (node (node (lf 10805829783) (lf 819749693805658123) (lf 10805829783) (lf 10805829783)) (node (lf 105015575691422) (lf 1116987273641295912) (lf 105015575691422) (lf 105015575691422)) (node (lf 1810525) (lf 9150639019429028773972) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 7305793449980110340134) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1071964470836330564) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 100066027552796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416071) (lf 8265096202707324796972) (lf 5436416071) (lf 5436416071)) (node (lf 15369789637) (lf 7969885229540465754124) (lf 15369789637) (lf 15369789637))) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 15435874368) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1026922976333267002) (lf 16040714439) (lf 16040714439)) (node (lf 7315742821) (lf 7305793441184017317910) (lf 7315742821) (lf 7315742821))) (node (node (lf 963870385950048390) (lf 13691314252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 7822239228152575868956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1053967664244621376) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625612834976808796176) (lf 918834384642424843) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13356277955) (lf 125351036977192) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 101166210785318) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 8781505956480817807402) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1071975465952673872) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 13422362664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094859710474) (lf 9150620983040286703660) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16040911075) (lf 91264834125844) (lf 16040911075) (lf 16040911075))) (node (node (lf 1695919) (lf 3391859) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 128656551526476) (lf 11879686289) (lf 11879686289)) (node (lf 1745107) (lf 8633995063081749282874) (lf 1745107) (lf 1745107)) (node (lf 15906480301) (lf 828753601236353050) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550660251) (lf 837755296490422283) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 1035913683047809052) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865737) (lf 8486511190180933402696) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 7305703376888051138596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6644097059) (lf 109960223064128) (lf 6644097059) (lf 6644097059)) (node (lf 55531042054213) (lf 1008923970718318632) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051161) (lf 891789696731086860) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277083) (lf 855780691592855600) (lf 3277083) (lf 3277083)))) (node (node (node (lf 106507) (lf 3457357) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1008906378532094006) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870067985174806694) (lf 999907975236206612) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96767761850508) (lf 3416479) (lf 96767761850508) (lf 96767761850508)) (node (lf 12550824083) (lf 136354475212896) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785989) (lf 9150620990736868098106) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941681) (lf 7305793443383040573466) (lf 1941681) (lf 1941681))) (node (node (lf 120957017759898) (lf 100059182333963) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738356244527) (lf 8486466129995403804700) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117012018962530504) (lf 8486529206778466173004) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 210014640521278) (lf 7305676356389798494246) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11611185315) (lf 1008916276754251848) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 8486322023603420708908) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 720652911562194956) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211559) (lf 104465953325118) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 7453376422963449479230) (lf 548875)) (node (lf 819750800901554310) (lf 1026943869671735392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 1116987273641459756) (lf 118211393151171) (lf 118211393151171)) (node (lf 15772475619) (lf 7969786150348663422988) (lf 15772475619) (lf 15772475619))) (node (node (lf 112711552966797) (lf 3440993) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 8486511180285328752694) (lf 6376005711) (lf 6376005711)) (node (lf 131407546245323) (lf 747680006884605974) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 30238650327059) (lf 11543830572) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505339063) (lf 7379472334386467536924) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610110881991) (lf 1053958868151468096) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 765699902952259616) (lf 991349) (lf 991349))) (node (node (lf 12819095707) (lf 900814488306286603) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047702576) (lf 954863182198259752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820749) (lf 8634112172065223917654) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 891803991053746214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3309887) (lf 8191264204709729747014) (lf 1335443)) (node (lf 102816082665643) (lf 112160655638556) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286981) (lf 9150539918246993887276) (lf 5973286981) (lf 5973286981)) (node (lf 15906676901) (lf 8781623033578455236620) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 53331750395977) (lf 7527172404258653405242) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315693613) (lf 891795194960723990) (lf 7315693613) (lf 7315693613))) (node (node (lf 85231410240267290920763402) (lf 15033171979) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 7379535384781250838556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 7822338331533634011208) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 7969885240535582031904) (lf 16712130743) (lf 16712130743))) (node (node (lf 123705863938193) (lf 1008906378532012043) (lf 123705863938193) (lf 123705863938193)) (node (lf 13624729795) (lf 954873077803057192) (lf 13624729795) (lf 13624729795)) (node (lf 53332690001951) (lf 104461457031230) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227925) (lf 7969885246033140170794) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 15033172008) (lf 33538393350187) (lf 33538393350187)) (node (lf 13758980291) (lf 7527109351664846848054) (lf 13758980291) (lf 13758980291)) (node (lf 16040911047) (lf 972874282441244692) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731789) (lf 3252619) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 125358553464916) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 8412670162993851039802) (lf 14430134467) (lf 14430134467)) (node (lf 7449927759) (lf 828755800259641370) (lf 7449927759) (lf 7449927759))) (node (node (lf 18143888236565) (lf 918820095219302428) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155454618) (lf 7822320292945868685340) (lf 104466155454618) (lf 104466155454618)) (node (lf 119311441764553) (lf 9150639012831959007304) (lf 119311441764553) (lf 119311441764553)) (node (lf 1153058410315055288) (lf 101166076264484) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 15235063971) (lf 116553870213131) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 1035951066443415592) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 999876089398591500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391773) (lf 7969876242132420296752) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155211) (lf 3244369) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 136350985551916) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132458639373) (lf 1116992771199598646) (lf 51132458639373) (lf 51132458639373)) (node (lf 2040039) (lf 122052099571732) (lf 2040039) (lf 2040039))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 1458340) (lf 128658296356966) (lf 1458340) (lf 1458340)) (node (lf 118761551708356) (lf 963880277192015936) (lf 118761551708356) (lf 118761551708356)) (node (lf 958563) (lf 7969885237237047148570) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 112159246352424) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 9150593952646429409308) (lf 4362592311) (lf 4362592311)) (node (lf 14967087259) (lf 9150639015030982262860) (lf 14967087259) (lf 14967087259)) (node (lf 3162371) (lf 8781442903887011250214) (lf 3162371) (lf 3162371))) (node (node (lf 15369347237) (lf 1053952271081603083) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 7527109346167288709164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 828753600296828940) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326247) (lf 972885284000301124) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408183) (lf 999903577189777470) (lf 9518817198302440800260)) (node (lf 8486322024707295297670) (lf 1117015861950873696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442787) (lf 7453340366678639755276) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980976582794) (lf 3391845) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 128655343566906) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 9150611981338590085174) (lf 7449731147) (lf 7449731147)) (node (lf 131407411765419) (lf 7305703369191469744150) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1252047977422446610) (lf 12483354682) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 105015642841255) (lf 8412490002516081475612) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 1035945568885194816) (lf 119311441649815) (lf 119311441649815)) (node (lf 991351) (lf 891813892027105312) (lf 991351) (lf 991351))) (node (node (lf 14966841503) (lf 1008900880973791243) (lf 14966841503) (lf 14966841503)) (node (lf 1441187618913386528) (lf 900822184887795752) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810645) (lf 9150612004428334268512) (lf 1810645) (lf 1810645)) (node (lf 3244301) (lf 999890383050244134) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1071965570347958342) (lf 1089541)) (node (lf 129205167038635) (lf 125354795368476) (lf 129205167038635) (lf 129205167038635)) (node (lf 13490512069) (lf 8412724198492798189612) (lf 13490512069) (lf 13490512069)) (node (lf 61029808365639) (lf 909811792090447892) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1302667) (lf 3342701) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 126457259802696) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292496) (lf 8412616119798322495546) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906726117) (lf 999881586957221910) (lf 15906726117) (lf 15906726117))) (node (node (lf 87421711769747) (lf 15435874315) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064422427) (lf 8412553052910864777244) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117028512710705334) (lf 8191327234213792120864) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1008894837821505680) (lf 954865381221548043) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235375299) (lf 954875276826345512) (lf 15235375299) (lf 15235375299)) (node (lf 6376054815) (lf 720652908340871180) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 1071950177185169450) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 33538124898317) (lf 16643981352) (lf 33538124898317) (lf 33538124898317)) (node (lf 15772278987) (lf 8412553067204515938358) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 909831583300042772) (lf 15503777959) (lf 15503777959))) (node (node (lf 401425) (lf 3449251) (lf 401425) (lf 401425)) (node (lf 1499315) (lf 123159664394326) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 8412679170193105797178) (lf 1744981) (lf 1744981)) (node (lf 16040943823) (lf 7969759136447480545306) (lf 16040943823) (lf 16040943823))) (node (node (lf 33537051025421) (lf 963856087935844363) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575931) (lf 8265060165114212745244) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043081) (lf 8486457149184428113996) (lf 136903762043081) (lf 136903762043081)) (node (lf 1711431637323710524) (lf 7969849213937586257956) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12013887651) (lf 123151745286155) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 1117018059967332392) (lf 125908377182403) (lf 125908377182403)) (node (lf 12986944728738600517712) (lf 675616915288408076) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178785) (lf 8191246178216592326704) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1155085) (lf 3391829) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 112162400469046) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114897932) (lf 8265042165009354391606) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1876169) (lf 828747003898052630) (lf 1876169) (lf 1876169))) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 819740897712603164) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 1117002666804314176) (lf 52232775721031) (lf 52232775721031)) (node (lf 974899) (lf 7305649331493499338784) (lf 974899) (lf 974899))) (node (node (lf 6375612447) (lf 123154362794024) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 9150638988642703196188) (lf 4228341815) (lf 4228341815)) (node (lf 14967005339) (lf 8412724220483030745172) (lf 14967005339) (lf 14967005339)) (node (lf 3227907) (lf 909828290939273254) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 1008918475777507404) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8412553061706957799468) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 6494019602851450667020) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 999907981276201030) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7969885260326791331908) (lf 1335429)) (node (lf 3288670245) (lf 1053968765702455398) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 8486421102795223040044) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 882782498147827724) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 14227767360) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 918836583665762362) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458493610) (lf 101165136740374) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 524299) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 6863008536317934354460) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 1035951066443415616) (lf 118211661586583) (lf 118211661586583)) (node (lf 974951) (lf 7453340377673756033056) (lf 974951) (lf 974951))) (node (node (lf 53330676293663) (lf 1116987273641295883) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033746499) (lf 1053944574500093992) (lf 5033746499) (lf 5033746499)) (node (lf 15101305037) (lf 9150639028225121796196) (lf 15101305037) (lf 15101305037)) (node (lf 3162383) (lf 7969786166841337839658) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3547567) (lf 972888576092667978) (lf 565253)) (node (lf 129205167022243) (lf 11543085096) (lf 129205167022243) (lf 129205167022243)) (node (lf 1663051) (lf 8486529189186280128556) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219142) (lf 891802890870751252) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1433735) (lf 3309935) (lf 1433735) (lf 1433735)) (node (lf 11215841098488869093392) (lf 117661435084876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5704933443) (lf 7896125300132025040954) (lf 5704933443) (lf 5704933443)) (node (lf 1941709) (lf 7010483408616565243930) (lf 1941709) (lf 1941709))) (node (node (lf 10537361555) (lf 16644104312) (lf 10537361555) (lf 10537361555)) (node (lf 11584834534455804051482) (lf 954848888547180572) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769431) (lf 9150539933640156676168) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 7969741127546529169444) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2617548835) (lf 1026922976333217803) (lf 2617548835) (lf 2617548835)) (node (lf 55530236715075) (lf 963886874261880872) (lf 55530236715075) (lf 55530236715075)) (node (lf 14967038159) (lf 792710503452540940) (lf 14967038159) (lf 14967038159)) (node (lf 3326231) (lf 891813893100847152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 145140366835716) (lf 3293515) (lf 145140366835716) (lf 145140366835716)) (node (lf 90673421238059478307651620) (lf 109962706092076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921925) (lf 900819985864589366) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 107757508788244) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 136353804124246) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 8486511182484352008250) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1076488969238724782) (lf 101165405175834) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85837127663781805736280076) (lf 1026906483658555403) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362575901) (lf 8412670146501176623132) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930377) (lf 8412724216084984234060) (lf 136904298930377) (lf 136904298930377)) (node (lf 17181802716) (lf 999889283538616356) (lf 17181802716) (lf 17181802716))) (node (node (lf 24741763391493) (lf 136347495432203) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377215173) (lf 7379517379178834346028) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212121) (lf 7305604284502109274124) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326241) (lf 8781623053369664536624) (lf 3326241) (lf 3326241)))) (node (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 125356540198966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 8265060179407863906358) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030211084331) (lf 7010483406417541988374) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 12013756563) (lf 9060024331) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 954848888546983964) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 47834326425623) (lf 1026932871938015296) (lf 47834326425623) (lf 47834326425623)) (node (lf 13651122103079349665842) (lf 7305658338692754096160) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 4228112407) (lf 128649974317067) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 900814488306286632) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122060556353690) (lf 8486529211176512684116) (lf 122060556353690) (lf 122060556353690)) (node (lf 3350935) (lf 1071957877524906022) (lf 3350935) (lf 3350935))) (node (node (lf 56628540153895) (lf 1117004865827602443) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 900814488306450476) (lf 56630151028807) (lf 56630151028807)) (node (lf 6778806307) (lf 7305676342096147333132) (lf 6778806307) (lf 6778806307)) (node (lf 3309867) (lf 122058139484240) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 882809985938522174) (lf 548869)) (node (lf 10847144912193109426215) (lf 1053959967663112203) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736550504854511682) (lf 1026915279751872556) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772459235) (lf 7305703363693911605260) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 3342687) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 9150539923744552026166) (lf 1695823) (lf 1695823)) (node (lf 13355938164705535279146) (lf 828753600967917590) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1243039678052057092) (lf 1105960) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957911) (lf 6715389547731715719196) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110882003) (lf 1008922871206674496) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 7010528447911373914144) (lf 1859763) (lf 1859763))) (node (node (lf 12819112095) (lf 837764092583575563) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 837769590141796392) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 9150593984532266614870) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 882796791798988838) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8191327254005001420868) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286983) (lf 8412670155297269645356) (lf 5973286983) (lf 5973286983)) (node (lf 15369789605) (lf 7969903243938975268876) (lf 15369789605) (lf 15369789605))) (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 15704342592) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1035930175722225722) (lf 16040845519) (lf 16040845519)) (node (lf 7315742797) (lf 882787995705966614) (lf 7315742797) (lf 7315742797))) (node (node (lf 963870386419851398) (lf 14228185172) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651925142) (lf 8264961085922410414108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1117018059967332416) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 882793493264105504) (lf 7986667575) (lf 7986667575))) (node (node (lf 10625756950164884652048) (lf 954863182198259723) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13624713411) (lf 128649974513704) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 855777395541000234) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7969876238833885413418) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 13690830888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12175328513094792527882) (lf 9150638997438796218412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15504007367) (lf 972868784883023892) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600842271574581133446) (lf 3424627) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 136353133035596) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 9150503897146556252218) (lf 14295916739) (lf 14295916739)) (node (lf 1957999) (lf 7010510430214329516058) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 85766202163211) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1053928081825726492) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 8634085142770878251080) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018073) (lf 7969786163542802956324) (lf 17249018073) (lf 17249018073))) (node (node (lf 11208532131) (lf 109955995140107) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 1035945568885194792) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690051105) (lf 909804095509004300) (lf 53332690051105) (lf 53332690051105)) (node (lf 3293467) (lf 7969849220534656024624) (lf 3293467) (lf 3293467)))) (node (node (node (lf 221195) (lf 3490125) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 1026920777310011446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892581) (lf 1071965570347876372) (lf 1892581) (lf 1892581))) (node (node (lf 1204243) (lf 3441021) (lf 1204243) (lf 1204243)) (node (lf 12416606373) (lf 126459138850916) (lf 12416606373) (lf 12416606373)) (node (lf 121510599237829) (lf 9150639005135377612858) (lf 121510599237829) (lf 121510599237829)) (node (lf 2105521) (lf 7453367395972985421850) (lf 2105521) (lf 2105521))) (node (node (lf 990879889489084556) (lf 102258474024971) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592315) (lf 8412724189696705167388) (lf 4362592315) (lf 4362592315)) (node (lf 1117015867454570696) (lf 8634103159368411021388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2105593) (lf 828759099599880230) (lf 2105593) (lf 2105593))) (node (node (lf 125905692565667) (lf 1008916274136809483) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8633895976193365557292) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441441) (lf 738667310071709708) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 972881985465417790) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 891817185193279550) (lf 286739)) (node (lf 1035923583015338118) (lf 1035951068658057312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 7527172396562072010796) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007363) (lf 855785093665898508) (lf 15504007363) (lf 15504007363))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 8634085132875273601078) (lf 7449747535) (lf 7449747535)) (node (lf 130307900137643) (lf 7453250300183650320406) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 47830836371475) (lf 11543085067) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107859607) (lf 7527046286976412385308) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653084887) (lf 1117009263874179136) (lf 135804653084887) (lf 135804653084887)) (node (lf 958565) (lf 7305703374689027883040) (lf 958565) (lf 958565))) (node (node (lf 14966579355) (lf 918828887084204043) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047702560) (lf 1008906378532012072) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241820701) (lf 9150621006130030886998) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 7969885243834116915238) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8781560015069509140550) (lf 1597587)) (node (lf 129204361732267) (lf 116558702215196) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973352521) (lf 8265105209906579554348) (lf 5973352521) (lf 5973352521)) (node (lf 15369543845) (lf 891795194289242132) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 3457387) (lf 1302673) (lf 1302673)) (node (lf 26941189365801) (lf 117661166649416) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 7822320309438543102010) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315497005) (lf 7969885235038023893014) (lf 7315497005) (lf 7315497005))) (node (node (lf 10404098780955983101962) (lf 15301927012) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622839) (lf 7527109337371195686940) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061472918) (lf 7896125307828606435400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 909815091028377632) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521290514576) (lf 1035927978913873974) (lf 88521290514576) (lf 88521290514576)) (node (lf 14161600707) (lf 1008916274136809512) (lf 14161600707) (lf 14161600707)) (node (lf 6510338127) (lf 107759991914564) (lf 6510338127) (lf 6510338127)) (node (lf 3277077) (lf 909820588586516522) (lf 3277077) (lf 3277077)))) (node (node (node (lf 107763146522757) (lf 3342663) (lf 107763146522757) (lf 107763146522757)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 7822257256844736544822) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040911015) (lf 104465953177620) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473613) (lf 3375481) (lf 3288473613) (lf 3288473613)) (node (lf 3691405331) (lf 126458065109076) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 8486457139288823463994) (lf 14430134419) (lf 14430134419)) (node (lf 7449927727) (lf 7010528444612839030810) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143888236557) (lf 954848888546885643) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 8265042150715703230492) (lf 104466155389082) (lf 104466155389082)) (node (lf 136903762043093) (lf 7896161338824648720460) (lf 136903762043093) (lf 136903762043093)) (node (lf 893021) (lf 972878685588357156) (lf 893021) (lf 893021))) (node (node (lf 11476983971) (lf 116557561364544) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1053965465221333032) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332555800609) (lf 1071933684510261260) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473693) (lf 7453376415266868084784) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1269899) (lf 3260753) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947140) (lf 7527172402059630149686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1892553) (lf 130849266335764) (lf 1892553) (lf 1892553))) (node (node (lf 5570207763) (lf 3359103) (lf 5570207763) (lf 5570207763)) (node (lf 1507492) (lf 136354877866086) (lf 1507492) (lf 1507492)) (node (lf 120960574963908) (lf 1008916274136809536) (lf 120960574963908) (lf 120960574963908)) (node (lf 958515) (lf 8191246166121964421146) (lf 958515) (lf 958515))) (node (node (lf 2214846491) (lf 112155286634507) (lf 2214846491) (lf 2214846491)) (node (lf 4362592303) (lf 8486529180390187106332) (lf 4362592303) (lf 4362592303)) (node (lf 14832787659) (lf 8265105231896812109908) (lf 14832787659) (lf 14832787659)) (node (lf 3187075) (lf 855785095410728998) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1053952273296474184) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 7822257251347178405932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 7305658327697637818380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3424553) (lf 909835988728627270) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 8191327250706466537534) (lf 1106053)) (node (lf 26940786663461) (lf 1117015860944044043) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 7896125292435443646508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8634112179769926238370) (lf 7969849200743446724620) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7527046286980775231620) (lf 3424613) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 9150620988537844842550) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 792716003158392854) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1252047979033059346) (lf 12482723851) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 105015642841239) (lf 8486276978811053899804) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 1053959967663112256) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 101165807829024) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1026915279751708683) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 918836583665713192) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 9150621011627589025888) (lf 1810637) (lf 1810637)) (node (lf 3260685) (lf 8191327237512327004198) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3473729) (lf 8191327255104513048646) (lf 106501)) (node (lf 102816082649251) (lf 126454307012636) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270279) (lf 8486511174787770613804) (lf 14564270279) (lf 14564270279)) (node (lf 56631493189671) (lf 891800691847462932) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433739) (lf 3162479) (lf 1433739) (lf 1433739)) (node (lf 35737416605713) (lf 128656283091016) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632502259728) (lf 8633977048683239768122) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 15906726093) (lf 1071939182068891670) (lf 15906726093) (lf 15906726093))) (node (node (lf 102815008792731) (lf 15704580202) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576050203) (lf 8633913981795782049820) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 8265096218100487585864) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 8781623044573571514400) (lf 2039929) (lf 2039929))) (node (node (lf 123156108132496) (lf 954865384912748602) (lf 123156108132496) (lf 123156108132496)) (node (lf 8338874188302428700867) (lf 1008918473160097832) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393488019486) (lf 738667307118788620) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227927) (lf 8191327239711350259754) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4899282949) (lf 3195211) (lf 4899282949) (lf 4899282949)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 8486340043499488362550) (lf 15772246211) (lf 15772246211)) (node (lf 131407143526599) (lf 104458973855764) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 663569) (lf 3473785) (lf 663569) (lf 663569)) (node (lf 1532083) (lf 125358687682646) (lf 1532083) (lf 1532083)) (node (lf 51132995625029) (lf 8634040099078023069754) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 8191120065332397817882) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143888187405) (lf 1008892087498440732) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124077) (lf 8412634117704157593628) (lf 4094124077) (lf 4094124077)) (node (lf 123709622493385) (lf 8634031101774372962380) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105581) (lf 891802891542118436) (lf 2105581) (lf 2105581))) (node (node (lf 15235113123) (lf 125351036977163) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 1117021358502264872) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517664) (lf 5903651734897633214476) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211553) (lf 909823887121399856) (lf 3211553) (lf 3211553)))) (node (node (node (lf 42334217805837) (lf 3490133) (lf 42334217805837) (lf 42334217805837)) (node (lf 792728653582860428) (lf 116560447045686) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 8412616117599299239990) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040009) (lf 7010456384819777716246) (lf 2040009) (lf 2040009))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 837755296490520604) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 954875276826345536) (lf 52232775720983) (lf 52232775720983)) (node (lf 811091) (lf 738678305187987488) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 123151745089547) (lf 2080595991) (lf 2080595991)) (node (lf 96111964126363120197550110) (lf 819749693805658152) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14966939803) (lf 8486511196778003169364) (lf 14966939803) (lf 14966939803)) (node (lf 3252619) (lf 101166210482214) (lf 3252619) (lf 3252619))) (node (node (lf 30239321546787) (lf 1008918473160097803) (lf 30239321546787) (lf 30239321546787)) (node (lf 47833655337027) (lf 8486340038001930223660) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 111063023091786) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 8191246189211708604484) (lf 1597573)) (node (lf 1333091880732508196) (lf 1117021358502264843) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120453701) (lf 8633995055385167888428) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 7969876222341210996748) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 253963) (lf 3359079) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 14362001472) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 954865381221597242) (lf 14966972619) (lf 14966972619)) (node (lf 1062978719843958954) (lf 972878684648833046) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 819740898383806492) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068487) (lf 1053965465221333056) (lf 135804653068487) (lf 135804653068487)) (node (lf 974935) (lf 855771895499833376) (lf 974935) (lf 974935))) (node (node (lf 35736342732817) (lf 837769590141796363) (lf 35736342732817) (lf 35736342732817)) (node (lf 5570617411) (lf 112155286831144) (lf 5570617411) (lf 5570617411)) (node (lf 15101304989) (lf 76973665845260) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 101166478917674) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3457347) (lf 999910174259544138) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 12214255656) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829174300739) (lf 8634103141776224976940) (lf 58829174300739) (lf 58829174300739)) (node (lf 13208400242012121219110) (lf 90165322481684) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1695879) (lf 3342703) (lf 1695879) (lf 1695879)) (node (lf 11215908654132681342992) (lf 123158993305676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151171) (lf 8265060181606887161914) (lf 5839151171) (lf 5839151171)) (node (lf 1941677) (lf 7305631313796454940698) (lf 1941677) (lf 1941677))) (node (node (lf 12550643867) (lf 16643981323) (lf 12550643867) (lf 12550643867)) (node (lf 11584834534455803985946) (lf 963856087936139292) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 66526426882121) (lf 8265105225299742343240) (lf 66526426882121) (lf 66526426882121)) (node (lf 206716307144792) (lf 7305676355290286866468) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2885984291) (lf 1035930177937129530) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021443) (lf 1008922871206674472) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967038111) (lf 101164465160204) (lf 14967038111) (lf 14967038111)) (node (lf 3162395) (lf 101166881570864) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188989886728896516) (lf 3342667) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 90673421238059478307651596) (lf 112161729380396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 918834384642506806) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 909835981346619412) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715085) (lf 3219847) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 125359358771296) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 8634085135074296856634) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1958125) (lf 7305766421785276301338) (lf 1958125) (lf 1958125))) (node (node (lf 88521223397517) (lf 1053928081825431563) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094009373) (lf 8486457122796149047324) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843240136) (lf 8486511192379956658252) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 7449862207) (lf 8191327236412815376420) (lf 7449862207) (lf 7449862207))) (node (node (lf 55528357437477) (lf 918844280247222283) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345490649) (lf 693631313797922828) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 882809992917844030) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112709673787525) (lf 3162463) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693858444) (lf 126456051843126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970472097464516) (lf 8633995060882726027318) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 59930564976683) (lf 7305631311597431685142) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14161240211) (lf 117656804573195) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 1008892084880736284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 1035940071326974016) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023651) (lf 7453232291282698944544) (lf 2023651) (lf 2023651))) (node (node (lf 6375596055) (lf 128652189450280) (lf 6375596055) (lf 6375596055)) (node (lf 105015844192430) (lf 918828887084204072) (lf 105015844192430) (lf 105015844192430)) (node (lf 122060556288154) (lf 8634103163766457532500) (lf 122060556288154) (lf 122060556288154)) (node (lf 3514795) (lf 7305766428382346068006) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199971) (lf 1008922874092453972) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 918828887084367916) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181492323) (lf 7453250294686092181516) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 130854232637520) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p38716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c483247a385461b72054c7a301511df63be807c8f6f2c741b68b2a8f5f22ec3d747a181521e8446687b7232e044a8e2cb7b06ce2de28e1c64f041d467e42287848f3b02a48cf879c8ef701ac3bd91a2a2bf457c0d55199873a46628e0c70d07011f8e3f180a8a37f0a2c87250678b22419a8dec84710af237c42b51bb80e20a5c06351b981521e7446e878500be00148aa51b7858a031a88dc0a922360452424c0a90f3a1e8446e88cd0f0a21248dac05d198b001c2004cc3998a1b2466151b380a60a6406351b1885612c28d7d13d035546ae0bc8067235546b617b90fca35703c48d4c2f72275469e01b807ca34b1e243fc508f8436423a8d1c489073a46862128402a11f423c872519da33a02a28cfc8dd10d212ca8cec7a123371e2402f47a78f4e02a28ccc681088d465e178820ca32b1e2443651938f3a02a28c8c249057945568748204a11f423c16048c591ca231437e47eba2aa1faa5c3c367170d463e2e184b698a30db4628518d843200ec02d518b866e0dda406c789101946268718060a30f034c10d828521f946162e684b6a1fb448444287eb0406003c00290fca2431e343dd91208fc71f8c103518386ea26c28c0c249058d45fe88e87c2a203005405491010ee11ff644287fca20b01c4882506f8b9a41ba8bec051032614440914841919a2102427c82f109d1df63be80a88f3f1e7c054506f891a02a425b906f0f3945ee01c80d3029a45e602e87ab020545de8a88394a2eb03841635173a27a0692886c1c7221945c6065807900ba45be3c48794a2db03c40894225866e089286fc05321bd45ae14d8382a2d301a411250d58e1a43528b3c35b056a0e528b2c35522c70d9c1c6516191e6207e472881ea2bf44743ec515d91761fea8adc18d054a0e0a8acc871105e1e6a8abc7fd22ab22143cc515381c209bc163512b80da0384137912aa2a3234c41a514f83b60bb28a6c2990419452e39d91498eaa234447288e28fe323043f8477f8efe21da86fc29921bd435638a873a903b451440e88f121a9234e46a88d28f4b1e94054487591ca21d2864c38d219220728a3c71f0b561d928a2c2cb06ea0cf23d5c7ab11be1e1a875c051032243aa8a1c2270fef02a488087f68feb23743fa5141838218e4104513f919a1f9a89ec7d90f1323343c45135843644d289dc0a92236046a89cc8f1103944de0618386a26b00e402d479391be1e4a899c80b0579419e37e875520ce230a898c8ef0ec944be38690d111df1d5483388eea25b414c449512b8092023a88cc0690382448c11387e52227237c3fb47e3a2321f9a3bec79d11ba1e423bdc84f01521df43d3476f8fc61fac3b7877b0f0a213488951298f4202a23bbc0a90f3a1e843b787770f0a2124889d11300bd449e1cc80a908061e84892c8cd1091448e0e08204a243016c0018112a23f446c0545117a22e02a288ec8cd0f6d446e3db9119919a1e8288bc7a32116044a88ac0d5057f02a43d282bf101f1dec4075113800e100a3d9c8dd0f65444601d80d3221f016c871c0a921c61e12886c2a500a60c24106510b91761f1287cd0f90fc544260bb8112a20f23743f147c191be1f02882c1c9048d211646e8844a20702a43e0910191be1e7a87fc7d5034d1fa605782c68ee703c4054879f0ee61f0409747b98f7222ec3f450fd8226016c87dc7b321f323743c250f7834a43d608190f38fae43c646f87aaa1cf01c487350ef8ef61faa876c8f31157239445550eb86160482874c7eb01521dec3d250e78542090a872c1c10405202e054880b21c723743ce50e180a60a9486fc1c70419415e38a876320aa1ce21c0c71520ad0dfe1c080c106fd43760618382a1b70f5c40dc5a109d11e063c0881aa1b3153c3a650d783a2074c385477f8efe236286ac831071d434e46787838f0623bc868c7150ec942b6856881ca19f0b5417550b5832a42d41c150cb8e5a432a866c72d0ece432e197874ca1931e0c41850c7906243163c188ef217d430e0e4804903e54306261854f09d542fe3908764a17b130c85dc5a309d542e61c78301216f20c4409c8f1102542d606285c0a167165c3ae50b18b4a42be35e875c918f231c37e50ad91e2233a855c0e3058d21ce281887310f323c443c50a9805a00bc30b50a783ae0a8c12050a5854208fa851c29f0481428635b909f8b2e114423f509d8baa426e46988d511194266390836d05fd425e38885370976137284ac1cb03920d42849c34d06a201c40e482a10481424629085190201423e3f188dd101520a646e8828a11b212c845c8bb0f71422620a90878c8e1944385508585ae0ba2841c0b9017e00ca840c70f0c4641fe3aa889711aa239a83ec1cb039a1c2a294c72f0a52015424e8414a0f7015424e8412a0f31d2c2b45077894e031a83ac59d090141ce24484b490ff237443f41b9815a02ec0da41b3837202bc0d950718d8a1d72837c8dd10d114be29787010a5141b63aa838d11c62394419506b83e207a401950698b4a1d72833c8f111c141961518242a0c7073c11f50618e1a1cec30e905f91a222564728894a0bb1d5440388c111d1416e36290598b3a1d7282bc73b0ec64156467905391e223ba828c70d0a8e1cfa39ec70d0e361cf2827c4c7099200ca826c2cb06c6412e1aa833aa08f14ec2569046a09307f410f47398e1a1ce2823c3ff0861) (ReplayFast.packedGroup 6 0xbdc08944bd84360a2c0e08069007244d407487850f0e1db488387f521e246fc891822704561c9417a82f70c02093419e8107104212f445b43f18c5e0fb41f884390b2a13aa945c4cb0b2616e42bd528983e60b6417551e5829203fc2bd503f832a1702816c61523c940ae816848d092e40aa816d03f091640b2943c6570cba1c2a30bc6170e154a162d1875ca5070c1c189928187620ebc385527f909e10023fbc069051a0cdc3fb527da1f2081293dc29b215549e60de918d21f2080a93bc2d505d13fe6251841a9fdf123c2458ff91fde193493ac435082949ce2468890a4e301440c880c6a4df00dc215846700ba49b68b7807aa4d710bc02e92698f1e21c425b52678126169435e9262a4cb064c09052638dce1d72930c6b70d3d497e85b838ca4bb03ac0a9812ea4671acc91950ff8f6643fa92dc19105360c2c1be52598ff6442c92bc0f1025d480614581c100d244a43d2913f0ffa48028e4c051239149563fc911d22d9494e06081aea4a30a3c894524f801e04ca926c337051a1efc3fa924b001e08aa925c33702f204b2924c2f10709491e1c18385248b0b741a851e38f82478a921c2c724831afc13e5077832a41da91fc54d0986436a91ec399080148ee36a80c6a47313cc091523787520fba91ac58d0ea920fe18f83170e150e8e1d1883ea0ef0aa483b52338c0e1a7a918d0f1020948be359869ea45b44f40d3522b8946104a914c6270e15484e9098102a44f119c03d522585e20df2911c5a109d548862e981a6a43f10d42094015822a422c00a521d816202bc1c1427584ea1d7290dc3a507d5486601883ec998b22443d38785109e331290bc42f00c1485683e81f2998b331402f52138f661ea2908c4ff0235483e44890fea41b136c08250f5a1ea069a905c11522ff45fc09752098a22049a903c3a50835481616b8350a40709240495201840608ac17891a6a3ff13cc319841aa3fb017c87c91bea3f712941d28414a2e303542179170a3ab22448ea51f98732100a8fbc6b904f147d641d8754a3e70aa41c151f1874a10d41f751ef90d212c28e7d07f0c4146c607c82eaa35718bc1f746fd90f61bf28d3c33306f9468603c87950f5a040a8ccc75510760e3a8c9c59d03690ea61d583a90e15461e024827508fa024a8c2c17b112145ee02d90fb221145c624784b2a2330aa41c25089a112048a888c7c1025d423e3df812ea1131ccc19248f18a2a104a191c3230e060caa3d0c0530f411dce0bd87728efb01943be48ed80aa42223bdc4910ef523ae142908e91d305c488845298a5214aa112c0690449239e06b91b091cb12348c248e380d6466246fc29123552376075917a91ab01948b848cd82e2473a465c1710229231e0b891869183122c8d048bf80ca469a45ec28b2231187e387861e8c431c3c310412d80ce04b203ec06500f9089e0348226825f019c097413380ce04ca03cc06500f1110e03584428263019c098444180d61102222c06b088901ee032807a89c31c4427044df8e22137a115c0690455111e03584468e771c3439d473f8e1a1cfa26ec71109b908a603482288c471c3c311461b8e1e186a30ec70f0c3922de46a88c691472354451481791aa205a3f7c8d50fdd225e46a8896915f2394465486391ca218a401c8e510051f3647287cc8eeb23343ba47ad919a1eb2448c8dd23251db646e876c90ab237445b483d91ba215241dc83d1075209e41e8826901320f440447f3907a1fca3e9c83d0fa5223e448888e90f7224443d4877912221da433c89110cd214e44888528fa322443e843a391820e8a454c8c1115d229646088a490cb230443248519182214244cc8c111311de64788778913f23c4454482f91e2227a358c82f0d6122ee41788be910f20bc4434871905e21c2421c82f1085221644288bc8fc322143f048839176220a3edc8bb0fb51dc646f87708fbf237c3ef475591da1d52470c8eb0ea9232e4718754919323843aa48c391d21d5245ac8e70ea91bf646586fc907f232437e477991861bf2358c8b50d610e8e41f83a2802b1de400a47758eea00523b8c77100291db63b68014a2e7034c8b951ed866e05e41468376a21303c488451e782de479a8a6c053229947ae2d190c0a1b31cac86c50a780e2429a851c0712145429603890a4812f01b404b409380da024a106c053041911660398458842b014c10a421180a60842107c053041d084e0298212848f01c4123423f80e208fa120c0710481090e0388242a0c701c4831424580e2091220ac055082904860288120824f0144093412980a204a2048c06d0121023e036808e812b01b404a412580a20492091c051024505260378148882f015420b441980aa1062209c055082541ee1d6907aa3d31f640d25173a2e6016a8f3c06701d6053409651e58c2600ca403c8c1100d478e3eb81a4a3c316bc0d5513581aa44d28efc6e10eb9477602881850241476e3628278a3b30a1c06c838b057545b60bc82f722d9475e31783eca3ab21a425a51d38bc206ca20dc0550835462e2e0915d89961602872c6b904f51f168ae87c4905b221441647e7852205e48c590e50fce233441551d18eb61a7c382858290bf20bc42f47bf91ba1efa8e7c0e90225473601783f0a397014c0c2830f0241470e02991c2a393061406351c7838e07ca8cbc40b0a591fde3fb822aa0cb)) (q (ReplayFast.packedGroup 6 0x8940028078a2af0a0c8ab545582fe1e92a29c3b50e1551461458208a89f03ec28e8128a89b165c22485bca41705dc078814d24151ffe11387ff11761b429fbd3f70da1512e966873ea8931c2ca23c4a10d220ed422c544582560cf2a21c053041e00a4063544191a2225430d543f898650f6399870aa86b1aaca1a543b898e0fb2a1cc3c5286f17e430d54358786186aa19c18726cd50c62288482a85f17dc355861b08de50b6433889aa857230c4328474a8531ccc293542785b60bb2a12c6c5011a09ea8e6c01b2399508e356835b03be0ad4131542186da4e1204bc04b012d507e7b884211ee55076364863ea8373d8c7ba86811ef949f693e805e9d233a447b382f71f75506638685470b164522a0bc6bd282b165c24053b78b0e1c449db541383be188aa08c7112771503e38482eaa6d74dac2eb53cb8aa64f2aa01c59d28055036468873aa76f0b2c9db540b8d6601cc038806f0d3e1c142c053b786ea4edaa04c87709b9501e2d28480a80b1b1c3b154038d7a4fcaa00c59927ff01cc037857ea7b701b403886c327b54ff62ab84e8a7f701b403785a302d1465e3979196a7f3166c2a592f2a7ef22143d243818e1a0dd41c053f5817202d4039806f279e17042bf53f380e601b424053f18bf218729f7c8b527db234c39f53eb80da01bc0b453e984461a1a9f3c07300de16549f2c4c50b014f8e322870aa7c322a441153df9186226430d53dd91521a129edc1ed04f94f6618093d30e7523be4778762a76f0d5c9db53d58e364f529ebc81f10294f56180873927a71e0446d53d183821db29e7c07300de45729e6c03700ba45bc45f53cb8e561d329e4c027016a048298fd31f09b94f1e3869148a78b0a7c0e7820ea78743ec08953c185324eba9dfc04b01252eb65e08bb507862eb29dec6f10dee140a9ddc4a311d94ee635486c9115e23cc9cb53b78d52088c464913906754ed60ea81d70e154ece38581d706a14ec603482830f494ebe0e3820ea75b12441ce8407237a111a9d5c5e10b814ea60de876ca4eb0e9493a53a78c7210129d2c0f122354e8e22c8597265d4e86035849311214e7e148818122514e7618b8120a73703841338092a73306341a38148a72f1c743b1539581c64e4e0c380c6a723038c9c7c189018d4e362528418a7170a5c1329389839208fa9b9c18726e54e1e82f873aa70b0d6c1c75383899a147c1d8870a8deb014437a52dd89964b729c0c04d246d4dfe22f845d1b854cb61bf82d7265a0dfc0c381af26fb04fc1a85295a52a100237ac0550a5d0c0e06f8dc885fb0bf437a8302a6f700dc22f807aa6f310942025157849e455a754c42f08563aa28abc07922ae45a29bbc0b1036d4dd60bb80f102594dce14d837ca6e30a6c163536fa32a12ca9b6d16f00f14dae44788e0a6d3035c244911aa41b0114906536780e20a8406347ab885a136c3d5805ca6cb0d141bf536381d203c46d947ab8f5604129b0c7710f0d46968d29168a6bf07048b4535d809a00ca9adc60f26b31cc43855357850606fc1258226a6ab14549a9c18b01ee04a29a8c50d269f128c20c5327893a4c9a88fc171223e04629a6c18d068e0a841be534b868e429296ac58725aa17529a4c685268f0d849a2c22106954d0e0708092a0ab0dd439e90550ec94d062d2808d02d54cfe8298760a67b07f47b7533b96620d7464f53398bee187299bc82f11254cd62eb88f7911e23da999c59b0eb94cc62cd84e8a65f132c2be50db898a436a996c18726570a841c2530b86aa4c2a994c6b30eb94c9e1d68414a64b1afc3ae5323898a13a2270d31f09c10fce351932087d30fa400f83f2a6431d9c3ae531f90ee238298ec7690eb94c6e2ca84c509d54c66228928aa62f234486a52bf8d4a4afa98ac13f24094c4e43a88950c361bdc26e53118b1a0f1c239530f8d761d72986c4c509dd4c2e1b3833ea61307b4176530785ae0bb2982c597011a4c0e09f8168a5ef165c38a860708a215ec97b8698a6030f8427752ff8e6614c297ec4c309d94bee2d5853d0bad4be63b585f2a5ef1b1c2d38760a5eb230c4548688a5e7130c2754801913e2002978c8d10e7d4bbe1f08630a5db08d41a852eb8b264ba63b5875ca5cf181c34c52e58b2e11442bd52e38b324b72970c4710d12227c43052df90ea16ac44585d4a5bb04fc2be52b5a56a223296dc87711b21ce296cc2a107054b5e4688738a5ab222c446887511a6137c3798738a5a7182c3048032a577162c95d52d18a8613741dc8484a59f13142bd51b7858646da966d151071d4b2e1b0838ea59308d434d5149a2921ce2963c23506954b1611a92c385ae0d2a960c1c904814afe035806925654af646988aca577019c03292b986ba4ade0d0815ca56b234c39c52b38bf21a22958c84d224a43bc957d12900160812956c06b092a2242955c06d01be031a954c5970b014a9e1d2843308254a960258090a5471e4c4234e0b81ae032c06a8e0aa33f100c8cf805ea5431ecc3c8529f82ae01e21bbc28707160dda94ec60d0d314a6e143838b0f4a20b41bb52998b3e05aa94bc03d0842100c94ad19f00b938a67148fd3085a3f22714c421084e3f32710ce290c723882949c0f723b916f62de84cb0af54a460c580f7029117c636284828bd717c43ac85eaa51f03f416b8148a51b062c09048b7871605cc8b9460182fa) (q (ReplayFast.packedGroup 6 0x28744d794d784464132a6ac77f0e7d534e02a80510e0a1bfc29854d189ce165c1f554cf8e121c0c29854cd8e321ce2a65c0bd01760e1247fc49702fe13fc47f94c981aa086c142889122361e14001805a9cc70154a648e63085e3982a64c427084a39aaa63c0551fe73fcc21384251ff53fce7f9842f1fe153160e09154a2470a2c8915279843249e2a61d4c101aa01540298f3b1bde00ec12b88bf22de016aa60c2ad0436525aa5ec76b28d5526e86990d4a8d71d1c3ae53bd8b3a0faa1fec285037a095c3be807d07fa1e5489f8204a67f085ca384f598dca1d72736c13f28d5399679284251e4d394639c933f119d07160e28f5a9c7301540298f8f085e3e324b8cf59085e3d5a0e1c1c312e224aa0e1c1c300aa3984217842b01ae526c20e8da300aa39947318e510e96014c721893d1c7216e42b24e3991f64fe41f08929125e1c6439c88d1119e225443c93bd0a06187c25f84c1007606f49b0918c9b470154a4d80531c861074012801707da18bca568e3c838725c40e1892a89fb086c4ba41c5843225d20e1c427084a52f47368e531cd61d2c2f08e3901a6368c0298e451ca60144718892911f624f41ff84fd0a020fec39c88cf03860714149829120ad52fe3339478a97b16e473641c582e21e94877820905e20cc20e1c1c503861de2a5dc639052644a4892840700220e841cf913b05f60bd439c8779119d3c0e781875c92e3170c4b854b990964494845912900120452a5bc5f90d4a1872a5ac73f127952ce3729262a95317dc30d4eb581a6014c0288eb31f263d6c0b8803b037a016c8b98785220e3ad41c6948d852246b275ac0531f2601447598285118e08141788eb49caf1cbca464971895601544b88e60930316849794971895610740298051004a005c0118421084e38c47228e5d1cd625c427394a907da260471f81f304921b143ae86e70dc252bc7258e6f1c72035410d8285057a12640b888fd101526060298e4500a238c419582191cae392c47e89810e7e1b8c46c8e6f111e126414988e90bb1395e0298e45050a03540de821900a238c405d94af1c7205c4463918d235a0bc43c28e57220e446410286391cdd52be05d94ab815a06daa54c0531c8a0cac1f0862f1c7e08644c0896d0e7e162484e4971884e10742108e5d00a6391419591ab1c7e08644b8548b9fe24b562108feaa357009400b91aa92e3260496a89709d7f13cc2af4ddd9bba3afc0a98de29bbb055c0a68ddca06f1ecc08944ab895610bc20e832b017e02ec2b385c1206d4c0623d875c9ddb23f444844ab89e610ac2178425095612b4257841d0656015449e892529161cfc46888d7119e236444a88a520a6223ca5485d7295624bc98085691dda4072980c4c30b424c02a55d4af126652ac36394b18e2a1d82a57c7170bee190430f94ad8432241aa55c05500a61cbc33285f50c1a186c3528936a9531d3c2c28587124e130c27783e1125e186c2fa85f90bee24dc49986d31f5b114434c4eed80a20154757817100a63e3c01186190c5e3d6410c803b231a06f43c287870f661f7c465811903c2002407882f7049223a4776901105164d2c7d654a78d8a023424254a586ce4342a51c0671fd152862d184eea74b0e742204fe982ee4e92444c5950eb91d1e01280170d7a18ac1f6432b865622243a594a11fd21d2c3a3805528ea522c273875c9fd3107402a8025002e3fa2a50c677123d527e9b0805ca93b161c2eb519f802600148cf54138d5a504a7f4c425085619cc1f78fe8a91724ac256948aa9370154a4cc4250856396a1dfc3bf220151d6212842b1fd13c0e01280170c560fba444c88920865264781805328ea3e5aa4ccf030656222481bc055084a40daa49d18d0f0a0804448548189761372781cf03065610bc8219475a902247a821c72d065e51d2781c32b017602b40db8f03208619dca494f0380a63c0c2e9892aa52f0e6494b549780aa014ca4acf3b043a3da2406c80d05793ad605d805500a23acc81882f70c72404c88c904486573ad4821832b2929524e4959493123e52342a08926a92b02fc05d805500a21d042e054939256247c29d8928a91b015402884c30a59410e05f80bb0e56170275ac32b20860144a468eb4a90319c4a4054919356283c0fe8974a903241ca408910a91b0154a4684f920655236028832b2919523e028948d80aa14bc4944889817e02ec02a80510b821cac3a0c4cb0a59153e10487b902350cae33b948d0e821d2c299805300a2009400b948f0a9e24ac48f89270e3a161c2ea888920a61d941b0832b122219cc483892f07de07f41e28f70a91f02ec05f85c10e963ff2a46c66d1265522e35e8924a9130db485f9487871a521641d88f8a907166409f8164a90307f4499547f8b4616941f5547d84ca0b1aa3dc5990eb951e6499891f07fe24a27a1c21b04323d0aa3bc21b120d51d6029805105aa0ca2a39c05504363ef28dac78b109610948da437782e60ddaa38c28522a91dbe3b78204a17305dc0bc90b8a8df1c1438481d8a8db091ca35c2dd069951a60de946785260812a32c4b12337466c43654638912117422083c910822162a30c4a50829517e32a93aea8bb030c05981b6a8b702cc05886dca8b30a240679128a8af435c106485d88861b44442885ca2af0cdc1279457025a000c0079156a8af1f1c88587fd0f2e) (ReplayFast.packedGroup 6 0x12a21fec025002e46ac31784e707da1af41fe44a980a201540298e8b01ae23ec731805b0f0a1ecc3cc8f7f050e05f444884a909122494a6184771f151e66028805500a63a2c2d494af05e21784089817f1f21180e02a80511d063d4407486008b5302f405d930706f912fe05f80550576014c7c694771fa110fe05f841d017602b402a82f50e9610fc83c81b10ace12f62d18e36887f015405f82f50bca179c3ae8055017e0bd42f2874b127a0aec00b8023261a249c48390d51cc62344316889503e61a8c36186b9125e50e449b42bb8dca0aec373843f295e17947ac443f883a0154012801705ea4c6c1f542f585ea10bc216901a85eb407421590308577498c05d80ad0b4a464a05fc1c300aa014c05f8efd05763c3c17a84bd04e610fc1378ef5043202b400b809100aa498c4b6859f12ea12b4795443f897a09cc02a926308f610fa25ec0ad002e499c04742f580aa00e46f180cb05ea12f43ca8079049202f405682c6897b0bd402a8de30196014473f80e900a63bf401c841d0f121eb48c681051dea13548d5843f9e4a10ac79542f580aa378c06580511cfe03a40298efd007202f405d80ad0042052c6ee8149066610fc78d817d052246b410c8ef5058e092413282f51e1110fe01080bb02920ccc05e80ad00aa4e64784918105eb014c02a8efd03820a2c0658065083a009400b91690ff21ff43c487750f32463445f8ef508b60eec8eb8f24857702fc02a805328ee3bf205fc1c30072107402a805300a2034c05f82f50576028c052817102e63a6c7458ead1d2a10ac217843f226a086c7528eaf0f0a1e1c3c7874b220e43c443884bd09aa041400780ed04064f5449e44bd804a005c4df83ea8577070c0698039083a01540298051097a3e347568fd101d244d410d82850f0a38bc3d985c3119638f481888fd057512f60e180d30072107402a805300a210ac21f81a70fb21e243d6805b1cc612fc89a8e8b097a3e1225fc05500a23f2474a84bda35603a41d1c4d502090bee02a805328e63dca17ac2fb087e10ac17a80bf0386034c01c841d074603a40b890f4887f170c72d43a380aa014401280171d4a51fca5942fb85ea01547f882fb083a02f405682c70d7e1d2c931859f0b4615a217dc055083a02f40568025002e40c4372842d058e498c80d93410b460faa17ac0bf12050aee0b880e901a600e43c287870f161ecc44890f10fb6232c08281a709e613542e185a90656157a05fc1c301a602ec056805500a6014401080170296055c0a680bf1f1a3ab47118eeb02e2023c0a4824906660aec89582671eae3eac8c681bd0516469215dc02101760524199805100aa3ab40298f8d1fa23b6c89a821b235a1e1480787f527324d7c7d540bf8386055c0a580d300aa02b40298051002e10ac73c80bf1d16374c7528091011e11ec23b824929663aac74a8edb00d6122489a821b0f0a1e34448880f03320aea05fc021029602ec0e1842b1cf205240ab8055083a02b4029801701d205c417a8e391bde3e147748091011e52cc23b847d1ed23e2c0358489017e392c1a38e631e763dfc14388e8817f01540298f8b00d63ba43ae94b31ed202fc05d8f6504f20a0c8d5936909c61dac27985c10af50bd60b881c301d2052c010842b1cf210bc0a6815701a600e402a841d1d92368470c8e251dd252cc7038edb226a086c46391ad0f0a1e1c17d82f51c261ecc9cc88cb1bfa01a425e8e49112212fc21f860307453ba6012801729a13b9627383ea9d93070c05680170122023c3628ec90b2e498a764cec91db602b400b809102e210ac069805508ee3f2410d88c7235a0bc4a6590049d933b6c05680170122023c36280bb0042165c0b881490666034c02a875d1dca3b2424784890dc240ba772c06900d63ea47e78347043646b48064edb80aa0084142829105163f0c9cc8f9a9d9302b400b808f049205c407480d300720154448879f222e1e14889805b226a398c0fb8e4b22d23e6a73cc14d0296034c02a80ad00a6014400b8ddd1d9239e4772809102e211ec23b847d1dd2498c03584891db644d414290e29cdf0d9ca4d4e67a2de44d2731d4c100aa525c72fc2191e89396e2e684aa9c8b055c7224e4b815a005c134808e9c9301a40e087709c8b033403d4e43804a005c2cd93bc9c7f1c142774e3d89ee14ec29f832b142938de26184ee9c630bdc4634e2fa45a016a1fed2e9295d070e0e1842b07fa01547304a1d84ae01f20e1c3fd0386015472d49af8ed617ba3bec5b7110e1ef21fec425084239740e1c41d004a005c1fe83ed135e070c20e94be8387070c2d3805500a2398c20e8025002e0ff41f584e30a621c0c1f6862f05d90ff650e89af038601441fe84ff1c610ff650e81c3135e125c02980511c6239140bf83fd1b9211ec23b847d1cd2498c725806b29910ff622d803701960ff472580531c8a02f405682c70dc6092473782930ef90ff6065803700a6391400b802304360a141fe877d1c7e09246d1c62f03e5287621289ae93b321fc2db49af838602ec05680551cc226bc2e185cd036e38da4dfc45b096926be20e8da300aa014471789af02fe035c0298e430b4e116c2cb89bf1b8a11dc72f857b274213143c291ab231a38f24dfc05500a238bc4d7817f091a035c03291d4935f014c02a8e43050a0a4c72486e31ccd26664cc89d9137e)))) (q (q (ReplayFast.packedGroup 6 0x418205fc63928cd005e02880bf038a005c21384251d65005e0e280bf07ee005c2128051295e3a0200bc051038a02fc0e180530072109400b845b03c6165c7468dd5296639147338e9683c7005c20e83fd03fe078a1fec45b084a014402981e31d1a11f423b92631d623a5c248839d226a1e140f0c83d0881005e20e80d3084a00e402880ad00a6009400b81e31d1a0fac1f684e70c3218bca598e851d2e08640de918d0f0e1e4c3ef83fd03c2480c6ea443f8b4a05aa1fec157097d0fde0e280bf083a078c3a380bf038a11ec0f143a38c5e0cae16a82ec83c7014421084251d4d071605f8055038a0e8c210842503c60cac73285e1204605fc1fe432b83c6071405f8421084a0e8c0298f87038605c41fb83fd1f96408c37285dd0a01078e0e281e3017e10941d1874b038600e4299841d065615a4a5a84c311b213bc4478603087d16a62d084ee87fb170c0e180bf01d2125c27f83fc89fb057c04844ab8b2a13ba195c32b0acd0ff63be82fa874707140f1874b03860e8c0b880e9083a00e427e85670ad213cc26a81150f6a43c408343a3883a009400b85a90bb2071427381c3017e0e8c2d481e3038a1d2c466841d0a6602fc0e183fd007224ac255843f213652d2255c0530bc212ac27f8f95295a3d72495c025002e176633383ee8b5310740f181c50b521d2c4668533017e070c49e9479126613cc38b873911b2223c01c843f1c8612ac2f38f028b5307140f1874b119a14cc05f81c3083a24f449987170e7223644478039087e390c1d1443f8a6603a449585690bb213542ed85a905f50cae21f832a92c306f499f48cd884a02fa23dc41d08f51f860b880d922351ec68b487fd27611e66178934c87ef05c406980e9226a086c14287850f121ecc88388cb07fe0fec95743a3883a1084212803901d201540298e651e020e8c6f2806501961e6477b81bd0f6246341fb93608f33032c01c8025002e008c317879907da07cc3d6845b04921e5445f43a380a63c0401c80ad07463bdc3cc91870f5e498c3c591351e210e8e0298f01007208640de83a308fa11dc9318f2f1e2201ac1ce936122691ec60de821900ca032c8c687850f66441c9d4811507f2028c1024603817e10940e281c301d2107430184e703fe1ec417d88cb06563afa3d8c025002e0fac22d80d30072014c3da908b0f261e2c722805b1be608648d58de68c07165c2c28599038a078c05f8421084a1d2c6d780531f0e05c40698533038602b400b80911c3a01940ab895712c21cfc46c888f0baa125c27f94c929763f2c37190248a03177c3ae41c5883a071405f8425084e10848108e430a0252cc7ec450180a651dc7c941c5817e07142d384ff291d07160e2832b1279071605f84250842109c20e805500a24084280852f0b4e4c6c8d581c50e7e236446d888f1076180a0e2c0531f2646ac0e24501817e109421384212042014c7c9841d125213fc280873911b2236c98d888f107646ac7ad821912ea180e0298f931eb608642ec85d50ea6162c75a45a98b1648c43da44fd883a390ca5e44aba7f224a2254c361293511ee3b58e430eb9078e0f18059120d0e8e0568025002e0fb404983a30c3209243d887e103c107fe012801708f63b920f1c0bf084a070c20e805500a6005c01181e3298e522c7bb918d226a3d347df91ab0c5e139c0f9827124c5078e3c287b30f0e02fc21281c300a2078c0ff94c71d3a03a425484ab0bc20bec7fe44ab838602fc21280511d3a03a420e90f10f2600e4012801709fa0fac26a84ab020913f622d84771c2201ec255c14b037112a60e180bf084a014474e80e900a63ddc3c390f10f0a00e420e8ff700d60e749d487991e9910fe27f892883ff070c02888fb0f0a1ecc3c380bf084a00e40298f171d3a3ddc466817101d204541fb83fb03fe1dc217dc17f09fe04520ffc1ff1121078e05f8421084a3faa05fc05503c602fc15dd4751fe102fe20e80bf05760bec2f385e528d50bee0f180550386014474d8ff101ae014c7b9843f1fea05fc24684a91f7a0bec14291351dda1e12254c1e30386014402a8e9b01d2107405f82bb087e3fd40bf80bb015a1d1c0da814b0952045427984ab09ce498a255c025002e0fbc339855e8953078c02a841d038600e40288e9b1fe2035c07480531ee61ed484590f10f1604148c684d523563d2a21fc1e300aa02fc0288e9b05763fc429980531ee6169c19584ab142a10fc254836105ee0c8c4d544a9832e274c1c991510e7d10fe02a81e31fe2169c255805309fa3dca15dc0551fe6078e05f8055057612a40f18fd3085e3f420f1c4a9083a10fc0e1803900aa009400b80d50b5203a43018e3904360a1489a87870f1a43c43ef880f0f3225c40de896d07de18640f1496d815a005c26a81050296464404743a3815a009400b809107d6052c1d146038b5203a406a8039083a015471c821b226a1e143c387b30f2643c43ef879912e2180c711842f1c49180e0de8025002e180c12b845b03c218641f6460380aa008c03d807d02a62874124824f0c063b049a58f3e8f3346ac26a81068b5301540288eaf085e3ab225fc25700f112a60e180bf0576107402a843f07fa398c01c8051097e035c02d87850f6612a4a3b8e9501d218047e194af0b5217841788fd502fe044a254c41d00aa0ff415d803900a601447458f6901d2) (q (ReplayFast.packedGroup 6 0x3c7c80a85d31e453c7e2e585c91e3d546679090130b9a405aa8bc2e305ca00ca9b4c06b26d1545639c871b0e32318aa89c1b702cd54460b2816901be06da644c7190e363222879c10521e6069a9a4c5ff0d924d249cb4c21aa221a9c3548c20aa23311c3578d6caa1f1aec9905487a90e1d8a9a2c2dd268954362528412aa1716ac29e8ddcaa1307146215507824214c2811d023084240ca5b8cb710d5a2c62a82c36d228d540e39886110e1553f6382870129f954061a8834d05420902a7fc4ad0ba953f61058664a9f71c1c1a554f989d20ee49c354f7a0be1ce2a7ac8ad28e553ce690858b169153c62c48b68a9df1c349f754ed8e5e1c2aa75c6a50d522c52a56c6a52959431616e83790695258606c89608b9f0db486285cf0b8a431e863838ea18b0db439e92e9119e171c86254e5a9ca16242c58b56a9d353a467d8591168153a62c4858b1675539e2c88afea9cb35742c88b66a9c7165426294e1809a13baa6fc2b520d943b6364947321da4e5aa6ec2dd0e5a1c2aa6dc6c7055a1ba284ed09d0e7d536616e8352a70f1a949c39436a9a351cc8768760a9971ab445754c7878a3da4a04d4091135530e27f911aa9830834332531f8d560f1c98f54bf8a820f1426e54bd912e20d2a5dc04d07dd1d86364871d0ec152d61e39312a95f077c83054ad8d52301aa53c59d0bd152762c688c2a92f161c59352cb832e4b2a43dc5f70e2e4182281c88f10f621dc38f84bb0b56140aa4ac2dd0e620ca2a47d3270a4d23de2d588f6a63f1c4498f548b86c20d2aa3fc5450e7950b6239942d0c4151e638b873a9d93166476454538766514aa3bd473188951ae352946aa8e717fc36486829acf01dc2394c1f9ace1ab43558c1e9acf30fc3578d66a8d71aa43538c1aa8cf18c433a83eaa8cb005c4d14b5ba8ca519c5a9858916b5519e2c585911aa151962c685870b1e2d52a31c0490121516667b8591167951460d09198a8830db41c752b7855a09e21c8c7d3107606841ae8351069604ac1b092b7072201d4156827aa8731a9c3528d5c9ad31a9c3528d68a863417c39f52f1a6264bc2a17c4d3028e15f29fec6ab038948b6353922ca7970eb424e8458a77b0b741bd834aa75717e435293a9a0fe18729d3c53f15654e560d08adea6db413c27553618a8e2aca9afc0c307094cfe0d08a38a56b4ad42eb533b8b420f8c27749f1802e27c24e2c01713894bde0d092e986da455a4f5c01713d54b9e0c68382a5bb150c946873ea5a30f6479d5177a2ee1ce2959c6a525654abe390836d0ec54a7e3788738a51b1694468887525a149be8a088f4a4cf1c1437f8526a463076c1dc86309d371c0c29348ad8e2a3a6c456522d8bfe4bd2913c2170c7d34d629e85471a69140e26e8503083e1752901c03305ca4766267870aa3af133c08f92fea36b03743ce51ab818206da8d2d09b0e7d434e86987388d1717fc364868aa33f16ac2eb48f7a28e23dca4e51938cca19c4209518d8aba17a28c3c04d0909455e966873ca283234c86a50f58306031a853c3e50909428e4579316a0c71c548305055a20a09fa7fac70f1fe940be0e7829f048d350e2a085430a6a350a812c5410a6a2aba796c3ff1e59407629e8ac899bb1b2466e500da2c21d8a7fac6a50bf24bd27f9c0d728c9217624a885c9fab0a1c8ab4fd38e4241521f8c04d07e13f3e35b92f68fef05e43fb4e79808a39e270ec0d71c393ef606b91b49f370e6ca314f9580ca51627c8c3c3285d0b0606e82c09f17034c0d3477b81ae1dea475c0d511d511f635c847c943b010450e4f7f82f604ca7b4c6a528713d962cb94309ebb12649d34f5b81a2489a7acc29b27293d460c493aa9e9b00fc94f4f4b81a249ba112c28d0449239606d88e491c712444714f45851e450246ac03711a93cfe2cd93fc9db7166476d4e978b2a3a5a733c1d11ccd384e0268e129bab12246ea43f781c20fda722c03f1c893cee2d294a69e4b06140914f1b86da42fa788c19522313c262cc92dc9e0703dc94648bf819622fa77bc6b525cd11ee324847a9deb1da49e54eed8d26429a75fc29f20c509b6347847904da3afc0498ee9803a007c12080c508b13b9631c876e9db704fc2bf4ec9827e3b062be870906a13afe05880b3048200c422c4eb5894e3abe15180c69d57128c28692a69d37234c39d4e97827e379a74ac1c704193a2e2a684e89d0b155c26293309d07200c12f4e8183be1ab499c4e7f8532084a73cc4db020d21264248001001a4a52733c3050421398e0e382109cbf1c241944e5ba1f60172728c2d70699392e12591d88edf467c3b74e438382514271ed33b06aa0d6459e4e398b3613aa71bc0e30bd538be3998731082d38961a882652125388e399852106512eae1e383c5175526fe01b89be9c3b10bc2e984b69c331ee408c4e1384ca37ce3178def839207ca6f3c4c50af9379638583a91bc718440194ddd8e2a39426eac39b08ba11026e9c351070d36be32694609b43073c85149bf81964db402d4971a92a086c72f496d81ee43aa495c6b70c26113c34c48cd8d7e0b1a3efc0e3035e06dc16387478b3e180e3b593248bbb00e406a805a8a0301cc02883210632435c38583b5006512fe0c8838488fb08d413c447b8dfe1c1486b83fd8532083a1fbc26703ff012c04741e38d56186a0e2c7170bee510439d41c38d56) (ReplayFast.packedGroup 6 0x58a4b15d52f0b0158a62cc95d70afa116409e9082ac4f3cdc7ee838b23811cd61bf8e630e6a0aac06385bf2c4b04e42be56238276548263ccc7118ea150c63c5603ac260baaaffc7312c0e1c2a8b1d5e32bfd352eb09870a9a7b352c8b1873f1a79458e6a588d111b6200c41d82630d5233cc8b18cb6a7730d9c6254d4b86ae0d6c64d4c5b86b6352caf1838d106620c4401881f20a6098c62d86a919ca451464c4d4b86b61ce446888db100620ec131838d2aca1aa41b38c5898db31b46874cd999c216ac66c4d498072017242ec68110b934f66a48d4d1a7a33d46a58cb90b0e1c449dc55f782e2446aaf4c3a52c254ede16c82ec970f580c5c38b8898db31b46908cab276e34aaa8dd5f12bed3d0eaf48f431e714056a8d9014ac43151c657561f8652587607d870aa7730d9c9dc45078a0e143c83e561b8e664762b0cc69f0dae08fab0bc8d111ae207c428930b17d62fdc5f98bf1208e2fb2b0ac62f280d584e16c82db006558461ea95f8ac0f0b7cb0355cf80a602f4ae7560f860e1c2ab06cbf70d922fe2b05c5170a161c2aaacd5591815582626595d6ab8357046c355e9843a57a2b03c2e1006558160f69406ac070db41ba8b92ac03005c4b54d19854e083a68bcaad0a862ac268accf91a2a345c68c86a729e9498e35d9262abfb1624afe55d9abb25442affccab06ea31b2afec4ad0bb557ee2d395d69bbb04f42c04ce786ce0d543b29161067d330e86a8ddd293623641b3888f198633742c485d519ce175aafcd42705da0b6401955f79bba526cafa83752be557d663586c918d157ce65486c9194d57c686a949b119e0d9c1b6905318b21d8462b4cdd99ba337a673c71529360d9c1c493c7198612b43538cb699cb339c3648ce4abdf0d8c1aa9156ab93572455455ed8e66133c170870aa6db168c9b655eb8b4e49baa03c2ef05da0b541984cc799a6331c1e08cb8a01b0234a034c9186ce0d54806833e98a30d9c6284c879922321a81cd03919ea343c2a08d20a07340e42a2854319dd316e9578c5b0e3a325a62dd2af18b61d8aa9bcfe71f820e2c78c504b86ce412a812d0252a6d57a67a18f66abcf058c3ae55e5993e0dd463055e386da316e1b38c5aabc3166409c8580abbf205c47a55dd8b3e4c72aedc1890b8157660c481648be316942f855d78b3215eaaeac5992641574e16595d183fa42623fbc1c10fed573e02880bb07060c8aa58c4d30af9491e1b391c09d83181c35c82350d3604fc2cc8ec1069e0aa40ca9246a4df49bca5855cd86da415aae5ca9d153214dc54f55c9953a14e454f55c78e2a1c3c9c384d921455716568853915b53a9e7538ad2ab870db48e055c194c2151452e55bf95a2151455b4ac98a8a2b22adeca610a72298aaddcceb0a7e3412753cab90a6e2b72752cea7084a3a92adcc5f92869262e00b898aab6f0884ad955b5827e16026c7c71d1b1d56ce21e8688ab6302c40578384ab5f0e9420b55ad8bf21a0aad5c2d72ad54fc638a93f0ab53076cad14f098b723c227b0c5b90bd138b67ee8e2d04ae3d82ad3c13f2a5156962ae92f8ab431dacad055a386620ba2ad0c59f0eb9567ea428762ab3b215c435559b8b4e26baaccc3c52825565e1e19412ab2b14f456b4de38e5e1c2c307c60f1bc5564ea818032ab23076c830558f827e0d32ac6c71b2b05562e1e884eeab13130c97984ef0a9a561e02683ed006207ca6f2c72f1bc9561643887dca7e31a940ef93f0ab0717e435294aea1a71c548695431a86218729f6d14727da23d2ac0c53d0a86308aabfc13f212555f627783b90c4554c61ad9530aaf71a949f855798a9a4bcaabbc6bd090955d64018832aae71ab43528c46aae3456425847b185061ec245bc21b116d55be35686a518554fc639c905f27e155b629c8ad4aad70cc417551f586b647d49c2556986624212ab3c3c7078a34c2ab2c36d071955860ef956090a7214c44d5335a66a1d92a80c2e52a01558e8a383890bad558615a825caabf0f1caaa555d8b4a556e35e9320aab31b2460455578bf21a129d9d3b32a01555683f9436aaa70984404889ca7bb230c2fc93dcaaa307f431f53e58b4604fc9f2546b827e548260fd46b183d553e940841aa7571c3c9d55537aa6e2ab2aa6c5a7293554e6a9c8ab0aa9702cc2e05549827e0b5caa3d09305d95516266906aaa8703ec09255419066459aa9fc4cd0e1554f621e83b908fd54ee19790ceaa7314dc56a55378a762b2296fc1f105d9425e2a092df212d54d6a949533809605a2995c30906950ade1a8932b06990ac615b82b1015154c615a9488aa5f127c22c52db8e324b6c84b552d8b4e3c2263fcc7f0d5e1a9c5f34c7f98fe1aa45ef552baa561abc3538c2aaa57355c3548c14aa5305940b480df01254d663029358aa4f150c2a28ab0a14f16943608089214d3246648854118f140e681c8d06aa4b0ad41c650398a8e33aa6cbcc830a8a31d221fc197087d361e5728ab90a822b4a6b9cd491b32361c6cb83ff0d9240e26a1c44908fd34fe24f85c0923f005c48f4d359a7e350c69a8d729adf545c1a54d3f9ade34fca924d6f9ade35ec29f8d369a7f14e42a28d3eaa4b352429b8d869ae735cc29d8d3caa47159c2745521aa220d340c38164aa3f0d341a780712a2d54760378071069d546e29e8547155d4056558853f15a93c8e05680329e3f))) (q (ReplayFast.packedGroup 6 0xb6c16a93eb2a36262c2d38998890704d42cc86bb004a1a0c317848303d2189c0f886670a064fac0b4816b030627ac48f945d1e4617044d149eb83d207c439f88d1103e5524a8d85a71316268e4cc802f2c51266683584d12bad262e4f589a30d922662341c0250cce140caa482ed0e120b54afd951a88a702ac05a9512804b166409a86bb004a114c317848488a7009421e873f11a222ac40f86670a06552435d82ed0e0e0b6416d82d50c62429c7ce89eb13163edc4cc43b38ebe38aa012c5032a92166409a86bb0d06009416a82e70eba05a41bf86e10aee15a48014025826a1664281868303e207a462c83b3004a189c03986672a9257cc35d84530eba1b845f385a70aee546c0b38f232bb52f9e2be813902d64ddc175816b032e189c38585692a925564317873f11b620ec9d783311e463d7c5f38cc318d633741ad9167172e335a5f3c2f117ce402c68a4c5988b240a48414683aa92325c21e873f11b620ec3338de925be05ac38482d5032e1a0c62c8c7f20ad140e33385029f3b01cca9b45038b321aec3ae86e11dee114430386bb0b321d74370869b00e23bdc39f95f3026a3e7428181e9047e02f47cbd0291f2e41aa281d32704421aec3188de90772007496f90a505de05a43848703025615dc83c85270a063d567158e2d0ebe3d547e382571c2d140e46c96170a053e7630386bb0b321d74370869b00e21cfc46d883b026a0b5c11e92df1c1a3e5c09f8033069a0d8478f4f5fa04e3fb418690089e8306541a64e0d827605a26f4c6bb29ea519a129cde91f3a38341298f469bd337a412582571c0537a66f4824f1e8138ae7af8e2b04ae3f6ab0ac36d06ce2f62601c3670679140e6008bfd180a300cb068502aa57581ca1e4b97972e16345cc4cd78e1a4fbc66b952aac1b30042c38c04a01716ac8058cfaac03161c2ed55e38b0e162467b514981c606da814c13d02d1335e39f88d90e2a1c348a486a919be32dc2818cd6a04f409c3af9028a96304f4a58543d899650f2a14c0c52bc53456aeb843d279650a468a55f5852e0a7434d55f38b32498aaf8c2230675570e0c58122938b570c63c49a3938a27c400b91c106da268a3f4c0c10fd14dc690e9370abc702cc1634f5b80863d6aaacc1c90489551616b82eaaa4354846655537874e00caa92d5211966151466555218a865882a7ac3a70c6151de77b86bb0c0e58649f4c01d0062519a8a9c0e9022943b65478543151540ae249902aa1130a8412350178d02089a09ac6bb2c2a04d42d184ef09e2130cad085669b2f0ca41928191024531e66cb854718f13c8e7f48b9c826b04d416b9309026a04fc791500b99de0f046834f23826a0b5c35d95a11e46058ca904f238d76585409a95490c0e18c416b83511ca20a848a98f230dc251ea7f4d61b2a893c8e35d86e90eb2059278fc98b2c0227146c7c35b2a4934f613c83510dce05843ae4ce59e862eca64ccfc104363de209ac6bb2b4204d239ac71f1b1d094669f8580826b0944b0296150d7634f409a85331a6a40e464c804903d2091467285990d761d7426596150cce189c37086e7173a1cd2672c06d2c523c8c049473586fe398c155806d01063c7ca2693270e6a169c2df95f113e2031a39ac4cb0b32149c37a8734826b34f412896052c2a199c35d8c990b3201b403a81db009207a4672906b2c2658a409e84d3026a059404181b699cb33944e24fb985521b727dbc6a928e53c7e2cc847e9a9b128c20a4d3dac0a585435d86070c6201243048451012602c430385990d7607a43ae823f0dc21a6a66ecbf30b562fc209ac13519ba0592672c98b002e580415a8d3c99bb06140804cd989fe3fa264cc631192f1c1c1764c7f98d64e14b064c6b86aa0d9c1c746098c0e1aec77b869f03925862128d6052c2a199c35d86090c6216643ae86e10dce3e5c647801f0126487406f84d104a234d481c8b9d1b0e166486a95f111a2169c40f95d70afa10f40958c5923823c7c6cb8cdd18b70d548a24b9d85aa50f2128c031003e024c058820f243a037c05980af09a200bc1288b9d18b61a0e2cc90d52a3623442d3881f2bae15f421e812b0d065564afa95f306ae4512341d0d511a222ac6358be9194e32a42ff86a90d0531ae86a88d111560e0463f8c6b27d22f6a5cec24505e20b542b4870b173a1ccc18985c1202e2f9c3af8fb9150a2a9c1118a5a991f113423f425189a21664018801f03b601d404980b1015e02cc06f820f02ca04ac66c82511842578c64795d7087a4c9c64b8c9919ca331c8054c998e420d548a28823104e207c40388a911f220cc3b2838f19323edca3b4c999a9a58bc6cc4c97993243b464b4c8f89a217042bb83b70a1a4e0c173953684a31c5486a8cc311a2236c2d3881f1076575c21e8c59238209443a9838f0b8e33748a2833f191e088c5f14c5986da0d9c63f8c5929ea315a66cc2f105aa433c2b4870b0e660c4c2e08f35202e0d9c3af962719b1405e7c18fc71e42231c7514fb7844609827cbc4571ded31b619b8a4098b731b46064be79f6e3f6c4758f96973b422419142518e1a2f9c1ad8c5b27de54943548251067e2e725f3c70d2c1a0d548a2833f27de19f45f34f359e6a405c1c58fdaa85315a4a14562f8b9a58b41c590070842403ab16cfcb08423f42b14c5992c51400e7f390010ebe400ab14c4d3027a) (q (ReplayFast.packedGroup 6 0x1aac6b6423b847608b4aa452ef8306052296fc0dd09654b360c38382a593195493a481181ba0af4259887110214a6eaa290a4a52b399c20d954f00620c44108526382fe13dc8a9521d89220e74200521181d605bc09751df848608fc0eb86988f5700e43d551d982fe48428d5c6070d35379e2ca8de6a27b035402f50a78f16017283cc60d20553a36a428c6a9d130b2ca224d3d8b1222ba260c0e90982141250ac59928d5284634a8458941f17dc0e14a09a7fa24ba502c2cb05fd27d606981a5227a01724f2c81f0675274e83f81e29377161c2a192b4935701540298f7309fe3dea4c9c05300a21c1c37f832892eb163c9e34957a66e1902480c0d501a60e4a31fc9750c7e285400b867713c918fe83c8a0f0e2e1cdc4c989d30e76235c46787f1102618fc156890113565244824918d03b655a44dd49018e2e1cec46d883b11a222ac35f801713ca19d450485f712024764364838d14221d441ae835520c2255c4dd82d503b608d469e827c920347041b0836713760b741a58221046a3f6c508463f802e279433a8a0920f2283c38b873b11a222542fb863f043252dc30f81c314220ee485089f48c7f46ac00b89e50cea28244c99079141e1c5c39d88cf20a6235c45287f113a617dc480805300a218fc320849923b23a2436786c90eca28442d3847d214e076c50281c3043e16d427f82b923aa3a32744d079141e264c4e9801713ca19d450487170e7646ac46b88a50bee18fc8ec86410932236c41d88cf20a602f405d805300a226ec1aa838d071e0ae41c187651d123e0427f88caa3b30d848ec83671375476616e834b0d9208d450851ab93a626ac1b69079141e1c5c4e987370e76233c40989ab2922235c452801713ca19d450485f70c8223443f888951202014c17f82cf059a46ac0ed83311e8546ae30f821f073200f415c949ea31b0b2c1b182fea1730b749634993a0f2283c00b89e50cea28242fb871713261ab4a5750a780a2015426592fea12f234443a9480a0f3005c33789e4a0571ae496450298cc23462813c59d23193ef62458fbc85830a24160500b8b4e40aa801c59920510ece35983b28be302342f84fef8d4a56b27f6c5992b693f6e35295569fab1a94a1b4fb78d824bba50ec0cf14393d9635b8f649e9b03347a646838b261a0a7dac59929613e9e2ca93229f2f05bc85c4f5f82e64a6a7aac4891fdd1dce03387729e3f05c48a94e9b885600f402e48cb9f7a109484588cb0022000c94a4e2d8e1e532a715c70f115d387e09581649c1b0b6c1754de983b6188a6f2d2cd0e7535ce14e93909ac706842c585d69ab31a6c75f866488a701bc03684529a53047c68ac52d1a9a14aa681c587212d33d624993a499e7581cb0d4cf1861a1c2a42ec39d10b9337638087030201335e0418480998f033c7ea4c7f8b3231fa661ccf10d9233ca39ac7150e69197e32f870a9957169c2f64c9786ce29ba643c195070531feaeb85810b7a063c0634c59aa2e316263ccc79190d04d61f39610804b009409a86bb03da09fc373947a98b3168cb118032988b02c48d54c2184323dba5fdc1fd19fd27c6399953e93c709f413f82c3048d27160f89602804b199c012448385aa4d6a012c0250a66166435d89c525e6568424189f1002e279429e89e2938b009435d89c52b42361a4e2c6bb2b4200942cc81352072435446888db103e20ec4e2954917f6065c635952497f755240b3812b2b82549cadf952117cf088c98549c5a1aa236c41d88cf20a640e469a85330c0e132c9e78b9d18f227141b68f1b0d8e3c7c2d38ef71f2e4c9c74d82ec93d71b5cafa86e89333088c12e46efab7614e42a28cec8d0716e4997460b89863792304c6af0b1a537a012c0250a071aecad04025804a166409a816902d6060ca5584838d7616649f5850307c210fc09a84830c11140e27787050a0518261f3961103d258a48354483a7d61aec30384830a0710fc2778631099241aa241c43f27d60f9cb08902920d510fe1ea84c709dd0ece369869a804b199c01242538e5e4762012c599026a1aec1298485026a0094281843f1316308412995490b321aec1d995590ad21d7437386e10c120d6c0b4816b0256065c2418cc706ce31ac8fa88330dde207c601448389063e9a1d9d5490d7618c4305899884a7140c01289f1026a10fc34183e507a655242cc81350d7618bc8ef8625090201cc9939613089215a4174926304a638b48738243066202c4060943d036e35cc2e083b32a311a0e35d81350b320094281843f2a9218bc3128683133309143ae86e70ad2094a304cd2b19ea34a46558d211a061b2411184ad1f6910feaa48bfb185a30ec6068c47188a0d9c388858706aa1c74364876311e623e4457883b184210fc6354503804a27c42cc81350d76181c3ae89990a0618c4370860900e63e5a281c9990b3204d453689eb08a2140a4f5c9eb07d60e9c304947693d7498c35d875d03e24b7ca3b82ef02d20b54370857720f20dfc7aa49a3830e48740db499985ae2f9c09a859925be383435d875d0c0e26644d183d313d52f9e037807106a127ae1f583a70dc23bda4d1c6310dc23e5a4ccc2d725be181c35d8033047a477c34d498b931635ec2c48d589317161c2c68d628d071aec9f445038d761202241cfcd049e387a012c683004a1cfc468881f0cce140caa485990906) (ReplayFast.packedGroup 6 0x44944428499084a12dc1268633278a4ebc6dd82a5276237040be8db1042216b61878dbe849b109424c88c1234610141268dc70b5a21846e647ff851e1ffab81c297058e1c24b80c26505d95bfeaab96fd861236faa62c06929895bee17896f99b764d346d956f78c721264892913f0806004c05f56f581ba0a4c10d96f3884a3b9245ec217049622f2b78c67b0da15bbe4b68dbea4fb0004005927ca89f04a4a2780f9250d46b68d68db090c305b42bb8db302f205dc6e08db1054a0c6c1c2424d873a371c1cc8dc3000e00341cb828901ba122c3d387a50f3a21c445d87fd08b612dc12686d10c6618e46dc88611b9a15cc1f88db726ae5bb69e28dba90c30374144875f1b820a949d7919d0f6308746db424d8b120e741cc83a10026003406e848b1b3e1a9c239886110ca227c4618689049a0afc1aa87b0a65b5bb46da91dd01ee36cc0bc8dc12b624cb2b76c16f1e0636cab75c52127c71d7c6e6464b8c964f8aa93c4351b5d4086040816a9b0f108421290209a2f361c68b95272dd3151c56556e7945e28cc2a18a3aadcb299cb71c6af15815b863558a5eadbf34241b38cccac97592c63383751949592e1b6836718a9315eb25836d06ce315ab6ec5130a121c2ab0ad61517b60dd45f456db8a32147c86b4c6598ca0dd465156d98bee1902b6bc0d303495b566008c050a863032b69d46b14d95b46292870aac4b1ccc2954e698b325892230d6d11cd211846e456d188ce11746e3519b81ae466ca4f5029894a40a4330803108355b3e24585d3084612dab66c0e9222d4f3606593ccad975b1c25956c988ba527c34096c790d6215c22156c585e23d12a4fc45d293d5b0e0bb910b025d49ae06b926aad83456425956bfa78a4f0413e56bd828a3942b5dd11b29725ae60088400ad6f0d440c6834a992f325c53856b586ce0db462956b38b0e162c57e56b1949a290c0d08a20ad5f4fd406356ad81fa0522b55c20f06594ee61b693b8ad531abc13056a786ba0d5459656a582b6508a586c35b06ba2c32a01c59326414cce2c785911aa942b626194ec93ff201c12f49f3897614e426f495b8e7a42b482649518ed64cca4a6c94d0b1e16442c589f3280627fa4a6c9510b1a161c4a6940312b55a8e1ee8e8aa48301b40389240ad43155c71c569f8eaa5a7641d8c6aad3701b403890e4a3a301cc038806f23a24fd2b4cc6c520d15a5605b80b52d294916038806f24895a5e2e085930b015a569028382ad2701cc038922ead23053c0d3520580e201bc9024fb78d7e4c8271fc5a107c238fc7db568f8d4e16444574b33ad1e2ccc2c38b30ad1f162c2c78ccaad1b00bc26892a92d1757d42bd54f79a0e162c59e4b6da9ee3f525b1cb630b0e2db2b44c58b0b0e2d72b43d685046235bab42c033028e547a2ddc4490b7615eab41c5890b222ccab40c23505ca051c1a8523380e201cc919447d846a11f413e80e10121567e1b3959f18d559fe1af858b115d59f61e38fd4a0bf417c30f567b8aa23d82b3cc5a725c959de074817f022959d63c088a6ace717dc9ef567181c609fab37c0d71d3555563529554acdb1c6c6f2480b81ba202ab35c731065959a635c96678c1a1a6ab32c235047a07caaa8c7252aa14ade1aa8363209a0e3411092b6acc7020413f566186aa41b2b2fc1df296d5976286907a864b0c9419481912c3e50fc091499986ae2662b2dd3b504814c4e98992d6acb308c41a85219803a4862b2bc35b0719595616c82e89f9b10ac7e644e98b420f842744cf399e600ca6b9c4a71ae5594e2288edaaca30dd438d93d3940a4f4c86a51f58d564bc27a0c18f1e8128160fe8a049edb0a3c14582831ed906a62e681a8a1e7035414180a89ed3055c01f80cd00f21abc722487381d205c487944659ed21514a7b4463a90212ec43943b386ea0b2c19d436b8c1a0eca160c00701ae017c3c788710f1a203c006848f05824b7c8ce82bd1c3a0dac232846323e93a2e2618e8aac9f1b4c94e564d8522081ab25cca706ea31a2772c4991dc95926065805eac8f05cc06d87a6ac8b0a8c12350c9a09a0d8c86456438b4213c2b20c7110b1e22ba4f7c68113dd588601d9620ac7f00ec02e563d80560fb2b1dc03700f158e60788114ac6f4ed411f5635831a0d1c8f2563382e6434ab18c1cf238558be1d583ecac4f4ed485256238c921c2a73bc1731ced588610e805aac370e742488402ac2f00dc02e561180ee29b2aedc01b2bb5580e017801b0d6e1ad41f6433d85960cf2afac18f029157ce0c981269bb301a40338dd890170a2440582c0abb700bc1f6515f82e2457c08955c3837a0812addcf7305ee3f82421c8430f3556d63b485f2a443036c91055ada256099c0ec5557839e0a7c106554f81820482a88d511030a0592a9fc0f72b8554de24e83ad08355486006801322a9546e2d58a9f034228c2a8cc3a72a5d544e24d848f0ba946ae35a91aaa9eb1d5c13c54cb88a24aa2a58c2a7042552be0c88126a9570354406805e8eff1dfca66549f891212ca9b5c58b26d54fb629e93eca9230b5c3855485a0a65412a3bc7050afa16041da952ea8830d74a20546b94ca150c5305467ab7a29b2a22c36103ea0c92a1bc4570af54fbe267852ca7d70d6445753e98e1a16441ae93eea7bb01347ce53378e1e4f72991c539212e1cfa820c493091a126c8204d6d9b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x5b48dc821b2e7d26066e480d71c96237c6e280231b7205b40618293225246e43c482191d3601746db8dc3006a000c1d284350c5e104c8f883ed09e6260488d97598a2a36c288fcdbd21f71b8c6e74e4ba23e008c6dc8291040207ec6e090fb1c95447e31988df1b8a030c88f972fa4ea370a88fcdc9004636e40b6803d1d36447c3c281fd0f66224403380091b66044c0c58db091bf37240118db902da237c6d881910316064c0c28dc11b6637346da829100ce036c212906eae33107c91e48df9b92122c0118db902da237c6da80db2e3213fc6e68195031e37046d9936305220bdcbad57199b92237c6da970d8916036c46548df9b92122c0118db9030606240c38db31b9a370406b84ff11bd5bfe24b8dc50936124c6e78dc7075a36ba87dd0fb00c143261aa90c8a23f008c6dc816d221e019c6d9818b031a447a94ad3b5048d447e8d68dc09c9706440c697591b61008e01185ad252931b6b7e8dc08ee3195410740239b62008c3b847a19b7636dc6de827704962de23b8cdb5030e37040c48dcd0ee25d94ba147719b6a061c6e081831b66447c0e881cf18da36ea011d11f01a61dc46e79765038e073c6db8dbb0076016c3c2878d0f66203c0118e4b1b81008e0b6818d00464d8c08a477181a605b4bae970d2dfe0004001803b222e36dc144828f0f4236f43b88dbaadff447cb8680d302da5bfc02d800927855bfe88f816d01a65c348bd910f1b660a540c68dc0a48712646e7511f82da030492193af041e4f141098db72ec636ec17897191b9e01a41478db11b7e0c2488f8dc91b6a5cbc06b818326c6445a921c64f1b9e5d843278dcf0caa371424c92432dfe37340ca81892ecd490e05780c1041a555c0e38db7043a490c6de5767a23e36d2b7fcdc509fe373c319816d05e204643de884f2eae101c02c800d0022445c14a828f2dfe3702bb2c0c1238531b61a98c6c9c97392cb9f57639b6e0874b9f57619b6206446e0819327c55d7e2cd84eeaebb123c6e4575789fe1012b86c2f1252b0304b86820ca23f034c6e0816d0182447c1788e952aae084c6db8dbb0caa193c6e28dcf09325c743c497232c7d447e0698dc1018603043d08db7043a36f46df86e31b9e0a54bab8dc50caa083c9e292951b7613ccb6d80691b9a126c88f575782da0a5424c975709fe37340c78db326c65d6e0339116aeaf52e488f8069001a36ec203863327891e860698dc10182071ca2f93af1b8a193c6e7829509321e84bab5759a21236cababcdb3031e4f8abaad55700d236ea3d0c0f100ce05b406087a09ba70bc41064771a1be0dec9c5410f839e36ec03481c71b6e36c4baa84ff1b9a06ec319810f0416073c0e882a5032a15dc6e9410f9b92371c1ce803b23461dec423810f0ee1008e32781cf1b76071c6db84f3006200a401197531b8a13fc27c8dcd1b96129c83b88e91ea20392baac1cf1b76071c6db84f3006200a4011828f1b9e5d4483b8dcd09fe37143309753894a106aba8c28f1b9e0a0c6de864f11d15d3e0c88128adff5bfc6dd574daaae36eaba5c8710f795d2614c93c104265c646db51c981c64722ba3c4890736110aba2d3e31b9d5d0e3af8dceae83122c6e4573f8dc636f2b9ec6332e77372414f8dbb00d20a646de82a71b9e0a0406e848f0f4e1e7c45d87c10da21a043af8dc71b9a15dc6d993632b870cdc0994e199b9e102c3af8dcd0a1a3862a38c17d05ee153c894913b227e003c104454f8012002c2a7544f843651c270cc5b92636372c3368d16917b36c40bf8dcd02ee36cc31984f3038238646e0829b1b7a0aa46e7872f018a02f405b852d081e15dc6e38681117a36dc83e803301fa23b270cc28102fa0bdc70c820896fb18cc6e58281009a36dc06b842f2c7e1e148838b7d1b760a7c6dc82192b852df66db86330442513c6dc82991b7a09dc125821d16f95ce61c588910faa1e9441682f1061e0ddc8f68db1066636cc88b96d701ce5c82b9bc17102e65cd66d8831b1b810af6141824b05795cc607c961ca89f06fc1458219040943e601d8dc9019202bc0538489091612342478dc71b8a37346e783ad0a425434a9b841d289e198417897191b72080c87c805e91d3038c6da8dc9019202c44748db92e625cbc1075733a1f60462b98c0c91b92038c6da88e91b7202c4b998dc52e62083ab99c0e31b6a372406480b3015e109446584ff2c7e13cc6e6878f231f21c48c785c0ae6303240718db5006205c4059841508361074279963f0f0a1e243d9971d0232370417895b0ae5f1224245848d1b8e37146e696db2a6d23a603481710516086493c88e9291a0bc4246848f1b8237347888dcea34f04846d851698506092c8d39168ae5b13cc27f970ea52705fc0bd81751b6236cc9498db4ae5714846e65697832a1a54b4b57299b7e44346db57278aee371ab92c67b048d5c8e2128dc8ae43052c0a4571f82e60a1c448571d80d20a34894571b8c9a54dab8cc2192e2f36fc1878db8a6bb0ea49ae562180a6588402d8db7006a071c01e80330752370ab8ac17d1b7e0c3c6d8563185020a0c14282891b7636e4b188dceae2736f410e80dd05124f1415e824b1b75093612684b6ae230c0c212821d00765c1ab87c1291b615c360e381d105d95c2e0c387deae13168c986570781ae017ab82c0dd096d22e6b7a8db9038e037442a88691172) (q (ReplayFast.packedGroup 6 0xbe46e79129224a039c0168dc7088a091c1998f7f1b9a128c6e28dc90c72468a222cdc7090e019c32f87a710be19ec77b8487005e006c2238445073a0e6c22d8dc51b8610d41f642f9890e039c01684a5094e12846e28dcd1b8e3dfc1ce91c285e703dc6d9806701f2197c073802d06c205e4179831328da442c3498487094a129c25087a71b8a37346e3885f1efe0e7419b82f9088d1a4e17980fb01f2192ca36910b05e60c4c07b8db302f20d843e48db901f603e4073802f005a588c3498dc70fee480cae18dba8d2700bc17986932be6371418980f71b66019c32f817901f203ecb1187a710be0e7436e867b088d1a4e179831301ee36cc033865f02f21f246dc802f01f203ecb1187a710be51b4885836101ce00b46e697251b8e3dfc19b8dbb24061a4c33d870b088e0e746e285252ea55c966d987f72dd711642cb857c8fef19ec34a87f71b75588eb118dcd092e124c6e28dc72da35d4cbad96d0ac4757ccba08dc4abe71484ba9546d85e60c4c07b8db302f2019c07d80f90cbe02a41d08dcd1b92122c2448dc51b8e14849439536874312346e442f385e60c4e06b8dc885f319ec9018dba85e7373c07b8db302f21f246dc80670cbe367cb1197250f4a44a48779125062613ccb758dc50c723d74203801307420e7c10482f905e636fc3bc88cf084e1ce46e5874b15dd0c4e9f19725005e3fe46e28dbf2be61f246dc863901ee36cc033865f02f21e94877836101f603e400d802d05e20c4c72182090fc61c2c6dd81bd043651b46db8dbd0c0e59949c5572581f203dc24d8499092a37346e28dc7212254dab11c0232c461cbc3988126ac47373c07b8db302f20d8403380fb01f2197c073802d0e1618349018dbb066e5d74054910b0265480e1a682468f9316b43e446638cb6198c38551c3888e0cccb924e258046049c397962298db00b410747c9805a083232fc7c9050200b410687c90cbe373c14a8c6c8cbf1f24140802d2385196632c865e8f930a040108027005a008c6dc8285051636f46dd8e250f9246dc12047c99b720a2c6dd82911b825d841a3802f004e008400d95171c4a0a4c6e7802d0d261f246e69763099e480c2918100aec7134cb4b47c99b720a2c6dd82931b9e1a546e3867b05223704bb083471b660ccc1428dbd004e38940108f591b6a372405380a301ce00bc2e68f7f0f861f243c4885f110e111c2db8007073a13cc6e2950d083a1ddabb0cdb900460a446e0828b25b236ea712cdb905223704140802307060a4c6e784a11b8e12946e2839d094e3734010828b1b760a146de82911b82029c05080e7005e006c01383332a2e0d1c6d98f7f0f861f2442f84470cf638946db81bd00761dd225fc30b050212fabadc4a10d224e8ababc181265a0c2c6e057498b92123444396ef0b6d276699385c9091a035c21a8dc31d365bbc4ec8784addf05fc0bd81811b6236ccb778dc0ae7f1724246926aad8f008c09150e3891a035c871444388865b6c6e681d103a65b746e58dcf039e36ec1478069091e035cb9f92c91b86132c86b85251b6205fc871d0e31d355b162478dc708c25b14340839b2d8d5cfe6e78dbb093a10246e386a10d02351e2e4842f2516351a221c031083654dcba98417090e128c6e38dcf1b9a110c6dc81cf1b761a0421b84351b96370c9bf85c907365b1c4734443894637342438442a0df05d48374443883a10dc21a8dcb1b864dfc2e4839b007a239c7f9886b0432215c6db8443039253f63408dbaa6c70b7ca7e9502a2e705c4073800326c65c848b956ed82fa1e2406b971d1b761e140048891052236e432793c4a05305f406b939f27821e143c488450f66046408984f30012004494b8dcf2052371424588c12e3a18ccb7653c181ae3a6c6e183a900ba1074212842f1b8a372c23d86552dba105a9cfc17d01ae000400380030076044c6db87bd223a4f044278633118237143308dcf252f123c14a912891d337040c081731b9a36d407188e8a27b36ec0348dc10f0a1e24448939f1b9a23a66e0817d1b6205e46d980f702e636d401181230b7206da280c21b2279013e039849f0dc6373c6e28dc300464a5c31986391b724f0414c91b31b6e013c9e28e7f041e36ec01688e90ae614046d852978916035c94b56c581ae371c2308489096152e601183848fbf086c6de477781a60172202c405030205d46e08db50536008c3ef4405884a035c24c828f00d202a444887a721161e1442794b9080a18e46dc93c11cfe36dc178803b00be5d246d884ff2d724762202c069051e1264a5c80d70f4a43bc3d3884f084a008c3bb9757080a36c427997491b725b1409354b981ae1e9487787a7109e1094011863311825d5c20280131b6213cc09382f104125c5a893c41f224d405e1479016a9474f146dc424b80d2092c89948dfa97210020b6c8571ba9008e0b6841d1b92035c46f8dc5004636e4061842f0856372c6e19275254e3aac319864d09e614546e68dcf1b625bfc1499471294637040c68db282db372406b88df1b8a008c6dc816d091e12342448dcf1b9a371c0c98195031e0eb46d88dc11b660bdc884908b0f16396ea938e4b9d36370a0b6cdc901ae008c6dc816d00ce00040048db3031606346d88dc11cb618024c0c87111c905b60118db91302373c0b682852e7d05b64c08dcf1b92035c72580231b72) (ReplayFast.packedGroup 6 0xa9408dd6fd0419013e18986331b821924327811b022e37146e78499017e04ac66e8db102ee019c32f80e7005e006c0108027005a1e9c89d884f09e613fc27c8dcd1b9604b46de914d1b920b84aff8327209e1d2c8d185651b8e10e4027412d817e36c43198dc10c9e373c08d81171b8a1264179802d08c236ec0968333047e092408b8dc5093202fc6d8817700ce197c1b382be825b045c6e280bf1b62019c0bb80e70cbe44ec27c8dcb09fe37343cf87c11ebe04b46da814b23a5118608b8dc5017e36c4033817701ce197c89d84f91b9613fc6e6879f0f82492c19b814b1ebe474c6da42f382ee5cea08dc1171b8a373c24c80bf1b6205dc033865f01ce0bc41798dbd01aa555c3cf8dbb0f82570a08bc11b0c66045c17880bf1b62197c0178021004e1eec6dc82f71b82118404d817f02e205dc6e68db51b66128c07e80ff269a3d646dd8dbd0382086c10291070f0a19fc0304461817e36c408b87bb1b720bdc6e08461023618cc178865f00460e143f2c29b054236f46dd80d5043653123ddc6550235118608d8dc9091e19346e7411b9b9200bc08d8415083a02fc6d880d70fca37343dd80a502ee36cc21a8dc31d361e3c43884b30aee11823fbc03d23365c9a3ddc02f0236106c05f80d709e636c407381150f76422c247878b1cb6373a3f2c0d7017e36c40bf848d0f7700bc08d8415083a106c27980bf1b62197c07381152236422c00090a68c770d1c6dd411b817e36c432f80e7090e128c24e8dcd1b8e37240bf806b01ae446c6e480d7017e36c424384a31b9a05fc32f849d1b8e01ac4488785005e13cc27b84171b9610cc7254117822e128c6e680bf1b62121c0bf8dc901ae039c32f849d1b8e01ac88b41179b9200bc31d84150c66104c32f80d70fca37342868dcb0fee045c2178dbd0f76422c08d90ef0f1636e402e800504111fde017863b08261f946e6850d1b96197c08b87bb211643bc217878b05f21f1c6dc47e581ae00bc31d84150c66104c26784f3017e36c432f80e702fe123489d80670a9e36cc6dc80fd0cc518ee31d908b0f161f946dc811b1b7a372417cc0d51d364b246e1411b805a046c14c82f88fcb18ec845878b0f7643bc20e865f0f8e1f946de809d02351f9621a8e4b1b911e863d0805e8f8f086c28087a1800a080a31dc41d017e36c43d08dc10f8e026c052817f023637346de863b1b72086c08b87e51b91045e05f8db101ce13cc08b47e58cbe00bc011841b0c66081c8c787ec8c770a9431d47c7817e36c407381128f4302fc6d880e702fa044a08dc0bf1b62197c073802f0f420a6414d82971b7237046dd817d00d2046c18991288f731ee472147a1817e36c432f80e7005e00840138023018e03240718db502e2044c88b908b00ce00043c58db300ba03f407f867e8c7702fc6d8802d02fe05dc6e68db30aea03f4331820e85f35d746e78661041d0bce14c802d1ba504ce25184a52e89046e88e913f023647fc72140fb85e2084205fc65f01ce00bc07b80f901f636cc03382f305f202fc6e7829d05520a8c6de8dc11b76035419b863b02663714af98dcd2da2371c7bf8493220504ce17980bf1b9e0a9c6dc87e5054636ec14e8dbd043646fc17880230266049a1a9c1b71b6904ce17980bf1b9e0a9c6dc82a31b76070432f801b053a36f410d80f71b660aa46e0833701aa03e41a982f900ce03ec073802d0f4204cc3e3910b0ffa02a41128497049237340f9852324511f9617980bf1b9e03dc6d982a91b820a8c6dd833705f2039c3e4c6370fc918ee05f8dcf01f603e432540bf85f203dc6d9806701f603e432f863b017e1f248438dc48f931264189879e817f0bcc05f8dbd053236e407b8db30536370414b8dbb066e03e41a987c91b8a18e454947c985e602fc6de80f70536370407c80c5005e106c84893e28c7703dc6d982f3017e36f414d8dc1052e36ec19b82f901ce18de3e08132817f02fc6dc8dbf01f203ec016830f1c4a084205fc21b01aa18dc6e6849b05f203dc6d980670cbe44a489287a521de008c31d8dc50c7202fc3f1801305e2101c27981268c770be407b8db300ce197c17980c501f603e4017863b0cff1074476463ba3724674319803d2e5d18debae80d505f203dc6d980670cbe44a417980c5005e008c31b8dc50c725bdc3f1842705e248246e546378a42106c2098633083a46e217cc2f3018a02c407b8db301f603e40178021004e05ec0b781791b9a36d46e090771eb20a946e78dbd1b720be46e28583adea372217cc521210e106a179c0270042008c17c80c705e637046df830b2b610ce634896ea866b0c2c6df42f985e637043e48db901ee03e418982f9066a086c6de8dbf06a2496a19ac0f701f60cd46e284a3093a160a19acdc90f9236e418982f91b76070424380f71b66019c32f80e71b3e1fdc6e784a7094237346e3817b084a0e7405491290f4e4554885912510be18dc31d8f7f025e48742238441066a0ce427d867f20cd1fde0e0848701ee36cc32f80bf0c721fb4a62884f02f623046e6839d0d27127c6e342f985e6370417c8dbf088b0c2c99642f9890e1f246dc80f71b66019c07c865f01521e9489487a7221643bc442912510be0be46e78445093a37146e486391182004c05f821b1b7a5bc401697010481111607b8db300ce197c24387c91b7202a488587a710be))) (q (ReplayFast.packedGroup 6 0x4494200972d05e21e82103c04f004605fc6d88207243a213442790ef0f1e0b043d0424b9b9e129c6e680d7090e071c0e78db71b760a0c125929302fe0604b9a437788861dc217cc85f094636f41bb841b09e61484b6d8db105f21e143d987de9053035c152829f054e37046dd8dcf02fa01a494b47df8422083c17882a5023205f46e0437786ee372c21780d700620e5c1d283ad1b86371c24493c51a3236ecb648dce86ef10dc9a843219b7e0c846de87df1b910c86146822100d25cdc06982f100a6013c01182ad064208746df8db72e72071c2438377105601744168dc3009a20a2415c48700a6013c01a803d1b8620a67ce92c91b8e12446e2437787161e14415882906660dda416c41d084210b4b7f8dc51b96373432a93509057013c01187850f1620a43ed91ed2dae5c846d94321ae6e0bc46de80d5009e008cb7e8dc1071620ac1908dbf061e0c441828db12c4245cc9e1482b9b8236ec0378db329b20cdc4b44321ae6e0bc406a804f06660b741bb882b105a1e248909621064236c242fce7f1b921f966df87df85e20c3c1848311060a36c48148dc08f9300ec064877700be36d410e80e31b791eee10d80d50f120182160c2f1024104366e1803d085e086c8cd8dc70f1e1e143d9842f04360a1406a8023093a54dc93a84f31b865d246e685211b621ee46e0810d0582492408c42c182ee1fdc6d9410d807a1e148838787085e086c14280d51b3e0a841548dbb1b9e01a48df848f11220b040868e488f7336c40be91ac87fb12646e5828901aa109c1fe8dbb00d2197c6dc821b1dc9197e6e58427221a398c6e0830f1b6213e40be96ba87fb0a2406a83fd278a086c6dc45838c0e18c21fec4271dca528a189c1230242142c28b960e85e70a9c3279442842b0e94a934207809e008c91c411b8532046a08bc6b904fd03ee0ba93a0817f0c146df404f822e37140278db3017e125c24897271b9902fe6e480bf0626045c6e2842501f6213c3c7806081f7045c6e2842501f63734103804f1b664874b9340bf8b06373c1798db901f637340108027017e36d46b987de817f08542c18dcf07fa0c4c10380bf1b62197c07395f68b070c4c10381171b8a02fc6d88dc90b06232c6da45838f72085407d8dcd0042160c6de8dc9040e0bcc6dc865f022e371431c80272722109424f94291eba08646e3884d1b6e221413294fd0da11ee66e481171b8a0bcc6dc83130cbe5bca2c1c1171b8a0bcc2c18db8842b081c1798db901f637340278db3017e36c432f80e70aee371c0358313042a373c1548dc102fa46a210ac313009e36cc07d8dcd0aee371c10382f31b72045c6e280bf1b62197c31c9471275a370434082a11b75081e18981171b8a02fc6d884f91b9613cc1798db901f637340108027040e05c46da85e1042a373c3dc8dc92dea36f4a2e93908f7303147a8420785e636e408b8dc50f723704103829b05420aa46de8dbb1b9e01a40e08639289d081e10382f10f7252e46e04207817e36c432f80e7040d1ee605f8db105e636e432f80e705ee081e10387b91b9e0ff488b47b985e636e408b8dc50cbe18e43dc9129224a44fc10480132e46100a3dcc0fb1b9a013c3dc8db2840f03ec6e6804f1b66081c3dcc06b2e4d081e3dc8dbd05e636e432f9129227e081c6e782a31b76086c8df4207822e371432f86390436081a3dcc2f31b72045c6e2865f053a0a5c6e78dbb0c7201a48748e4285e703ec6e682f3053e36ec1538dcf00d2197c14c8dbd01aa02fc6d882a51b8205f43d3885f009e36cc08b8dc50aee238c6e342f3809e36cc07f802f00360084013802d041a083c32495fe842b129c7a840fb805a03ec6dc82f3054a374c07d8db905e60a9405f8db102fe045c6e284ff009e36cc07f80fd0cbe039c01691d90f7a213c189913b00d201ac0068dbb1b8e101c1a38633205e085434b831d0e150bce18982f28cff18cc10742f39b82045c6e280e7017e36c417991d9223a03ec6dc817f09fe197c89d971d1b760a7c1fe974285e703ec6dc82f1017e36c40bf802d04225cf410640fb817e36c417982f701f63702179c1171b8a0bcc6e78639017e36c40bf84ff0cbe039c189854f227503ee07d8dbd022e37141798dcf0c7219fc01192488cff045c6e280bf1b62039c14b829b1b76370417b87b923b10bce07d8dbd053a0bcc1fec04f1b6600b4034806b1b760ff46e342f386260bca230c6952c8903ee06a80bf1b6205fc08b8dc509fe013c6d9865f005a086c07d86391b9e0bcc034806b1b76371c15183fd8d2a051c12342f3817e36c432f817f022e371427f80e7223503ee9589521080d013e07d8dcf009e36e405f8db102ee019c08b8dc50cbe039c1898dc90916336488b8dcd05e20bdc15fcf111b8103ee0278db9017e36c40bb81171b8a197c31c849901f60bcc6de80d5057e0bdc3f28dc085e703ec08b8dc5009e36e405f8db102ee039c14b829b1b76370419b82f70f923d1207dc313017e36c40278db9057e0bdc6e080fb29710afe08b8dc5093202fc6d881770cbe019c073911681f7045c6e28499017e36c40bb80670cbe039c1788313222d013e016804f01f603541fe8dbc81f704ac02782bf005a0bcc14f82a5053236ec6e08dbd01f61182179c04f18d90afe08b8dc5017e00b424c8dcf054e0854170812d89a60402027c02d009e) (q (ReplayFast.packedGroup 6 0x4841838dbe849b37241d08dcd017e092c6dc828501aa086c12687b91b82081c6e28055091e12246e78dc700e641da14fc64d271909361038dc5009e008c091852107423732103cdc907ea02fc1258db9050a086c06a80232dea081c212848b1b9e09346dd80710546031c0288db1062623f48c4424d849636e405f821b050a122c06a84250ede18ccb7a8dcf07ea081c1268dc105520a7c1898db124e201cc6e3839d1f721eec33d8859088d0c4e0bb817f1b66373437086df0ada1d7214fc24b1b7201a42458425017e0a1410d80d5231109361258db9038201a42458425017e0a1410d80d5009e008c1269129198a44fc2798693040509362458425017e092c6dc82850436013c011817d1b62093410187ed220e1e142808007024613cc93f424d82fa11ea125c0bf01aa013c029824b016e0a04153829f054a373c6dd8dc100d2372424783131b8a10943d28db7038e22e412686330ca61b443af86811b7e37346e382f310c2449c6e1424d817e03541258281054e373c14f8dbb054a37046e483131b8a10943d28db7055a093424780690046398c1908db51b7e197c3a586790d761ba42f381b6862709346e4824b053e36ec1538dcf018a02fc06a92c90caa370c993839b1b8d093612582a71b9e02fc6e4829f1b7601a41528dc10502035420e87a51b6e0c4c12683991b89093620e848f01aa09343198e6306ee398c01e8dc308720ff4867424d849a0d4a189c0bf01aa092c140829f1b7610743d28db7038e372403480b700a6013c6df83991b8a0c4c202865305e50e6632a88df05f23732189cdc3017e36fc06a824b054e373c14f8dbb054a370420e87a51b6e372424780c507ea0e6421d83131cc60c841878db51b6220a4892840109e613fc7a88dcc8627013c01186330c9223041899125105236c23d2c03b043a017c3c6880f05791deea9d8678880b014c027821d1b6e36fc0e38e6306220bca1bbd71523390bce173935c8497372405f82f31b8a092c319864f0ca619246e78289049a0d4c10e8db71b7e443474a830f1b820c146d8875f0e1605f46e6877b0ae6371a1a9c0d50bca00d4003803d007623046e18db7109a18bc0e3880f232207ca126c48b084a03543c2878f108a21c4126424b85e6371405f82ad00464ebc6db803b043a17943c6880f2e26083c125944285e719541bb865500461294a2140bf9b7a02fc1798db90caa217a179cdc91b7a02fc02a80230f4a0bcc24784891b9e371c14e8073018d0bce6de90fb1b7a0d4c1798dbb0516372406b87ff00d244a489f8e4305e21e9405f8055009e008c2028dc700e6031c14d88479b820bdc8d344059b7a0d4c1798dbb0516372406b84050fff1e941798dbb038236f405f805506a6008c05288e90536031c37182c700e6373c1248dc70d021ffa3d2c2f31b760a2c6df8dc901ae36f405f8353090e128c24e84a51b9a371c6e784052eae05fc6d844058d0201a49fb42f385e608646db84e71b790bce6e480d71b7a02fc02a8353004636fc20291bb05e6121c251849d094a36dc6e68dc71b9e06f40359469052643bc4719154880b36fc6e480d71b7a02fc02a8353004636ec034828b224644fc8778847080a031c24384a30f4a3734471d75728aa36c2202cdbb00e625ec2028dc6908f36ec03480d7053a0a6c6e78dc111d24a5a202c6470c9a1a846e7868112fd0bce6e48dbd017e015401191bb1c2612746e18dc7007a10ac8cd40bf817e37141a980231b92035c212848b080a371c8d1912510da0bcc6dd8071236636e437184b31b9e4dfc14988e31c2608646db447b85e24cb46d842f3844210146e38dc51b92109405f8023108e36e423d829928860bcc8d986a10cde27bc6e7484786a6468c423911303820a2c3bd86e31b9e23a480b829b23011a4e17882f72e1d101605f802300e646cc6dc8dc50dc6373c6e486e50dce1d7414988e3043236dc2738dbb080a15ac6e644e7852e51f205fcdc506a6121ca59875b28521b8c6e78dc90d2636e423d96bf105a194c337866709ce371c24f8dcd080a36ecb8180bf0e15139e21280d70046468c892886d096e527c25985c31b86116c1f484e70b46372c0da96cf1b691a4e12484870526238c10c8db704ca36ec20281c10d25238e06b96f2905b555c86f827c8d271ffc6e686810d251796212970686a737243718dcf105a36e431c8dc50c660d4c9938dc7092a01ac02a82930046035c47182972376233416384a304ca1b9c6e68db70eba086401d89691b96443c0ba8db50bca51724b4c42f0b9249a4b8348e381ae1b8c6e7882d1b7218e46e2863306a64c9c6e3849500d60a4c6dd81c10d020e6c6e183a524ea105c6a680c52852373446682490d3a405c6a387fd1b965154bac439b892a10ac1cd96c886a710744168db90dc6373c1498437086a37246e188e3004601548dd8dbb007a372406b8dcb105a36e4247835300e6031c14d913d00b90d4e6e480232d8a170c2e9835291c7128c24e8dcd1b8e01ac46fc4351b865bbc871482d8c66008c14c94430dca5afca14482ba1ae083a3efd72b1b61110e1449128801b122c0b8842309f2110c00696ba8887108c22147a1809e5b1a221c17109f2237a160c48b083e47e2103cdc51b720a1406b8487009e008cb7a8dcf0942129c6e38dcd00d60e7421282070f4a224489490ef0f0a) (ReplayFast.packedGroup 6 0x38c6e48db502e200d444891290f0a449474d805f1b86001c0019117223607f427988c11b8a04461d2921e806b004c6d880bf01c636d40b8806900ce5bec01a405f817e032405980ad0156013c74d805d1b8610bc212862f009a372c6e291f10e9649d495383a50662581c305400b802636c405f80c9016637040be800b1b7a37240888db905ee49e402f8db68223002c6de81111b82081e86f8db7007602fc42f80131b6237240be80c9229a555c0e88dbb0ca65c743c493c080170444005821d0436092c6db81c71b71002e05f80c9002636c46e0817d001652346dc400b8222002c01d8db70403071c05f80b10419002e0098db11b8205f405f80c9221e04446e080131b6202fc05880690002002c6dd82011b6e072412582070f0a441c1268e951b71093617b8202849702fc058821b041a36e2103c0bf0192016a100c111002636c46e0821d040236e417b896484035d54088cdc1022236e410080671b6601ac6e380691b764f146df86490e620c142bc870a8403004c6d8817d017e0324058889122521e148928dc90fca08046de8dc306a608746db945f275e371431982c08403004c6d8817d017e03244488785016602b4055804f0fca36f40728dbf060a0c440998db72e224b246e24133838e4d72088c2f1002636c46e0817d017e0324059948d24f2086c6db8dbd1b92017e01a88912252445c3c2913f0006003c74d805d0412370c212863324ea371201ac0bf1b92004c6d880c900d200246dd81131c26422c6e1878b1d35004e0998db90402044401a80bf0026038c6da80c91b7e0c2c6e0817305222244034805f1b7504466e487a109161234b958dc480bf04cc6dc805f043236dc05f801301c636d46e480c91c26370c74d86e30f1e373c438975d022238746e5405f826636e410082f1006a441c05f801301c636d46e480c900be24248df87891b760cd46e081732c9a0a4494b86331122373ca2d84890d2a371a100c0130f4208046dc885f0e5e081a100c0bf0026038c6da87a1049637142908dcd02ea372424685151b96174c2178e37006a0324100831308162ebc63a89e704990c4e5e68c8d126a09360fc8890840302fc00980e31b6a37243d0824b1b8a14546e585d30a4238dc6e6803509e6032431989d91b8e03ec0fd8201171d092e01a8845002637243d084f3084a3d7487d4207806a211405f80131b921e8427980b110be437c3198db728ae453428e81bb1b8a43e49bc403580261e8401a8db910be1cbc1038dcb0a16435c8a680352e2d081e3d080bf002600d46dc885f0e5e1e146e480c9015a02ac027842f0f923a6c6db8dc321be071c18c935c806b21f44348785017e004c0718db51b921e8427980c900be08646db8dbf0222372c21785d30eee3a6c2a480351b861354709862f1b7647c41458dc50916212422288e8822302fc00980e31b6a37243d085150a2237146e6842511c9017e05f801301c636d46e487a109e6032490b8dcb0a2a14446e28dcd091605d408882911b7e12fc6e040138f42004c6e285151b96017c2178dc880bf1e840098dc50a42373428a8dcb1b7a04cc6dc80bf01921eec4368dc9091a172425b40138f4213cc02f8785108a5c8c6de81331b720a1405f821b220e013c6e480e509161004009820305e2477202fc04f004604846de81331b72086c3d084f3017e032405680ab009e0bc439982071b9a146c2888dcb084e1f2402f8db7007a0c4c83e935d1b85081e142821b017e125c08881751b6a0c0c21285e50f8e001c93f87ec822302fc0648dc9084a0442099c04f004616b40904111998a00042f2410d8a7a150c68240bf840e371409980bf09465bbc6e640bf840e371405f824b1b72086c09983771b6205f46e0802300aa4d9c6dd810d049a1e1488391bf0222292a1bbc10d0f4109360868dc9040e371405f824b1b72086c06a835300c2370c20e822b874a104a086cdc9040e371402a80bf049636e410d80d5004608ac6e093671b7604343199123220e1e141268515242e372a126c0bf049636e410d8dc90046081c6e28055045637049b38dbb021a18cc89191070f0a0d4c6e1840b026636c40bb817f1b66373403785190a1a031c5be88bc821b04cc6e482071b8a02fc1258db9043603541268db102fe37342868dcb085e018493a810c849b372412682071b8a092c6dc80bf0a2a14846e58dcd085e17243dd886d2e0908ae09982071b8a05f40c087de8267372412682071b8a015405f824b1b720a1410d80d5009e008c1158dbb0266370c01e842b06a646743c2806b0016441c6e38203093a0bc49b38846826708ac6dd8071049a081c6e28055017e092c6dc82850436035401183a5026644a40358dc7093a4d9c0638dc105460ddc3198e1924fa107483d4377840e37140358dc7093a49d2099c22b1b7601c41038dc500aa008c1bb8133082a4d9c06384131b820a8c70c4133a27e02fc06a824d049636e414282071b8a12746e3806b0f3e1f0410d80c5045636ec01181331b820e1496c82f106660d1c101924f1b6504ce10381331b8908ae6e4824d040e371405f824b1b720a1410d80d5004601a40e094c5276244a431987fd0f120d4c6e183a506ee4c9ca3084151b8e373c0628681101608ac1b392011b810dde05f824b1b7210743dd4353807a10acb83432182e236d2189c04f0046)))) (q (q (ReplayFast.packedGroup 6 0x318e63f8455018e2ee62df8e6897630d7c03b859120ba098a5d7c5992b4d2eb638787111a712eae3068611048d2df6357967e96c719d40124ac996c614fc5644b63955a14e45574b2ba04a54e456549ef80d2450a4f3c60529d927661938329054a20aa4bfc5852ab525eeaab92c306a20a940c6838492d30cbc93b42e985d21c0c3a6496585aa3c8a495d0b705fd1ad62c58b108b071ad42c148fd89964b9247bc8a32aa1210e24584b2879314d447b404380860f24421807a91d317d437894050d35238e10387052995237e1b394ef0e7e434c46d85c72d39232e37c95b2917b14f4a6648b986ce451a43ed02d245d218616a870a90bf1624a7f484d82e2069a423c0e3035d080e30382070d82160c7b281c9009209a410148298c9e52c2407c80b16160d54584480b86b60d5c59547ff80aa57a2270c71109c11f9672c8e4d1c6638ec7188e468fbf1f7c3f28bb88fef4a0420947ed8162494a3f2cbad0fbe0f045d847df97562eb23e4c191054a0df23e3c0eb0f55110624984408f8301240b447bb84360a1488742258382495411247b9940a59d4aa847b18f463ee41a547a585aa120cac947a18ece43623ccc6bf11111e3696981ed07411dbe1758e9d05b60492361d281082d1a4e3b593288cff314463146638d6e3eb2330c031047e0914151892a8cbf150c9e3463b8c2a081a305c02d003607ca2f3c359278d16b635c823504f915b635e876b20b1152635293368a371b4c83c45018dae48ea274c3c703c512fe0f5930688f701cc24f938e8897112c5728ad30a6a2b72225c44b2ada2b2a225c5432039111e55d8abf0a862b1a222c0650506093c89944438d663bdcb1786988267014c0994405898a1c5498d84ef0a660ee45b643fd898613a21d0c6c30c610e6e36391aa820b1eb408243998a664c6a1bbc22305960dd41ab833a866b0db46c743218e061c04a5082ed063b0ee46f443198b46548a18ac66b00490c4e25d83c70b1a1372188d2e31fda3d0469f430587ae159a181c35b1c590be600d952885831ae411a869e857f0c341c242bd8066093630a823d040d092ea719306840f1144930420583d60bb2101c08f01624284120420196c6163c2c58d7a838f1d643ab847e837b1b14806411b891a0604448410f85524e4a05fc0d90885029e64b836d06ea2a1202fc75902d5013e06d927280270a64163400b80963e72003c44b000b1adc94e4003800e0bc40058db9002636c400180bf000a437c6db97512e990016002805e800f001405f80e5001636e400180131b6202fc0538dc1000e36ecba88db7038e046a003c0a71b82002c6dc8007002636c400280bf0192013c0e780351b6645ec01d8db7221a099494d40a7817e37240058db9000e004c6d88003014e028c0648295273e373c02d87852dda40da01ad3992696008e2cc90208017002c00140078006001c6dc800b850a0a4c88f40078006029c0038dc1050e36f46e487e5040d001e00180a7000d001600180bf01c658c46de4003802602fc0648003004600140878303091a123c0058dcd1b9e36e43dc82be800b00d46de821b000a36e2087c03500bf039405f4005806a36f400180050f6100d6001975d21f5008e00197411b8a02940098db1017e032405982f11b92123c2448dcf1b8e0eb432695270836370c27997331d35002eba08dc5091a123c6e68dcf0cc20be2002c1c7017e02c4107945f0c9e490c6e24003801600146dc8003000f5bf40098db1017e0324058820d042643846db821d1b7a038c32a8dc91b6a371408788ca8007004c6d880030642000c182878d101e1e1442280131b6205dc6d9800b000a36e400380351b7a008c18a831d00be37140de8db7040236ec0e783472696045e08b902e840302fc06482bc837b02fc18180b1015a02ac02781c70266370c33f82c080bf02fc18180131b6205fc6e681771b660be42ba8662804702fc00183050f0a1fd40098db102ee36cc00580051b72001c01a8dbd0162008c9a68dbb2e5206fc8b44003801600146dc8007002636c405f80c9221e000c01d91171b6e0bc41004007802636c405f80c90162008c0348067013e00040048dbb1b66016c1a387850f6648940894005804609346db81bd017e0324058800b000e00143c2910704060bc43fa805f1b7a45a46dd8205002636c4125934d292605dc6d94005800e02fc064805b060a0004002424d80be36f4003800b002636c405f80b10046092c002817702fe05c46d98dcd1b6a0c0c1828785220e09346e296f51b9e3c441788383237e18ea126c0bf002636c40b88db5060605fc6e681771b66001c05980ad0156013c2ba824d06221fdc6e14311809a0e9401981bb20fa081428f8633240d093605f80131b6205c46da830302fe3734215842f049a370a182c0bf002636c40b88db5060605fc6e680c91d3601846e18425085e3714126ceab1b95001602f8dbd000e004c6d880bf019202cc4489129221e53243c2913f000a13cc0308205083a0ffc31984191b89092e0098db1017e03240348067013e36ec6d9879921f9017e003800b002636c405f80c901c636d40b890fd05e200d403480672df100d60098db1017e038c6da81711b9203240598891221e1e14001803d00c2485c88d8dc3084a372c27992a71b89001e00580131b6202fc06480b3043608646de8db71b7e) (q (ReplayFast.packedGroup 6 0xe451087af043617747f2410982e203a46d4803f02ae033408190f70f5e1eb43ca87d900f201ec7b481a70492202c2c4810920d9041e17783bb1e2e433c0a58e530072034c3b78fe50f5e041c74e47af82e603a408190f70f520e2c3d98fbf0c02437c7bb476faa8a433c1bf431baa8a394c05880af01c2037c7df8f1700720c6c0a590cf05d61c2438194571eee22dc3b7431b81be3c5c729803901c23efc064954510b63a749488edd01d605340b7810321ee1ebc1c5878b1fca44d418d8f7690b7037c78b8e53007203847df80c9015e02c40b88e5301d2551486782eb251e3b740a690f707161dbe1be8fe48d035ab405d8597204a584a220c3cd191d0eee1dd90cf020f3c0c08343bb9ca600e417790cf0296551474e80e90776040c76e87a90f5e1ecc3df878b08823ddc8b691351fca4dcc7df4441a1c2555c7f2924b1f3d0eee7298039029603a408187af0f161eb43ca87a905d61c0c38482ef219e55140af8e1100ca032c7a2807900f6092408484411f7e3fac9c590df07763e7c9e88f768bbb43847bb4107a19e55149e480511ca63b74075806700720bac16d82ef0396052c08187a9020e032406580d51c223efc024826f00264e2c0198f771f3e0e5c9e841079ca600e40a58edd01d6040c3d7878b219e4f2408582eb05de017400781071ff611047f584211fe214543b74441839601346d14107885a041c0268fea821303a4067803f02061ea43d687b30f2a01e41278f9f1d7e589c7bb86011fc9003e00b82eb05de07ac86795452792584c1cb82db083a079400784d503da394c01c81091fe210847f58f9d07d23fdc22d81bd25223b7402b8e5301d6053493281031ffa1ea441e84408213041c7fd8039002e584c1cb82db0a2a1ffc9aa83ad02523c947f58edd1fee064c78b83c101d63ff40a6844102061ebc42d4107884e10b47f887ff1fd5003e0078e5280af04840c28f16801f00e40078109020e052c07480eb1d3a4a4476e400f849200e43d687af0f2a1e2c02b8f17001e384406580790296054c9778edc801f0924134826f1f3e3efc00785dc80af1ebc3c587ad0f2a092401c80d31e9a016c708826904de3e7c7df800f802e015c10d8f7721c220a41088fe51ffe19547f88427084212647fd8feb1f3a3fdc340800f02f206040be8edd1ffa3a742889352801f0354141901713de1ebc0078106a34f01a41419128a347405455c519d80d201946fe519b9f5a46f490e41ff890207fc23f5193aae631043548d9ca32317dca1a518f8fee19920ecc2330c2a0762495c92b071d4626110833ea3030d8c92f95d2a2f7222c9eb95d2a2e71c3caaa481d86c620728b4cc670d56317a8aad60700661854a1f48978d56225a8a8c0192c79450e1b3913ca04f5354813513f86c60b2c39e915727aa234440f920b0679203610d880ca27b0e3c89dd15121a9449e117869ca2471c1c3829121823e040288fc04d0c5e47c2863c36d218d1ede3db836706ea2c7a887c4c32661441e32392749957065c65551038b16514287ec1010c1d43ee65f858b165d43e60d0944091170d8c19e44e1ac82222c38883c1095a150427085db02ae50aa879c1a118d543be86c8367166543a68299396a147132c85150e383424daa86cd4f70b1e161c5a050d795be1a9457150c38342567a69fcd3f0e7d428e851857aa16f16e46e450af82564512853c291051a3d8a6e1cdc315c5428e265932f252214a2848c36721a541fe38187092529419e07c974ea0bb5a2c2c0505986ea451a823c375217d40de2d090ae87130e2495a4e2582de38926bdc6ab1af5325e38e8c96801b036c006502f82e20462814c0db2d9d409e2c394bea04b1134b4649998d52266280ec7172db1405e03490f2a01b123c96f4e49805a39227f4c55721b53ee62c592b8998f05e46634fad89224e927bfc45d2e8d367e2cd8d9e9ebf122cb8c47c98d8a42ca18dc31b0f913d7613490c29eab1684ac545bb8b2616ea7a2c0cb2c2d3c8e01b96489e230a6c9664ee5829a4842757c769204d3a9e2ca92ce9d371accb274dd980ca376274ac2d51fd13a2e35295c698ff132c63f4e6985c2587a72fc6b32c31396e355942c9c9b1ca48c94e4b890e3d52724c01b2c51300e1aa8c02991f165c64749eb8d6627aa564cac91d4d350e2cb8d429c8f0b7ca814e43874a0ebc277477d8efa454a71dd07b090138de34c869f094a3aba719c0df254913f606f84fc9c4b0334b484e1982ee58e2709c49308ba17346ea959d11cd37a6127963a9ba7012c1d3847707d9373e0c693669b9b0a8c34a92c09b0f1c0472f42f585ea109c6c34dcb8b3615643b485e89b931daca534dc7854a084a6e2d14f0c45370e99f8aa69b8316241e385432625225e38688b5278e225c3789434911b151c42f888b111a2254469929f2869214e42990469b7f1afc9424dbd902e0bfa393c72707fe17dc0fe8640940b1c945024dbb886e36ba6dcc3c508c521e62d18e8a8a0b12ec38c85430b0e1ce44dd88d1119e236443a8879111e27cca4085050982175402281710206036c3d691e89b6f3a04a5e91669b6b009433c4db3841607626d8c6f905fd367e2ac84ea9af71634a5a4d738e1a428a6a3c70f0bee1aac83f94349a7f45446354cdd8ed616742f74cd9898a538c90a4cc58d4a1ab46054c978bfe5072636c1752c65) (ReplayFast.packedGroup 6 0x5c8164907897e241a48ac3c719d5244635b90b2921b1acc3744907802e3b24971823110190b1600b808d00aa0b0c16285a5268205a467884490379240eb988122920310847c344a98b4e12a20dcc1b905d923fe1768709294123ee176870909d5222e1b08ea090931d7c17f41f9859607e41b982fe8b6b16d4176477f8e2a1bd62c882708c7f108479545b58e1238e2202c5a3080916ce2c9869289bf1dac2c993248727165498643239076363a00bc91f0cee005c483891b127a0cc416a90d5119e236c829883b064643446c785a7121a1afc1c9892929a650f2191c017127a0c8c497890721aa233c82988d11156225419882d512360d841b38e77122a24cc9618e81121a08d449b86a526910e4e49e93ed25d618fa191c675123d0bde245840083731c2427740bd87723e9a05dc3551ae5015604686c504fd014e3558dc080a314e43bf858f1cf9008635585f713a5005e48f8021124e01547428017127a247c010892707720f741eb892f124a4ff4499891f002e24f4010892700aa02ec494855700a601444b58911292a573a05dc59b0aae48fc8878e572d4624941dc8a09126501560108927123e0154056c54d2635015605d80ad036e18fc0108927002e24f448d8929117a23440dc881f122201542d181652a8a04ac62d891480ab005c49e863f125222f446c888f0a7a1c6448d8903034201546b14021802e24f448f891b00a6014405e802106c20c8c1b68910804318fc05d805300a200841c989290a72533417b88d111b6207c43a883b09be240caa2835d0b1e24540a4838d13e605344458ec5118e39d226fc63f072624a429c94cd11b620ec467905305ee23ec02980510296137c86890570b6a16cc480920f052626aa26fc5a721a50e4e2a886f485ef14e4a6688db10760e3c1aa9545122902f605e81b980a2014c19183611326361c5ce93ed1251015602a81b91e2a014473d84ff1236015402980510372254c73d8f151df60d7447f9176817b02f44f485430b86246c05d80ad00aa014c02888fb036e244473d8f151df61c6c39e82f71376236c24b817f107653241c940bd93d2150c48d81a3033a244439e88d1119e21d48298813017a551448a8355227d02f64888587123e107448d80bd0176015426f86fb070a3c6c95785af06da426414988491fc127a62a185c309aa005c05e80bb00a213cc48885632a8a3a7c1be89e8935726ac7434f1782ea069a4b5c91b017a02ec178836d070a25aa750c2d72b1d3a66a0794a093d325ac02a80532b760bdc27c8f7892d701447508e9909f23f9a37ad54d0de9005e821891b017a02ec33b83851e2e19b41b6801700a627a499e896a9d43015402980511d413c5e33b94649d4356ec7504f1183420f2276ed66525853af63b586e89d6b166c2f44e9d8cc61c149724e7d8a72520273bc05300a20cc416a966a8b5313141eb85a8893304fc73b92ed09323fb273bc709101a08f41a84e71846a4bb41a7870705ba065488c902a9ca71c2c1a496369c23162c9e34da9809a4a2234fc6990d3e0a8cb1b42a1854241fa6d1c5a309e133ce1b193d2985f56046178539184909de22f88be822f045c13b4cf180de43d2508ca11096903ee2e680fa998f1c3c3888d80978b122422f84b11423456403e49f1a09e13ba4f7cfc709f23f0a45bc35504e1216e4f88cf2905b1c2c406c4d309a200ca405c70521f91ebe29c854317891dd61b6835d233118de24784b68c03164c3b48f608bbb17cc0c485e88933115ca8b43bb8b12539a0e0c1c10516089a18dc6b90c2a08cc34d42a7854e05dc0b8817d1d790a9e153816f02f239f2153ce771ce109c6386914a84cb1284508422580e23ad2106c067230903ee24480db01f647ba08acd331aaa0f146b241098b2216345a6410794ee2a0c29c8a788207123c8da405786fe545c15b4013ac0e33c2007ce53020e551400992911dba03ac03390cf05de0bac9e482db001e3efc895938b21be38447cf8f770382015c3f4812080af00fc16d8051049207acb0983970eea1e547a68056801f0bac16d8013219e003c7f281910241003e17582db05de433c72981072a8a004c9488edd001e0c6c7088153198e3e7caa79388801f0bac16d90cf020e551400992911dba394c0078121030a237478b4013820e55147298e9d01d20424009806d01be040c7df90cf05de0bac024831b28c6072c12482690d023e7c76e8069050605dc01c80d504ca089419b8f77041a0a9c7ff86370f0e1ed43cf805d022a126424a841d09e63fc483d8ff684cb03541418fe521c23ddc40691348207004c083912b05dd004e1778e531c2200fc0848e9d01d2041caa2801304920bac16d92ef1dba054c0818fbf019e4682081c109020e551400982eb05b64bbc76e90cf04923a741388265105a3e7c7bb8f11044a3f92009ce531c2200fc0848e9d01d2041caa283bb1f7e038c0098f771e223f9430087b521e2040c0a98edd030617721ddce531c2200fc74e95450776072475f9389214a3ddc0608fe505ee1ebc76e815301d2484c88447af820e177694782ea877738447298109020e55147cf83bb02a63b7497780fd05d50eee12780cf1ca600fc74e80e923410c6e08380490636023a084ce531d3a3c5c0839545219e0bbc17587090e060424708806d00920c6c89580911f7e1a0406c8edd029a))) (q (ReplayFast.packedGroup 6 0x2b7c2a18acc996f1aac69e4811846a522a1b7c36f1021203e4078cb706b20d7c5f44e898062007c0f94e858b22354a73ec58d1ae92ee62658bb89cd3477c34e4e398b0e16345db4e1f815e552a6cbc4c50e1535067df913e9a73459468d4d37977a14f45df437986f20dec0634d2f86b62fca677c04d260d33b635f827e997317040c7858080ff165ca0a857b00fe203265bc35d101d32d6a2e8458996728bc568968f157532c61ae90e2995f4b2ca4145058b5614125d8c6af176132b615a9164993714e45664c7785ba0d34a9f832c825b04f40964c75898a391ca5083df07ae0f3c019913f0c1a3922637c5a32af131762c485871aa5312e40687a4980739a46cb4bebad12163c5b34b95a55e536cab24b4f86ba59025a5c4cd1bc52ce61b088e88a5339f42948b4c965b3a140848d2c93e7021c1f6413b85ae12fc976813b1e991bbe09f82d71d42241c0ca82b68d0711440de45ed83d600ca2f3c151157116e61dc854b8a96443a294ce7d0b1634da19ec35f1c59054629491e90c8a0544539833d0b722a642f3891f2279179e5a7913d0b96526a2dcc6450e7e2e542f3433d94e619148f4833d1532166c3b58533227a065caa685ec867b191439f88cf067a2a1a0a8c52902a216e468b85330c8a47a44f98b2d16721a0c67586ef0b1e35cc35590b719d11a0e299913d032e2c843418d2d0d5604246b946838a6644f40cb8b210a72163c6b986ab0d0634ba59ccd390a723504341c683228a45044104b2d8a662d345a88b39227a065c5908b4b1d0a1dca590c76b0e7927ce3b586450e1a32d46578c9b165a163c4f981971ae61aac39e8cac93e7431c8cc85a70d56372465645b982a214a463885390b711dce3558d728bcf191464d8b2d25ee32ca0a8c52902a2179a39ec59d0be5054638d864523d21cfc869905711a2233c46d849b103e21d4409883b150e0b2c8a283b306020bfc03380f105162a64974916514562ab43f08151029a27ca2f3d1e918ee312c5908c5d18e21c54869858f1a7e169c2f3819703421aac63a8cdd18dd14a65398529150e1dcc39e8a98972b0cf4467473d8e7a14cc2d192f323451cf616585a30e7a34fc4688197103e387c601477394e62a1c8f48529172a2a640a587730a66468471c4b958ed646ea294ca730e3647a45ca8beb0a5232c481c8cef1fa61ce49f685a711a233b440f85991d124cba658c14b1a2e1dca294c355207233bc7e993ed0b4e14a46764beb972a29cc5598beb19611dce165873d1fa6573469f93d511a2236c24d881f10760ecc601916505061dca658c59f0ed64ca454c8aad19623a2cadf4cb19fa634fc2d38197135d1a0e095868297d7167c3b5932513d12e568f48a73196a2e5465c8cb321a64fb42d38cb10a531664207c4cb265e58242b48f030a5e14a42079326972b167c3b5871b265232dc9928beb2b062e520b3c08d0b4a059a19ec37520a644e485f85a7067a04ac6f3477381b21dca851d1a109d516e62998c7918e6164c34185b92516428c94883ad0a5d1b6e36c86db018d47a69dc8c5d27720dd464d51e58e1e4f7a8ecd28111d9474e0ef887aa387162c13851bf809a3efa8dec585265146ee4f48dbf0c8946e6449889f1fb546de2618de29d3f3efc275464f82024cec01941b989de06e426484c703d607940194645ad4e3a7c64d43258c9e19141924127830a049a8dac0b3018606ba6d1c5a311f6368c71c804d287546cea9f951093d327a464d835b17d546b67819510a353240c196518f8e0a1c248c751a18e1255aa8c2c1df1d020ad444e87f3209127c60ed9338802f005c4f84225802e0892678c01719e120b600b882c901b005c406480b802e202a42dc01710b5455600b91548027005c0094057802e015a71bc0171c6d318e00b8c629b9f005c6e7487d802e21f23c6c0170f1911ee00b847a8c1f005c3074de3802e378a6a5c0171a951e9600b87a48a03005c280400b802e002a8b6c01726b90bce00b82f2a2b3005c9ee410f802e043a8a5c0172d0d44fe00b95fea26b005cb4250fd802e4b4a87bc0172d5d35be00b8d6e98ff005c63f4c59802e31627cec0171f393a5600b8e94a1eb005ca9549c5802e27124b2c01712c9437e00b936ca167005cb094135802e04d2852c0172bf141de00b9606a0d7005ca8b504f802e547a821c017286540b600b91baa02f005c9c84f59802e3d627ffc017236d3ff600b92aa9fd7005c83b4fc3802e41aa063c017018d00ce00b80329f7f005c82748a1915622827cfc59f0e8e3da634995489ec30f1c5554f4d923640aa586cb0d16720d7c5fe4f15878e2d2a4f2c9e511a13a7e1aa835916713a162c7858d169539f62c78587169d39ee18594ae9cef47942bf4e758d7a42ca029c58d078e014c37886f32812078a72bcd7b25ad32e6a928cb89b8310f474d4d879d3619e26acc60d1ab12ebe362808d04f9282638d827093d30d5c1aa8bfc93a7181c33186e112210af61f182bc9357005ca65814725ca1144359834710fa1a7483b899380fe50524b5c23529f60b024a9c049260d24f6253918a8933005c12584c5027e1264a658bae9253166449449378b2e114410396350afd24ce0ed9306925f005c4069437006524a698382d7027e594c3e092ed2a510af600b83ed2996051c15e4927874e0fb2492c91b0e15247e0d08ab09237) (q (ReplayFast.packedGroup 6 0x38427f1c3b70e6e0094727c675076f1c6c39b833126621ce4468881f076e55149dc924a876f137c99883b715461c6c39b873911b620ec19893952a8a4b5cb25838e8edf4384aab92c2876f4cc49e883b70e361ce4468881f2a924ee21dbc74726621c6c39b873927a21dbc3ff88d1103e236c41d8e4f1fc607ac198859905d61c1c381870908a646b4905927d0ad210e421b83b70a6215dcaec538f84363eea7f1c7370662158c9054e4f8d7e4adc54847ff8e6e56aa3ddcf3b1f3a06f23b7c71b0e6e1ce446d883b119e204c468889506624fec177956b1d3207940f595450ede0b2416d83b90ffe3e74b25938f1fc20bfc9ea838d1fc60e3c7278039092205c403587baa7a755a416b957e9b530bbc6d48e98a7a34cc455153cf87720e4a9e4c1db05dd4cc639b83310e364cc417753c78b1653ba6bccd570b1235e29e1c35506b62fb29e0cbff06ae3272708ce1115414ee653394d715214ec63f68ffca74b076c1dc85f096d3163c5b453a186ba0d6c5884b1d86ba0d5458e530386ba0d6c583529f8d5259fa1d0d4270f1a0e8438382048283009c0a0413ba40a04ea0a8c73702a145ee1aa917a920f50044834499a7f61262029c54300a518de06e86368c03154c3004cf38e2e33ca6f4c0cb1bd1027e050809e86731c1419c41a981b606a209ac13509934fec2645067a7f64a7a21fd3fb087d40962cc930291f7168c47d4e498b2e4092663c02f1c910d0e3868cc685430d0c1504f55862e419a263c4c71ea94b762c392dca51b161c94647b98e1e22d2222c7250f710e462c58390819f033c22247bb81aa1eea32fc5870cbd466607896c29d2b129cb4b41038512040a631c7051d29153e2658c62813f027c2a7514b81b25c7a027c175009d0ce61da8338a26b547489a447d8d7211f26b7d19915dd06a60ba81a88f1b4f6c3c64bafaa3a452a4e2d51d1add17ee4e282ee8be32ebcadb85f0877b0ef42fd861aa73f370c3529395946a4e54551446588ca1bcca63539786b60d5452c5393953a151454c5391a72230041ab8c9ea7230d6c1aa8beea71f0d549c78fd515214e3e1aa8a94a6e74dcc1ae8355144d4dfe9b5937994520d7c52d4b1f963e0d7c5ed4c4998920d6458f537394520d64542536da9022fc209ad3fb02694dae1ad835d14454d9e600835f16794d769ae8b3b06be2ffa9aec35b06ba2c3a605d35d18160d7c5a3535d86b60d7458c534d951614e45465343a68632741ac8b3a99534d346548359168d463e380918ea69b0d741aa8b36a69714fc56d534386ba0d54597533f8d7e254299ecac50b2228e299bc3c507862aea999d64b0d5a5852083c7370a66572408385e906da55323bcc53f153d0c7618e8e9889af1c342fc938709ae1de2998c1db2af54a6e9fd88ff25360bb2996d3cf0996378a991cd790b162d82989c1db2af94bde3848f5525ed4c3661a8587184d4bde99d90b2a5df162c55f52df87be3efcb5052d7a5ae2cd41ae8ca4a5af0d541ac8b42a5a7565456f52cf95be162c51a52b9959a163c51a4e399c722efc2c48bb4899323fca5081f1099135de137934296d316345164b5f96be161c2c78b6896bf35dc2c58b5ea2834ae49999140a59b28d42c88ac0a59729f41b68aa2a593153497e5119831a446211dd2c32d6e0e1209bce51258604dc11d80c6a4bf50e46c9504f828a413c2bf87091e81413e0a28580828300bc00d8d6f209e08b40a080c6994f3d0415b4bf7994e0d6c1aa8bf6a42314ac2198530998333342c68cc0a21f48448874e859a36161c6844e7da4be3a1262ecc5d1cfa3572742ce8516b94ae69998b5ea49346849248b42a44b489457c835b15e54ac69588b1706b62d12958c35d06be3022955c1472a01328e1ab8ca2a53f3a64175929b87be0f3c859437786ee29c294ac58d19f9320e94a8c7d0b1a320a94ac5890b0e31ea949cbb909963ed4a83527f86ae296a93ed0b305d514be0ca81910a5d49e62828ca097b349e41ad835517b149e6624835717b52c9e593858b0b2231f2939d4590b1e163459d527194ee163c5125217a42e320c2c58b248b9f1d4c2e743bb87762edc2c58afaa4bf163c2c68b56967f141459f4377954e296c1bb8a84a4b70b5c84292c1069535fe66294ad1a492dc6a758b70964f2c8c2c48b269aeb55bc61386a91afd2faeb448beb1ae948a691496b3177d2eee0d0916696072c0c2c88bbaa4ab2dbc2c88d64a4a71644a78524f8d5e1a9c62151eda3da09e2264c1e91f7d10fe2d1843f11f613ac2648fc2a497301c6928377194949261af8c06a487336c2c48cc0a4771c543b15239856a5592914c58f0b0e2bfa912c35f06ba2dea90fcb870ec5485e2c79496a42720340a192a8a4230d541ad8bf4a4170dfcb258fe6a3df151456646298c5247ba904d1b50bd5481e0428480a40701240b54d29899e34a2900c3b92645438e406857a9a6f438c6af858d1aed1ebe3d78d369ab7150c29c8d5aa3ff5ac42ed8a4c821b043468885391a0d34a63998d28a3f30684afe51f1962e1abc5ac51ef89c61c2a8f6d46304f5477e2d58d62a377350c2e041b58166030c0da4c9b99362b5a8d0c35b06ba2c5203bca35158201dc5335199959e14e456c51418b1a2d62887cc0706ae3292871c5870b123552653cc0906ae329a854c6ab0d4a35aa7e9d0a92bd932be6578e6c9a7b) (ReplayFast.packedGroup 6 0x14ccae2934b156e0ddc51c835d21b60e8433a8ae887432b14355933d0f710dde08381f7088e57120fcc35d1d31041e0fb810703f20e8453e8a770a8a0dda1d0c10703ee07e453b8a71074228941ae8e8a8743041c0fb81f914ee29c438a85f90d4a4e1c39d8e8b20c20ee41e388d106b6076c53a88ab0be2295a0fcc10714e207dc29981f907420ff453a86a7088e28941ae877e874307e408381f714f214fc1bbc67514e507e608381f70a6629f438a90e0820f07dc29987370e1a1c6c08381f907ce0ddc9b5873b11a2233c82983a109b21aa413883dd0a72163c5b496e7216e28c21eec6a9196628bcb3f83dd1595136638d873b11b620ec467905326d63c4ca3543a18e361cec468936b0e1a0e8428186a904e24ae49c384d90ada32ca281ca2314ce2984352964087cf07e408381f706ee152c28181f7020e07e41bb854b07ce1c6c39d88d1103e22542dc866b06b61aa450484d91faa3c249dc466b94ce3a2caa493968b73041c0fc83770e361cec468881f14c2535caa48a8a8a971c6c39d88d1103e1cdcb69954929ae43b21f3c1f903ee041c1bb873728ce1c6c39d88d1103e535c9e9934c86ef07e40fb9393020e296c35490d511a2233c40f88ab20a60ddc16b9349154a290c335958d15450f7678d85a71b9107e6083871b03ee14cc38683dd07ce152c9b5873b11a207e41fe85b514121614b5193f91fc6173cb478abe8b6b1aa43538a5e83f31c6c39d88d126d614cc38681f90ede5a3c4ba83e12c8507e629981f88a970f9c1ee81070e3607dc52d8a2926f21aa4299854b07fa1bd454d454b8a661de40fc8a9887cf0f740fb8533087d0f76083871b03ee14cc1ee873b11a222541f384c30a9616d491f881b07723f549b0856d15bd16d69b5871b183e16e4504454b8a6642f21f3c71b03ee0f9c0fb81070a964dfc38d920b0a6616d43548a090ada16e687092cc8b6b1c6c39d88d10e1a288cb4790db14bd152e0fb84478a661cdc1db43dd820e296c551958d148507e61ee8fa6820f1cdcb0281f9088e1c6c0fb85330742152c39d88cf11b6414c41d81070b6a0d742dc86a3172916e61ae871b0e7623443868b4f216e32ca2dac71b0e76234444a8a35145e17e427485b91459041e0fb8c9b0d4a16d41ae82710b0a041a2daca2f0a7228c22a5c1f7088e07e41d0871b153a2a8c9c383c70ada2a6a1d0c7372dce34f4352829706ba28242c5858f15950a5e54e8543154107e60fb8533074216d41d0859b088e1c6c0fb8533052e1cec46888cf11b62254829883b03f2152c1dc8fd5146a3c6ca20876b195507e638d81f703f20f9e1f393a715ad0f9e29990e083f31c6c14b873b11a20e8438683e706ba5a3c0fc8ac10b731dac82d43e78742111c38d87371f2e28d214bc3a10e362a8c14b81f70ef22a640fcc5f90d4a0e8438d873703f10e8639b85b903da4f6c1d083d507ce42ccad145b9888e1c6c0fb85332146482c26185b91fc60d7491c8a090d4a4d8486b52398b0a53e49674fe39466151c51545b98e361cec468870d247e16e47f1835d04e25a3c9774fe38e363f8c51a520b8a664b4c870c0bd270d428e2998aa1154614f454f871b1fc74e1c1dc92fc8b6b07b42da4f978d4a17e40fcc1f920c20b24ad44e9986da59b2748c1ed07ba0e824bacabd0a7e2aaa3b7ca310a7e28aa2dcc6a50d4e2b02223c747088d041e3b58106888f16e438d873b11a222ac39b81f70a660edcb028d3d0d4a17e49c390610772076c2f88447078e2b2c2c48a0906aa55a454545b983ee1cdc29983b727262a7438d90d511a222ac2dc8675154516e635285f9270e41841e383b903b617c454d43b78b46428a14bc5b9270d07e639d88d10e1a17e49c388c5077225d20fbc3b715020edc39b83310e361ce446d883b154e294c0fb8a6b056a363c1b08363152a42143b7925b2586394414b8f031d2107de1db8aa714a61cdc19881f70ffe2a54af784df1b8507de124871b0e72233c40988d1103e052caa28a9506aa0b2c1b18c5b231a256c0fc83011f2e07dc92c8226972b1dac5ca46efa40a1bba1e9c6c107a6323a6d4c5fb1b51384611083b2863b0c7417743b78e1a0edc5388a3f0e7e234446d880310763a6452b835b0d520ad48b393f129de29f47088a2524e25a3c0ad8a7504c6076c71f4e99876e29c439b8e11144a0d7474c960514f93a6651286bf0d4a53bc9e3927112a229ea708c3b70e6e0cc47088b6314f9384635285f9279250c264bd2d1004917ee74c93fb07aa17ea4bac4b91e7d0ede38d873911b620ec4679053076e3f8c4ba8c971c220d74789c76b0d762e52727c56d148d38463b587372c0a1c6c39c88db10763844579835b0d5228242c2930e992f25d4727873706620edc7f196050e361ce446881b3192e3c4c2b490e11e313c4e38d873911a21c341ae968f0366236c41d88d9111e1cdc198920b2472299452f8a5d0342162c1f085db08563c4a905c71b0e72236c41d96b12881325e7f189750e6e0edcb02871b0e72236c41d8c971c230cd45114c978e361ce446d883b2d62508457949758e6e0cc41db8fe32c0a1c6c39c88d7114a325c708920b14b62a7435489749c231cdc1db8fe32c0a384435d8950992f2be464b86671689325e0fe8c96a41755144074e118e36384451450e18342299456586a9169d38469bc8a5b0d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fe2c9967aa1c7151496d50dda7ce131489f4f9d9f3a438a4ecc11f13b12f160688bc49b67031486e42df85be36ca7e0c70d0e2a23ba7a7cf4f043a3f02508c0d114214c7e7f084251fc911f623e804b0b594c0e2c88472a5df10e42af4d678b22359a96ad3c526554b4639b9406a59b1aac3568b7e9ab31acc6ac4c2198423d223bec17f0ef943eeb4190fa826b0bb409a8cd897032e0c2c38b80974f2dec3548ba69a330ea430b473da0ea3ff439e46598cb2346295cd32728c21a727cccf9914a94a761ae9102a3730d6c12e95751b1d35de8dc94b68c2f41f430b43df8f8254a217cc599027a0be21e7d3fb03720f7c1e78d6d876e00ca314c5890b0e30522fdc0491aed136635f84d8899335b45d24135826a17ec21f84c905ce18a26b6cb9f1746014c5d04d699ad235b24abc72503fa255c74052938e360b2c9ec528d86aa0d7457b52878d7e0b0c3744217842e0bfa7eecfdd151d202e383880a8423084473196549aa352a46a88892a4fb08844ad4021878e00828e7c20524f920760d0881c9fbb14f45464f99949a14f452547af8f5e2f445e48535178535464098a04881f182c6a8440b8e5e1664949840b081d2dd65ba858b1b313cf679e962c96372c6c2c58c3a8d3f0bb435b87090e061c1c228869e8afb0aa42be4f378e1e473a75cc7050c260fb42774e3186b23fd2623cc4722e631022f2c393263610e42b3403b80761792643cf371f323ae47ee8e312031198648d8661006515f69738c870af949c6019845710f9496e9f390a2a4b31bc47e5524b88724282920c2cb06c64f523e2c16f01e204bc3e281c099b7161c66d4ccb8b1a332a91cca650b16288a907c6ab0ea945a68b483b3194a1aac64e4c65ad6a3192905c6ab0d5a306266bc5a508a2335c2a751bf8d561ab452f4e65a8b63af2606c6ab0d5a2ffa5a4cb491cca30328d1c70f2ce544de9938ea71a9a4e0c9a750a39236365a732cb49214518fe732842b0c7d43b651d858b15c940161dc90a09fdf169c3638e9c994f04fc653892883233c0c15b819106993f8e2c6931e8f6f4b0411d467f8f6e420c33f805122c53d86943929c9e534c9c8fd86989e2b3f8c51d4e699e5210ac7984dbd9fde53a25a8d3271cd200c46de4143828604025a6cb4d1e2a2d422f9caad1ec22aca2eec5dd035e17ca350d005085a1a82802d005084e4022870d0e106ea0db464e50e1989a0d9c62f50d795ce1b2457450b795520d5454b4581827e166426884570b0142b6062935e9f9334dc364876e9cbf184c330c6611f9136f63098e5e99434f0c9e04c518e421d8c6de88f48cff19fc1ba8c51194142962fb861ea1470d7458d509b86da40e26a9cd530d561ab460a4d53984e1abc6a95083abca0d9c1b68c4e99671adc9308cb30d3141462c9942ea06f4e849b350158d5a5b8a5a4c35f06b62d227f7c36d164d3f8e57281a115513f3680984252021247e48f8a989f971c3c9d44e69882a518499380c51cd1397e3598e5f0d311a862109010894b129424e86a09f93113c930425184a215f222ac4550b793e9629584370a613e5e940852c9f1f0bbc0f5927c9f131b94a3d4a79aa8a29e27c3c6af29dd35e63178678852335e41484293852610b42178fca9f0b404c21590089ed7191cb6e4f479e8e1084215900e9e8f401c212900496971834129c253169600ca77bd32728c23bda72ed4991cba10847304f3d885610947e44f138c1a42b2784c02f07dd3aa61c985689d4b29542a38a4c8c631aec3184e999d523aca47dce9907d2454490c88fb237e13aa74cc5a30b4a0fa2745d03707d935663698d589caf0d7c6b9433d8b220cf258fcb1f00e60e9c93e4e29a0f64e3477b4829aaae20a48d54b6996d23a926e4c04d07d934ce31c8d32963b468c80a8b1c9af310bc2168f869aa337bc6554d2f9ee610947bb4cb3854608fa655c69b0d3a01cc48d4ca39946086410d8f4699473dac10e8f3c85273f347ec42919f1210ac7c9428b85160a4c1488fa48fef19443fb4c539c52086c7c484211f1d312694090830fed2406480842b084a3e12480c9011f192e5601c803700052dae06981aa96d310ac2108eac963f013417742bb857651d496a4b1d95ca14ec56e4a79818a44da53acb110b223052530c89511563f54a9e8fee946313141bb83a70b01289616e8e4920ed28269ad860f227d25d63a794730ec210f4afd4305a6360c141c9496199f60f1c68349398a8e57f484d9050922b2c74624481ba6062c7a3dccc4f18a631540298c4c8eff4c8c2c3858f16d51de62b68c1e8edf35e42c685871ac11bd639d88d30f7114e629c8e568cd712ec94645b980e201b413e454b8bf24e1c9d294b68a7f04ac15b4503878624521d0c3a106aa34ba26cd2411ffe598c06344479aa214f46a743fd8b1a30621f3c58919750f766368960876f079485243a1994630121bbc4c52c56379a0fbc3b911fd041e0838a81020e07dc299871b154e1cec46788db20a620ec1bb8ad10a862b8c1d08a3928823c6c0cb85a70bd50e8608381f706ee2b442a1871b154e1cec46d883b119e414c49c814b06da4abc78d849b07425594b3680d9051205d490743a1820e07dc1bb8ad10a862b8c553835b0e8e29aa1bbc377020e07dc2998737076e4fe45538a390e361cec46d883b1b8651021bbc71b020e2a9c39d88d303ee) (ReplayFast.packedGroup 6 0x3c2214dc34b053608ea911ca210b1e292290bca4514ba29cca988a98a42702bc94746a186fe1a82903c2f50e861b0a350c0a70d4146fe3398330903b29cc5588a99150e207451551bb80360b8491b4c038e02300a8c3cf73092e3dea8b5d2d922d609ea231c58f08c545a615a8bb0a0470684b0042df84620b7a80fd01f2045457683b885a93b31ccc83b89d90065407e212842b203d45260c191489a0f0b846835127a69e54dc20b83af0af52286450868489c31abc27051218e3a4cd288ac6070cc536666cc911527562f5a88acba906ba2c1265bc70f196d36665e8858b160936166c285871b3143ee5e885871785437e04280e497472e842c38ba28d6b1ad4612858f1625335e35b8cd68bab176ca8d85d4a167291c1e38a488e6b1cd43b250a58b4654cca504fed87b602247b24c038e0a1c246014fe38e1e16340104c59a67631626adc11f22a9214e1e188532321348686f83e309e113b691183ed09d9340e68785871a4112ee25d8fe28a6f12ec29b94c68c5312b468143fd8c520ff461241158c3204541e39212844b4b9433182072996387c0c78224888f356c22346b58b0e1ad27dac5f5173939de16e8a089ab33a6c83d8d589b0f08cc4974d07899e4482634c4cd00652e3e1e283c319ed249e35f8eb926521b8418d8699124e005a5c4c0c101861b725bfc58d1a0d113e384885a881f067c20781070e6e06f422780731711103e39b819f020e1adc30c833120d20bbc5bf86e1081d2e261988f8e96ff1694044918696ab1adc83a869924c2020c1124b2f8e0a246c09e94ca8cff24f4382867e96531314989492f8b323ed449741098996042257acfbf124924f62288fec8cff169422886632ca604fc827893c8a7f415c7f790d2833f1cdc08380f30b2e1144a058e9b165231c419d90a107720f6c0cf85cf203a19fc5aa419f81e6041c35b844121420f6c859859708a2120403a83b906761c5439d88cf20a607fc057853f1cee03cc083833b0e2a1cec468887521b2067c0e292b10de9067e07981070e6e0cec86c84510b2e18643568c012daa137459784b9033e042229fc7150e7623443e68895020e03cc22885970c32206c5c4921715ea1bd45838be3165e14fc7dc4b29820e03cc22886190e6e361a57ac7150e76236c41d88d1112a1ab457a8e8122ce2ca40d08c8c95eb2e3c5bf8af4971331a45ed8e8117110cee86d855706752d565aa949b0e0a59e280ec4510b2e4fd435b84cb289a4574972818f0902021487b8501224d39de9578fef1e35368e11a823a857b0af48504b2fa666553473b46db8c1a1adc2cb8dbd165e11447248005040e08cc0198da3240e1b6a76ec12b2995395e045827e94c31b1c5304dbd8b2e4fd42e74c718b3a1a4a5bfc58b1ae52d56103810904662032597c08b07b63d922e7c451058225ac38289aa8677114435b84c5247e0f5c75394cb031e46ea0cfc7050c26185485089ab07b644d2084c66325ca1b1caf540f38b9e041c35c8619033e4b440ed81090e2a31c486a88d1119e207c82980f320c21be44748b3904424d0c19d90fb24b103ce86a88db1076234440f92d10c32042408385cf18e24704363949b093619ec0cf875101e618cc83c9669044245a489e838d02ea036414486d111762d5459d85cb1646256c5974b5593ee1e9a079c75121aa235c3f892d10c32042408385cf18e24704a4d849b0492076c5aa85b101e62cec5cf89c918be33fc0fe86cf222a087a59dc1a1227903cea4d85b127da4354467881311ae1fc48e0849b25a2076c591894b15f62d6459d904903fa1b3cae882b905fa03cc88d4b55a1aa233c40988d7114a1fc496886190212041c2e78c712382526c24d81db033e27dc5db8b5518fa357c67d904903fa1b3cb3695d10572407417e819901e6530a593c3b92149173e30c92d103b604240cf8b7f26ba46fc92c8b271b7a53a486a85cf11b60c8c60c4b7f95f60eec5bf92cd1cad042608492d103b61aac86a88d1112a4f3c3114109833e041c35592d103b62d6c92c81090e2a1aac0e1873b11a2233c44a90530c460f1c71e8b398d720b5c96382351671067e26f819e98e307ac1b08edd21c1067e0cf8107202a4d746b985850d252d362ab931a833f137c08386b312a2042635592d103b621ec084866f22824ac43b941098d564b440ed887b020e19ec86a88d1112a188c1e383c30a062d349d089e10212067c6385361a67243a6874889290e721cc180535fa49235ca29cc7190a714d360ef8260a697166c349512f8b2249627e0c2212095067e386877506da41b40cc819f1f8244bc144849b27ed1bd638686f50de24f7a99bc2dd1b2d225e2a388969abb35743578c34a4270f0c69d50e3878a438a2f9d3370be529d653a858d0b1e2c3a76ec1ed1db9255e2fb89569463165451843778b2a0dda1dbc01d076d368e00d8da29a5300bc694468185ae1a0289fc76b227d0b7e30882de8673128419c49b780de01c41a889b68c9f131c32743258e620c92270c58d09c101fe055807e91bf0d5446f506f81b641ba6d1c0b5242531d69f38c74887f10fc6d1533d85365c2a497d3ff125d1a060378680a04f150c81344a985ae241c254958ea4b3496413853318d5646442c4854710be12b41e195b90b5611bc9d68430a6570f1c31153238a8e217a96dc1df0fbd4056b7290152dc1)) (q (ReplayFast.packedGroup 6 0x2d7c2d391c10d8e126c86a913d1d3a234446788db0b8e05d435a889510762e044ca8c250d961b241c6877f05720c5498684d7270e52dc16982d1008e0efa5afc82d16b608041fe867f07ca39bcb064b5b985a161c61d4b33827a134ca65467f8cfe55224bfc20106c20d8c75083e6929b578c5bf8cfa87cf0f9c6658cbe87cf161c1f349378d7209fc8fb80871b0d20b62c287671f6e080485883fc8eff30dc2c38c288d6b30e42c38c2a87cb2fbc2c38bf284030f943bf8beb033e1ad4100477f87ca2d6c35a820113a6041a35ac97f16b50f965ad85852ab6080486a8715119e414c41685a70eca43bc5ad85852ab6080438a90d5119e414c41685a70eca0d84468880307ca1ad43a7875305ba0d2c110877f17d648a4ab090d88eff20b416e8b5b0b0a556c100871521aa233c82985a70eca0d841a6857513a64d643bf876116bd20b65ad85852ab6080438a882d0efe25343648b5f07ca1ad45ad85852ab608049149583126d25364168b5b0b0a556c10091c121de2d6c2c2955b040247041b0877f21aa233c82988d111561d3c16e834b269208845af8fdb126f199c5f5482d96b61614aad82010d7a11449728e9d0e0a1344363922f126e4704877848108fe08f4025913487cb2d6c2c2955b0402253486a83e5119e173c8298b3321de4364a528fef23810f961f28beb0efe17e45ad85852ab608043a7871520c64e1c0ed83b9105a022cabb482d96b6253451282ec8d0b1cc441643e596b61614aad8201129a4354467905307ca1dfc342866716bd0f961018607040e08cc7e783e510191a165ad85852ab6080486a88d111561d3c2ff86c923821a141b0934521dd3e2689d8cac9f0b41ac83f4c978ce6325a764ce711d9102063ac8757010259c48104f8386a23c860a392709e231ae4ad04f018b3e4ca2760c36705cd3a8e6d192c7055204ea749c02106d5356e2618d5b2c493a3654b959f155139de16b823a85370b5c14d4e679f26086c7ec41d1854a0c248a681d104760dfa080c7050e0e040272cc4e307dd385e03492509c0310bc213900e8b07156421f447d8c0e3b0411a8583040e11f217fc72105fe577c85f4dfd9d1a22e26dfc1ed25a136d619782da9abb0dd45024d33a2765592639c59f0d252eb62128b2c972b37f42128e0096ab19d458e4b2d972a0172595c12321ea04820a1c6bb25d5047608e8142961b1c2c83e80fd22b1249e7e3821b1f05243661a81a1180d21861ad94de80bf017c08387c18e6204e630c8737280e336439b805f020e501c0ed82d527f607940dc82051f7e0ee485d85330e1617d409c46d3a48a39da121d549048504e682f873e80bf017c262860d0e62218209bc60d0da6198a02fc6190e6e103c306866f2d260cc42d18da905de07ac4934021839200846f7804900be166481287c1240608fc09c937680bf2434010c675026e008402f86d31b69017e0108025161a04dc35981c91bde0124812823f271602c406086e9036e017a586c021004a24363b5859f265237bc02490252ab11b569058d5c8a5f1f046f74137aa925562010c6731bde0124586801f0ece072403884e7004208fcaac86d712190086a9d87672a925514359866d00421ba43a586d528c214042978136961b02c481293889003088c4cc88011fb524f649e867e955b4bb438382c094c31be47e088e8927b1664228893d2ca6413c3828b54942b1c44a4e446d8e1e1abc44a8803115e504c236826293df0d5446149e98ed6167435e8a610dd1239e5368223152d210e5248543149920768a895db24320bca13ac04904ea07ca3ccc48908ba239a361c41f10851a8641e8dd48c8b1ecc42284ff092e5ae417d45fb807a0174b3780d31e010f7e33b82da84fb08bc13e42e7856a46e216dc3310cda008619891bf0ece008416d955d05ce36fcac3839285cf17ec010833105b60b9c50a955d0b3e1d1c09f83de8bf70cc43a5802106620b6caae91bf07d20b9c90391bf06fe47a4010833105b655741f482e71cc61d0c3618645165629148048f832022086c7e385fb0dc6385c809901908ce34ca322c74713d21e6216dc3310e964c6c01082e7237e0cc416d804d0e8648da16dc02105ce0cc416d9207156228ac5568a7315322abc1b68f1085b700841738331240e46fc2b68a2b15320d743cc402186621d2c98d8021066246fc16d955d07d219142b0833105ea481ca9b934f0e12575a322d1bf05b60cc4aae83e900421d2c2cf912705e90b6e0108331237e0b6c98385290c890b6e198874b004246fc983856d07d20b6a322c56116560fa41bf80a71f090b6e350934f24121062010c3310ece008499282db260e16641bf91e90c8a27bc0d98b2b0ac2396479088dd103927be32291bf066249843cccab3155a2ad47f18aaa85b7008419887670f3100869838021237e0cc416d83e91e1204943a5837f23d256bc2b68b2b20223a8c55784ff242d0b6e198874b26350086198874b06621d9c01088ff05da399c52282db16562c3216dc2ed05b604943b3930706fe27a48f495dd0b3e1b9489395b50bd2328c0cb85a72b9627bc8638bdc961b3e2465149efab960ad4a988e9313de31ca010c331237e3e9c58680210a53165caad40218a520082586c56d165a00865868bad15662ab455a8021155545260b5914902d106e62d181b8a4c31da482d4f098036) (q (ReplayFast.packedGroup 6 0x3d9c03e8f77091a033c064826509623fcc4358f430f2622fc124824f06c509960718f6700ca3ddc24680c9016602bc055845b08ce0954a238f711ec60e9c14184590cf609943fc91130ffa1e243cf9455007605ec743804d1d8a03dc5954265849e0a0c1d3822726ae06ec79c915909a60fc20acc0651eee033c0ac906e84ab116c2338265074e3dc20acc17500fa1b1c7bb848d019e03246d2803706a61e5443688810962116c22f846908d6119c7ba8f71074e09947b190a70b6e1c7c477825502b201e203ecf7d00fa3d9c0718efb019e3ddc472886d06a7033c07dc7891e8901f60328f77091a033c06480af055a0a2431b886d10d621a43c487931122046c106803b02fe3dbc76283e51d0e00dc7ba80f700fa119c090953f1ee20c7c265907d22b1025e3658f731ef6033c7bb80e101be3d9c77d83531eea01ac04b8f7d051241ba04bcf75073a037c77d80e11ece3ddc7bd848d019e032436380fb1ee2025c22d84b110d6215c67a40fb891a00f43cc845d1fe621b443580fb043a210442b8283079635dc7bf40979eea01ac06f8efb01c23d9c7bb80cf012e3d8c141906e812f03847bb8461007609a4010809680773d0c01d8f3886a70d4c230c78f10e211821a9cf77091a033c0648353096d11860678f77091a20b21a9c0df1df63ddc06780c910da44941a9804e872f13cca9f435381c23d9c7bb80b305120a0c7be8f630d2a0d4c22c8031072e118446086330f610d4e0708f6705063d8c1448f7d06a63dda365cf771ef6123444386cb1eea0eb44838ded01c23d9c144828310fa3df47b1886d04ca1e241a9c08508ee37347b88f4306a5241e7bd8f77091a033c0649269019e3d12365cf77091a033c483886d10d61e2442b86cb1ece03847a28dec8d973ddc1448f7d1baa1b2a483c0cf1eee0324258845f1bda0384b828f66910f3ddc7bd848d070e37b406f887d1df63ddc06780c9009f21b44348789009e000402e487d819e3ddc416c0c9096d0e1e7bb8f7b091a033c06480b300ca0e1c743817f11221e9c43488870962119c7b885b709e613dc3bfd2a71ef10e1e0328f771ef6123406480b3016202ac1c38efb23923d9c416820d02363b147b780f7006e3d9c0678f7701923d143c3878f0f2621c43bf807c905b033c7bb80c910d212c43bfc63708ce3df4365c2151ee10f9601b8f6700ca3ddc24680cf019202c422f8bc509623fcc124824f10d23d0c7b1820d02364e2476283471edd0e1e0328f771ef6013c06780c90f0a585a067cf77019e10bc7bc420187ca3dd2067cd2f0166033c3268200819f34bc7bb80c901661b2c7bd877f1ee249d41d292a7220e18cc7b5865109e614542848e8702fe033c7b380e101c637b477d85cd1c82055c87f8f1e819f3dec7be80af016202ac0678ded009641ac83b83870f771d7c7b740cf9eee3df414482ad1ef605fc24780c901660194a2a875f110a3dbc368867b05423d8ca0d80cf27462c347a1477f88563dda365cf771a5e3aac2158f708cc71a5415085730c96516a26bc3a704ca11641f68f630cf618bc9ab8f3887cf08547b943e5829e0efe2bb8ec486c737347b1407d80fa01ec127814b27323d8a18ac5771ee90ac62888e8684033ddc697842b24ea3dc207acacb034228ba041c8691c39011e100877f16c60f9c02382490cfe03d404182b1008e135c6c2831521aa161c46d83bf1a19020e3bf80f504022d8c2c293f507ce011c124867f0d7a397c2288b331d3619e49258fed282a21f448d82d106c6020c75f866304721b8c63f844b19450c5602384d71b0a3e2468f42b1808e0ac418a871521aa560c46d8e8507ca0efe41d8cac862b0c541b38d028563011c1df831504460ac21dfc0470e2a4354ac188db06463a12158c0470e9e340c1df81df05cd03d610083e7008e092433f814b0ea643ec3658ba306ce43548a1949b2382234446d85a70b8e126c0ba86c7103e20ec4bb8e9d22ca2f3c158822317ce442c82580f5025d1dfe3bf83e68edf52f474043e7929a38e41f3898b008e0ad4100876f1906435446d883b2cae45941b087ba8edf0f9c4c5894d1c72011c15a87531a650f9e0238e390b0a0f9c0ef950f18b90f9e023894d1c720ad41248201105a55243b783e71332201c41b9164905b011c4a68e39056a08043a787532a76320c4bf82e704424c541f3918106d634da3e2c2dd027e39b41a8836104420b9a3ddce6d07cd1dfeaae82008d972e6c2c38b9889af080402382492a9233442c38cde87cb336c66643638cc2072431d4047840220b402383e513160d8c26b86b59cda0d84a4d85a7120d135e416804707ca0d8c35a88db107625344c582010b0a0f9c26b8cc727ea0d9c8e091651f920ab416a82051c72312c99681e50416112c2b18ca28d6b43544c544d7929a0d9c35c898b04021d4c86a949b2382236c2d386c710760c6c1c6892f055a021c0f5827e86c70f944a6882d1316011c100814b0ea6041c641867b0e361cec46888cf103e204c1fe83e706c64a4c8268c5b231a1f14b3643fd827e08d476443e58402011c1fe808d20060f940f282c487fb07ac16243e584021eec0234167a1aa450c1b388d111b6065c40f883b02ce0e34156812b231250921dfcd810b0e365218accd30b0e3382168c80d1bba00ca023c82d16b608041fe867f07ca58343a983670e2a) (ReplayFast.packedGroup 6 0x3d9c08c8e8702e23ddc24580c9033a1e248d38f6303aa020c38481291ede02fc7be82a11d2a03f401a419d819e032426b412981563bec7558f7301ca03847b38f7709160464743817101060e2c8a587d5053e2daa08cc03b010602bc07c82d5025102ae08c8f71015602cc05890171ece02bc7fe8ded019e3ddc0ce845f1eea0e9c2bb8ec5034a04c446a41a5807602c4055824904ae093c79c8f6303960134835823e833b033c7a287870f2600ec05893cd143a09241278f391ec6072c16b823e823302cc05880af1ffa37b47bb81191d8a3d2c098c1531c81046605780b101663ff46f68f7708ce02ac80b8f67012e22fc3c8883d01f5025e01d87070e061c240588249049e025a041cf7709e6020c7b8966f0f0a21143d9883d1ebe3dcc2908e871c323b1407dc5771baa3dd2041cf770106123c24583e71ef9025e7298f62810713cc01d8f770106025c7bc850d0a223dcc74380fb1f7a3bec84585e11c323b141a289a2812f020c01d80971d0e0c5cad840979eee025c77d8119034a1ef208cc0971df613cc01d902f1c320bc49b28ec4812f13cc01d80cf016602bc0588ffd1bda3d143c287b3012e3a1c70c8ec5068a4b9a04bc03b062e03e4932408389e6033c05980b101563dbc0418ded012e3bec80b8f67050e04640bc817d1d8a3a1c2908f731e8a1e14422921d0629046603280cf019222443c28f44812f3dbc0b980831bda0194279803b019e3ddc064803701f63de42e980970eee1e143c587b311221f6c85383691c4a3e2c08c8ec502963a1c1a492908107033c7bb80c901c2037c7b38efb071605cc07d8f79012e000404140fb8a1a0fc47b940978ba646bc3bb403b9eee025c07d8ded02623dc40ce803b091e122c2448f7d1ee63dd428c851f08ee512201dc0fb1bda00ec7bc80df1df607867bb85d308c249aa0cecf77033a3dcc24580fb1bda00ec7bc80df1df603847b38097019e02cc0f087770002020c7b7903f0b264be2041d14b010507867bb819d1ee6122c07d8ded00763de406f8efb0f1e06964388e1c833b04c47b880b3022104c601d8f7901f637b406f8efb1eee174c0708f67012e033c1b185fb0f161e3c3ed88710c6e1e647be8f75075a21f40528b6b07163dbcad88e230c9a3fe207dc19d1ee203ec05580b3012e02c40988efb202e3d9c01d8f79019e3ddc7a293cd0f0a1e3c1248257049e20f44388f391ec645c49608f7d0cf61a547bf8f74833b03ec05580b3012e02c40988efb202e3d9c06781e1279905562448f7481f702ac0598097016204c477d90171ece01942d380cf1eee03246d2845b08be11a423584671eea3dc4a8c85770cf63b1407d8f7d091e0a247a2878510aa224436881790e3a44c412c815511a903ee22d80971eee117c7ba84671ee215dc76295190cf615cc2b580ab016602c40988efb202e3d9c06782551ec60a0c127819d045203ec3fc419d86660cdc2be8f6e826300dc01d8f79012e033c7bb85d30eee1e1c3c5878f0f261f6c4388e251d8a04c422f83148263033c7bb80c900f612c42448200807706746f68f7704ca3dcc04b80cf016602c405580e51df6405c098803b06a63dc40d28f751ea213cc8cd43539df602cc7bb80c90d8621b48928f5109e63d7a01dcf671e7200ec8b78a1c834b0e9c21c804d0c5e52ec72c83ed1ea215dc28885070c9d04c605580b3012e02c41328f73033a039477d90171bda3ddc22d845f08ce3dd47b883a702621e241e5803a8263116c04b819d1bda3ddc22f8f7508ce3dc42bb8ec52a3215cc05580b3016209947b980e51df6405c7b3848b1ea2143c288870b1d0e1a440bb8f951ef903966f680371eee122c06780c9032e0d4c07287950f861f6442c886d055a3d143c281310962389422f814f862a3b12098c0651eee122c0648da50ba2144c22f846b1eea15dc762814f02de0694098889106ca5982289c0c900f63eb4100419d819e03240ce84d780ba118601c8e40833b3ddc04b82651ee60d8c7b8848b019e03243c2878f10e212cc25b845b03390fc627985112e1a3a1a0cec5c3108a1fd402580df1df603847b380cf019210e41f88f7d033a3dd46e9862f25a219cc672419d8512211421e961b255a110c319819d19850fc606780b309ae3dd470f84f324390d8e7b980cf019200f402e87850f1e1e244388f7701be3bec0708f670916033c064949f1eea15dc762806702de452c05f91a71ede3df43318f6284cb025c0598264853f170c70f42658a1a10dc3fb934e812f3ddc0598f7b012e17247bc81031ee610dc0ac829f0832463c8434159886e144c28491d8820702bc05880b31eee3dec2e68efb1ffa37b401b80e31ece17247bc80cf02b23dd4081845b08ce09947b88f7d074e0a241b194ab1e860f2e31784391b910d8e7bb84671ee23d9c0f0c24904ae093c79c8f63009a37ca081c1591eea02bc05880b31eee173477d8ffd1bda01940718f67019e07841248257049e3ce47b18dcd1efa16c408141e1815e02c40598f770b9a3bec7fe8ded091a033c06496c1117d05667bb85cd1df6038c7b380af016202cc7fe8ded091a0e7422f815904ee07843c841599eee117c06780c90162092412b824f1e723d8c960867b2d95025e7bb8f7b091a033c3658f73012e37b40ac8efb01c63d9c01b807d1eea117c1f28bc5055e3fca03ec03701c6)))) (q (q (ReplayFast.packedGroup 6 0xfe01b8f7b077e00fc77d8e4102ae03ac0b78111034900fe7bc8073007e3dcc2138f4501fa010e01b80e4807f00dc7bd8f79077e032c72081530f8e07540678f70806f3de472080392e7e3dda008cf7701a2390401f81a91ef2010c7b8842909b63d6c01b879500220412021c1a91ef23ddc720803f00c23dd422f8489085e010a030c1a91ef23ddc720803f00c25cfc7bd406181f6033c0d48f791eee08a477d85d300c108a607d80cf03ab01cc7a2857701fb03f476240fb83523de47bb80d11c8200fc03a8f730846122c021845f1eea01cc07d8efb03aa15dc76280fd175907567bb8f7309163de47bd85c924d503ee2458e41007e108c021845f1eea03442e9902910de1f6c0d38e2502ea03ea0d4cf771c8200fc7a58f7103aa3d1407187850f1e117c3df88711eea01cc087820d1ee606a47bd85771d8a3b9407e8efa8353034424584b711ca191477d8e871e4a03dc0d4420d886641ea0eacf771e963dc4068841d1a5e033c1d28eab1eea392c7bd937b08be1e543cd911d10e212d42e1818b2b5e19b42b3418b9c8213cc28a96771d0d046e005847700e60e9c7c793be821f10e42798e41021e033cb2e85151ef63a1c0bf915321161e2c7a2410f9eee03446978f730916390401f84f31f7a01748858785108a100400881d51d0e14447bd811b1df6043c762817b24b9046e72081570b9a0182087c4f31ee634bc0688e41007e01742458785108a100400881d51d0e062c2888f7b00ca01cc005820d0942031c087828102363dba106cf730916390401f80d100ba1e140328f7d041a3dbc14a811a841b390401f80d100ba1e3c4388789267a3d9c31b85b11f2907567de908b1c320bec07dc0e51d89033e0ea8f7b019e107424e907b041a03ec7bb42018cce4fe41f440fb89e63904005848d01f63a1c3be84af0b9a12b41008efb1bda057c952420d883a41ec279849d08b611dc7bb8ded01a2123410080fb1d0d08060328e41001603a40bf911b22a60a043da8cf10f26391477d40cf83aa107483d84f31c8200e4762820108b611dc7bb80fb1bda03447438153019e01ea100d3271bce199c1f441d5883a59747bc842f1eed03f6720815301d61e143c387bf0f2603f409741cb9c823b140a98f711e963dda07ece4102a6002c0bd81791ef63dbc24f90431eb203f20d4c0d11c823b140a980eb007e12b48bc41a59c8205340d28f78833b3904075816f033906960b792211eed06763e1812e822344443eb405b9eee04441d2843520f63dd40aa841309463deca868f7d090e56bc06b8e410072170c88f875f20e63dbc436886b0f121e4c02d8f43033a37b402585d8833b39045088e45049249ec77d415588b6117c1f5804b1bd9053e1d284350826121c7bb8e410072170c9358f78822304447b885c31eee04a47ba8131886e41ea094d66f232a1e62088ce4102223a1c0748f711eee04667bc966f0f0e43c473c4111822206147b88f770b8659bc3c788710f323dd4a9b86510c8e240a088cf711eee3de42148e4109b601142f581110b3e05942bb8f9b1ee9044677d8f711ef2390426d8e412a7e28bc0a68ec48207116c23b8155096101860658f4500c21e2c7bd87db1e2d03f67b18de91ecd03ee7bb842f1a5e14547bc40f182ee1ecc3df889122124dd4140837305e20ccc1be8f6e81cb15dc7bd40e39e8a032c93640e1886a3dca030c0db1e8a1e1c3c587930fb64dec712814e809f23940ba80db10da21bc02787890fb63d14030963f16d637b41598f3922563d9a067d2a11c31032600580bf050e3df47f58f6e8157247c51540a3a8362ada04bcf7b01071724558407d9806421a021c0d12d8201ea01dcf251d0d00de23380428017002c01b8ec5007604c46f6403b806e3b1400580df01f63bea01bc03b0016052c909400b9eee002c7bd848d0076033c06480831bda02ac77d80e31ece01f42e481031ef23dcc05180af1d0e00dc92b80971d8900de01b80650f86442c3c4879701523c8c1578078812f038c7b380cf012e2352057c0f90a2a3c92051c00b02063dcc7bd8f770b923de401d817b02fe06047628e871ede0c5c9aa407d81563bec07180831bda002c7bd80af01460e1c1f28f7300fa3dd2057c0c91eee033c0058f7b091a020c6f680ab1df603940578f71007616dc27980e11d0e03e479240e5910621bc25b40e180163dec05984f309fe13dc3bf8f72815f119cab88f5a8157002c7bd81751eee173406481a700163dec7bb80cf13021f72041cf7700163dec246803b019202bc07080df1ece3bec2e68175010602ac7b7838b050e06a43ea887f041a16dc1cb8ec4815703e49ce40839eee002c7bd80df1df617340708f67019e03240598e87109a1f643ea87dd0f12191443885fb1ee618dc7b892750c9a3df2005c03b019e3ddc04180ab1df600d40058f710bf600f43c287870f7e1e4c0788ec501fa3d6c4fa80e51bd903f60558efb01e23b1407dc14d1c8103c60058f71019e02ac2fd8785107a03ec7bb40e581c23d9c1c58f6f1eaa04bc0788e86806b05cc0b88f6f1eaa3a1a005c0ab1df6020c7bb80b302323a1c0058f79006a04447b9403589f25c32005c0ab1df60464743817100763ddc0648eab1ee6122c07280e11ece06743c491a71ec6075401a806b00ce3dd476280fd001500d601d80ab1df63aac7b980e501c2) (q (ReplayFast.packedGroup 6 0x49ec466826722d6525485640059c8200d401b8f75001608547be84951eee035c02d80051d5614547bd8e87031603a40bf87b5223a4da470b879305020a247b18f67058e092413382771bd900160228f771ef210bc04b8f771ef210bc002805b008a00d41d280111df600dc7ba800b0312146455581b121760552002c05b008a3ddc06b80371eea00d410a8f7d092a0e94720803900223bec005845b00da3de4217805d0f1e21c480684b11ece17247bd8189094635348168005014501b67bb80d7006e3dd424a8e41006a004477d806b00163aac28a8f7b1d0e062c074817f223a4da494b8e1705020a247b78f631ece410c16381bd0369016e0228f77006a0e942098aaf094610bc7bc8561006e3a9a022c035042a0e9401b804500da56bc02d8413029e001c328864707c6138c05c80c50e162b6c7c2941a80db00dc94540458b863ddc06b80371eea00d410a8f7d092a390401c804509463dec9358f7900da2af4839974b031501b67bb80371eea00d402284a30121011601a83a50826080493a40359a5e3ddc06b80371eea00d47b9921d109e1e3c26b403589e6004477d803523623c92021c347211100d601a8d2f1c8200e401b8f751ee612447bb80d726de017201ace871eee116c01b8f7500223bec22f845d1bda3dc40258e3309fa052c76280d702ee3904074917f1c8203a401b8f751ee612440088efb00d60bec7bd81891a5e00e402e80f10f090046005803502ea3ddc00880db0b9a37b40228f7100da116c952814b034e1f6406480351eee01147b8806d0086169c01b8f7501230e94753815480db00d47bb85cd01b600dc7ba849302ea01ac8ea80111bda01147b8804b008601b401a8f770b9a036c01b8f75092605d40488e87012a032404d8f7d05120a3c7b38f6307ee052c25a9585034d032669787891eee036c26b409b874a47eca86872f0cae14746a54095806a3ddc2e680db006e3dd443690728123390407480451ee200d47bb85cd01b600dc7ba849302ea12d4436886f223a1f6c78f811324c60bec0d584f305e23de47b98369254e42b47b74043806a3ddc2e680371eea010c0948f708087038420e80111bda00d47bb85cd01b605d401b8f7500160e740228f7108723de427a82f7109644943ed886d00864882022c0371eea00d47098f76806b00dc7ba803509123dda021c14b02064a9201ac03503c23de201acf7b008634bc7208f7b0072034c02e878f10e21e143df87b30f12011401b8f7500863dcc248806b1eee00446f6804b006a3a1c07481710226224404d818f032a3b147b7837323cd00d67bd8045002237b4025806d1eee02540488aaf00863dcc01b8f7509220e74720803901a601743c2884508061c8c3c788710f1214cc035800b1b4a064c04d816f006a05cc7628f6f01ee4d4c7f5831f1efa0ea431a803303761db407680ef0dfa130204dc06d006e3dd4248806b0016224414080c9018e3d9c2538f7d1c2e3d8c06584b280230044720404581a639047b8804501361e1c02e409b806e3dd40b68f768123010c7b980371eea0244720409588720252048c4f30a2248740488e86812b3dc4030c0371eea3ddc027d66f0d421e12021c0371eea3aac7b88f7701b6010c20e966f0f1e21c4a4f40438a1a3aac2518413075e010cbaf805a80874d44336850d0acd00460ab8010807f1a5483240379eee00fc77d80431ee200dc720804f00c213cc28685111ee63a1c245841f247a02468468f1e80c33ddc030804f007e3bec720857711ba3b12027c03f1df63ddc06d80431ee23dec0ba85cd0122069c0a5842b009d02460218f710fb21e24b37406180863dc420e841f20f63dca01fc0371eee025404880431ee259bc3c788710f12035c04a80611bda00dc04d8e871e4a00fc0c2801b1d8a019c067817b1ef6127c7a840cf8916010c7b88073001644a414080c709423df470b82891ec61b0c7b380cb88b64e6a04dc48b012a00ec0218f712cde1e143d9878901ae002c17d8f7b0aee11ec762828100ce05dc894403b9c82039c074803a812b010c7b880950f0a59ba04ac4f300863dc401b88450f663d7c7b9850d03163dea030c06109e601d403280371c82002c065801102a63b1404a849d075a143428a8cf11ef63a1c14080e902fe446c24d8dbb1ef9025627980431ee200dc7208f73283e2cb43c288450f6648f4052918722a60ac2030c043039600dc01f8e870aee3dec72080e900863dc47bb8061012304c47b94061883e122c17d84ff0f7a213c91e4043806e390408d8ded021e08347b98f77002203440ab81531df63b146978b2d0f0a00fc743864501c900fe07b8f24806f00fc01b8f7a807f390401f8ded00c211dc7b88f7700863b1407581191c81018672080431d8a03ac01f8ded1ef2002c0308f71012202540a5920d0f8e1ea404d908e812339040308f7100863b1401f8ded1ef2002c1248091003e0124a978f390cf610b446e8efb08f60a041178f63037e089c3fc87892cde3dda048c0611ee215ccaa28e4100863b14075803f1bda3de40058091029648343d487bf01f63bec0b180cf198e51dc097817702f23a1c7b7883f23b903ee7208f7900863b14075920d0f5a0672067c6b90cf6052c2b98ec500e6002c0b2932508f606242f1822f1ec649347b78feb0d3632ac128912306fd018601f811b1bd9) (ReplayFast.packedGroup 6 0x12698380492aed014616b8011009e39d40e3845101a2013c73a85970ed64fd400881c708a2012c226803300a20b5c9db9545039a4b04009834a8023013c73a876b0cfe165c9fa87670772004426283e107a20f8c1eb906b057a012c02b91b70f4a55a408381db1bde2d248c992c306c201cc03f80851b162f546208d95192a16aca984085969245cc7ea8d9916360c8c44e407f96ea42046ce40579cea00441f083d70ece19e2028c2372189012e01692aa8023004473a86bd019e5054025804f0ed619fc2cb81ff01be1b8437380af07ea011c1dc876700a2021403f857b00620b8c25c87010e0a132c4e292ef039e072433280570cea02d45a480c915dd02d663b810680af011c69a8ca3244a015c38a873b29de23445d388751e6a13745df85ab1779015e5778bc907fe2eca028c011009e39d435e876b0cfe165c06781ff0166505402580df209e1b8437380af07ea011c1dc93f50ece169c02b85c1231641ac4e291350996051c11e81cf03924ed4996850f0a461ccc0838b4915de014406483d9016a328c0658c8681930d0c8c988c92ce6414c44f93491b3902d684d8c7880a3041c1dc80b507b20144ae08c7920723804a988bb280a3328c7e680c88023013c73a86bd0ed619fc2cb80cf03fe02cca0a804b209e011c1dc93f50ece0d84ad880510b4e015c2e084cb21ea26ac312834329360042028ce75009e1af43b5867f0b2e033c0ff95b105ba0d84a0a80df0dc21b9c05783f50ece021403f857f0af658d49b184b909964bbc028946f25aa112c7a78f192002546c5264051808e0ee40ed862f0686004438a873b11a2225443a8051115e188c9244051808e35d40288c2f09b9033e73a876b0772013c33f859727ea1d9c228844d19de033c835942f1f3a035c84981c9039a18bc2bc89c506c20d0c0238011020e004c86740d78b2e4fd4a1793b71f3902d60238343002102be6778e750ed6011c1dc804f0cfe165c9fa8767016a50bc0428f9d006202bc9db81c9039a18bc4e290f506860d840838010815f02d40428e75009e1dac33f87670b2e4fd4a178f9d00620ee49db81db039218bc05740d18af2551a05ace750dce013c3b5867f0b2e4fd43b386bd019e413c0ff80b32316051c02b8033049a02d202bce750ed6165c02780cf209e1af433f81ff0166462c0a38e1f099602c4370876700620f4c1d283cd075619e402b86d3298102d62cb80cf209e19fc0ff80b32316051c70f84cb008e4fd483580331bc649d405a89c51b4207249da89710e6648940838aef17522e145eb8bc317220db4a0840b58cfe165c0ff95b1016a50f2067c59727ea11242268577019e132c2df8451089a15dc83593b30e660ada067d03f20d60d3205ac1cd276d02162cb8e750ed64fd435e8451010a3a74827823d00fe1402057c9c506c20d0c0238011016a014405787af244a53ba05acc2f0e7e234444a80b524922c54603890d289502d6a5b861f163230e46198c2b0de216ac23140af80a2011c4308d73021a1c546058b6d249101465b88d750d521ab40288d8880232d248c98c4700e6218400840858d7a165c228940b11c618ec34e8f21028a264c28040739a56349ca79917280af1cbc3958678809f1f243b5804f00ae165c9fa9417209e02bc042808b00e615d465c8fff23b6051caad86bd05ae02d40f6932d088219e2042c6e70109032e57786c917ad0326a4d8bb2810b02bc02b85970d7a350c062804f0ed64fd4a0b808b00e615d4aad91db0c5e051c05a8e770882120c33c404f80ae165c3b593f5282e022c0398147209e02146de955b0d7a08c4116834904ce09a401980c707a6323c22085bd07a20ea469a855f008e19e402786531946041c5d98bd517ae2f2429b8bc280e74aa438496591019015e35e85970eba1124057807300ae3ffc0ca96bc80af015c22680af0aee01cc35e80c9212a17b2064c27f29ea022c118803280af02bc22684490aee01cc016801b05ca44d47a087c90ed6015c683903e815f165c9ff80af0b2e50bc9ff8edb0afe15ec382870909a2505c0458baf006658d406482c304de56b411d81d124ed03262cb857f0af613449ff941701161af4a1780b50eb902be2cb942f0d7a112422687c9015e05147ff80b503d6395a05acbaf00660d1c0f294f4815f165c16b844d285e556c1a88231014700cc0f594068137165c2c390a108a20ee424084dd00ea12e476e8fb8812f181c16081e703de5a0422b8032812b0d9c29f40899666114435b9415037a335c044891b0cc208e410340918cda132c3958677291e5822041d4290fd240b203ec361258a592a036cfed165e0422030c4e7053501762ce931c80b73a2ca5d404fa7ea312a022c211000900ee1ad82b506da521a01bc6ad11a2236c44a880308da20eca09826322ce00f40ad80e2806b425c45e401197a255248818b04801702d40c781010065001601a800500c210d47b840059eee00dc7ba8005009e3dc2002c035074a001427984131eee128c7bd800b1ef2053c2178082801700d41d2800509e6104ca8695af00223bec01d800b015e01f4093400b806a128c7bd8f7701ae3df42438633006e3dd40358e8702fe01140058f6705121d7c88b8f6f05e229e2022c0d71efa00dc7ba806b1ec6506c1479455110a1b42005cf7d006a128c7bd80111df6002c3dd80c3018a))) (q (ReplayFast.packedGroup 6 0x26c86a88d1004a22544558ab31faa597c35285f920c60ee452e81db0be206e42f940e594562ae438680e515320d7486a871511a2236cb47883b155605b41ca856d015505b654c835d055a0ad452e8dbf15661a944f491c31561056e2288cb925c9055686a88cf20a61c540aa8b391266070a0aad0d511a232dc71e81550d8e542c93791c11a0a056c84182d903ca07640e9943c82ab43544688cb71c7a0c6c0ad815524dd056e4e785a70b5634142cc8455177224bc7ff81eb126d0556a4d90830b86011c86a88d9111e0a5ca8982d50d5619ec38a89cd2936427495a82952c8e22ec368914f10f5053e3b485591b3e1c042618db50e99026e0aa8a43013615b4526409b829e295404d8a4f21aa233c82988d101ca056c0088a4102ce52948a18a3d0b8e38b20aac14f14aa03940ad809b149e291c0aa86b32b42293465b931682ab026c5278a470d56295438a80e514a617e4831938703b60ee447f90b2829f053c0b68155148e16345248559263505b6072814f0b3e19dc04d8a4f0ece4ca452985f90d4a393c522815b0136293c1e191e4829f29340aa8a470b12053a0aac767216203920a7c14f0cda29420a7c09b149e291c0ad815481cb039433680e502da488c0ad809b149e29546b986ab0d4a291c09b8a5281cb05b49118a4902b6026c5278a51029e295438b8fe3148e15b44218a4d0136293c86a88db10762364447815b1ae61ab45108a4301ca5ac48ff8d631bca0e542d7836e829f294433b8a452a7628fc04d8a4f02da29241e2922302b6053c6a391a322e6292c52386ad14a628f4930901c829f290c04d8a4f029e0db452696b1079105b60b68a4502de43544688a2101ca166c3b5815b0136293c387856d2652291cb478a5281cb026c52790d511b620ec46c888f11ae21444688863112a290c5108a4d266243cc0728a4682df2954a9d8a55147e05bc0b68a43148a288404d8a4f0f4219b45258a5106da053c52696b10b1616ac29d912082df05b40a98db482db05b433b8a5482db05b40ad809b149e1cdc86a8d7311b21aac4478a47247e3fa45258f99149a5ac48cf416d819e28842c890db148d05963a985ab0a6a558a0adca4306aa29041ae8a2102b60d6c51e953b0ddd058e44a89330c45056e521835514820d6c51e835d144212a452a41578a8a4bc204dc1430ce6026c75286751489026e52a873f01362342072c0111481026e04d8a4d14aa1c349688dbf03d207c45b18a21147a242c5be80e5148d026e52a809b1086293452a8a4702ae36fc51e415794aa1cfc468870d16fa2d8c510409b94aa210c39f88d110ea1f343608a49149a1c3433a8025144236fc51e8a43253e026c52941538b2a43020a7c7691442242c31984f3029e16449118a470ab23ad40a98b20829f28841ae814f148e05566a38154829f053c1ff81558cee29120a7c76912161c8c31984f3029e054c7578dcb148a292429b8c7114a5054e3f691b50d7a16747a88189202e177439e84511cc9053e2ce95a52b6a337452285330ab2169c6dc8a48828b168c26293e525c604fc0a283a72a5e39c4a9a4145a60a19fa04bd233012d03460c180d080771c8401d411d89a60472098c6b904f904a61e08628824b168c690411b8b460f3a08cc6af1acd02be07c80ae822700a41db40078db2001a088d3070d3d043e3038eb8821313347cb410586da526a081c6b316a104061ad909106ce088c5f385a72be204ac465857e81fb1accaea40fb8ce62aca079cab30bce067c16b8e932b4503c6352854a81db0b5c3b580ec81df0b5c3b380ed9b461b5c94340eb9b8e0012073cd3f151d03961f085a1002d025e04b847c81c7363c1ad8e831065038655981df14b901461af8050806f234415a80371c59036e3b387c881a3057c9d840cf88725c24067855b01b6038453686ad01a1038606d86a30ab6033c21c8e9115d61aac3528ac7213e2bc206dc0cf0ab6155c51d854d15ba2b942d585330cea2bac3878cb11551034633a8aea819f19d4068854d15ae033c29980db0e7e233c8298557154603849f688b906c239b454840e18e7e236444792cf272a467a06dc0d1019e1534299873f0cea233c56b8a7d290a2a8a068c0d1081e03cc2ad80d78662419a068c0d10aae15342ad830481a30344299873f11a2225406b805f25361c540ed94b7158a283c57640d78e7e234444a92d103b652dc5628a390d564fa455340d186761acc06785330e7e233c829854d01a2017c06d80d70b46234444a86ab16524a6a06dc0cf0a9a038435580db15b221ec0ed929a81c32af406dd3ed06c239b2068c715119e414c468861925a2076c06d82dd01c240549bf80d081c31c54963823506c24fb447481c31579036e467905311a24dcc65b80d7957a2a6c45c8a8881a3470c65b8a2c819f033c19d85330aae153456a94cd11a2225433a8adf157e1aac55093e91466017c94d89f115c1033e2ab80cf0cea2b7a067c55715c6153456a87190a661ce4065c8d101932254a5b80b583b64b42058c67316c5021638e86c9010902be1838124811f088c76040858bfe1a9c450863c80ff1c74a4340739bce159202bc71d1d1901462c886af1169013e56396111475012615a9176802300440278e750ed619fc2cb80510092071c22882d72aee023c05887b7260d0126008859700910146008859700a2) (q (ReplayFast.packedGroup 6 0x4644429843d11362a340878091019201745478555006e1624549960926e6351c3398a908123017454780c901360244513858b150a4dcc0d087670ce619dc3368a91006e2a4c6db8d4714b21f245444091812203ec52c809b01922a14a9890cd14dd024602e8a8f0192169c2d58091151903ee2cc80fa82db19dc06440fb9f6e032202eca8500ba03243b493730b3e4c949cb405d819219dc01b80c902862a4402e8a89078603ec3598a9522e616342c88a8b0b06289a07dca890192577451385911a8e03ea02ec6bd00ba0322087c88f0b4e217a07dc66d1525032e2cd92df09e103260368a8d152e03ec46c888f0192050c5478fdd0b5602aca858a950d8e4454544885f0cea00da064ca9101f6236444788d100da2a3454b8715150a03245478fdd0b5602ac9f68d63152a289c0658683151232dc2c4838881972a3c07d8a9701562a54468889514b24e5c0878cb7152604dc54440c9952203240658a94824b597c04d40cb952e032c07d40c98ed62a44064806d0d6605b43378731024a35620b6c6b30ed62a4407d88d1112a2a4c0878a59024b01b45468a970eba416c2cd8a890a722a2a087ce810135032607d88cf20a601b45468a97020e29bc0cf86b3150a5414ad08a8e80db043c07d88d101922a240368a91152e1c340a18025151e289c5be8dbf14b1043e0368675152103ee86a8a96819301b45488a9701922a540558143151d03260368a910c0e2a5c6df92d103d21144659406d952e43544688895019203ec20782d500da12f426182ed0772076c7da861e80db2a5c07d80c921aa234445588950e2a01b452c810f01e22a52087c06d14b2038407d406d95162a5c07d80c90136435446888951232597cacc8a9500da00da07dc0c901362a5c86a88d1112a2a2408780fb14b2565ca098037078e31bc545410f952e435446888950e2a2a54a5b967d270e076c0fb8a8a81f72a2435580c9152e4354467905311a2225448c86b901f629bc5428331014e0dfc9578f8f063a1b1c3098a8b0d320f1c1d38fde81f72a2416a80ef1516168c1028c6f021e50fa077c6ab112a0f1c6e240c9952e435446888951232289c0cf82d501922a2496886ab067a076c52c94b7267207940f58a9516962a4a064d373144e2a5c86a88d101922a2c2c796411c5a1a9452c8a9501c315b480e40c9952e289c38a80c923864fe454740c98d461a943568a9514b2254480e40ab81f603bc98b80e10b86032452c80ab1cde296a064c0fb01de03243528dbf152228d486a88db107643cc55140fb802203ec06440ef81921a9c352873701de2d8c56040ef80220324352875101f6049464b80ef1521049698b80e101921a940588a6681f71a9c35285b51b7e2b02064c0fb01924c5a07dd31701c21cdc0928a6716c64c5c07081250e1a170c91c80fa824b049498b870d1b7e2b042c488af02de12a40b68a9082df36fc98b870d024a2b042c488af146a0d745514125a62e1c342e18dbf024a28d496793eb02dd04966df812502df004454841259b7e4c5c3868125115e05b61aa8aa2824b36fc3a980ef82ce2a8a070c67b020e1c3407085c306664a7c12490d5119e414c07780ab294a28a2077d0d50e1a1aa40708357115e233c82985890b86011c2c288ab103e4fd42628975080a1314354873716c62b9c5608e47024a2a8c299810081c31c3494f88ab0d521c5439b80e121aa233c82980ef144e05b432f88af151613144ba8b6315261f04548416d86b62a12077c70d253e1aa4124867b2a9203bc07dd37f115d03be33d95490b1203960088a2c81c319ec08340ab8e2a50342d388ab01560384407871504e2470c0239239144e28dc7538223087a199c95992ce81c31a943548a670cce29a2055c80f0b56169c38a85ff0d92435405588d70b6a1aa4452859714c6296431e84cb265e0e041fa929125fe295a055c71528e609c421e8ea7008d01260f2827e80771dbc6c74037806e2acc0a180e115722a6401d8a73004a28ac05581f88077026c54c80e1157200ec55b80371566181c0a18923004a36fc968896501564dac52e8b1d0e2a0122070c0fb006f2a6401b8ab902da00dc55c803b156e1acc0b985f7006e2ae43b380e5264a16140708fcb0d561f2455540e581c200dc55c876700762adc52e866d06b61ab455a85f7237a3f2a070c1db006e2ae430c803b156e026c070896914e603bc3368a87156a0d5410e9180806f186486a8037119e236c0ed90531076026c983873700762484543835522864594a52924705660ae424d81750f4e22ec36886330cf100de86a88cf20a6234440f871500762adc359809b006e29740728a8706aa0d9c8a18a6103862aac2b681670155039630c873721aa026c01b8a5d00762adc28d8678806f0d6c01b403b81ca00ec364816d8cda2ad2047c6a9011d00ee0b68a9902de2a1c1b3803b0d7e2acc352870f02ee28ac94e92eb156105de01d86bf2baa03920b7ca9900761afc072816f02e70d740b9416f82de2ac401d80e50ece4c942c2816d15321afc55986a50e1e15244578755044223cc9578a7305ba0e440b9d5d5145505be26f803b813605b40708a5d15661a943878a99056a00ec4008a73150e05bc55887c501362a6415a870f14562ec42b68aaa82df026c54c8a5d0cf6170caa48a2b01564a7caa0416d8ce603960728ab91246) (ReplayFast.packedGroup 6 0x103c083819f0a86021c0d4c73f11b620ec1fe90e1189a06768e090d318d64594098c6c70b4e065c156831b0339021e2a1873f119e414c0cf81072b9a3c6c36385a7063616645dc8455125e021c0f5813109b10696156819d8b3224dc901892e83072f7c60a90d506da150c46890d3103e169c2cc84cb25c64cbc65090af17d9051616b8ea2822f02b4023866f008b103c63e836d016a27dc39b8d5f28f2526c8e088db09361b3c41d81170ea20e3489e80d902ea44cc0fe83310089045e6b9887b06aa076c9838a8e81e7103c0cf80b5183230dc90581c507720f1c43c8aca816b045c86a88d1112a03cc05a86ad04920b541908134822f02d407982490e6e03961988da8816b435446888950d5a1c540728249101e09c407980b5028a045c57c4145a1aa233c82980b50d5a051457f8af702d3237c2e294a4828b4354468889501e6045e9e7941281cb02d41248619022e01dc072411781e6092430c8737240a552408b8c6f1b5212f498383312b0e0f441f1860b22a9045e1249549240a03cc2628581027e0c44852906a822305141c940f381e602d4124816906b60d5c08b8111151e49e49c8411796822cfc59e411181e605a41ad810d0e7e234443a824902222b2c68883130cfe33ea088c0f302d20d6c12481111a0a014c33f8cf88223222c9f640f382d20d6c14b816906ae0d6c30c80f3099200445c940f381e60b5435681df286217d4a1e40f3808e1ab41248619033e041c0c180f3022e3a4c08886f525b64962079c73706b640e4083819f008e1ab41248619081e045c74980f32b462e3c16b92f1272106363568d72830719bc08bc40f022e05a638a80470d5a09c208bc6ad0c320d6c08b887b03be132208bcd1d1a16014c67f40b5816a052c124861925a20d7c356819f24b221ec74490d50b16011c35688d111b6225441d861d0bea05a40bc81171a3905e6068916682d3011c5e68117a9c6437203bd2d103b601dc355811702d20d7c8974169822e4b440ed807702d22bfc5a0835b056a435423688d082d34b440ed86ab10f6067c2c4805324b240dc958873119b1045e96881db00ee067c355887b022e2c4c58b87150b12014c398827119b240da08bc6ab25a2076c2c8925906ba296a03bc45b2492045c58a8c35180e243449c8ab302d243cc1c78bf506c2435472888d102561f3403b8fb882d320d446994790cde30f208bc6af08b60206a72935e80df14cc9798b1c80933d8420d40438086002c2618331009201bc2ca954520b901be1988e0c8093002c1988b1f0725010e26180430b4605a404680ad27f247ac0058331235a57640bc819d1c86533c1754043898652842d193f9001601bc05680430102045c0bc804907da0674a70914919d901269fc85a309861b140468c592292012208bc00b020e168c86093f922c605e408b86c5011a4d048a48c4520aa50920bcc5a3218202b4012411780160dfc2d190c10662130ca5093f9029602b412483ed033a53848a48e0f022e3d0c4df40818b464304083833127f2130ca5083b9098e0f541d28d69010205ac6228183070a06340bc85e6831b168c86095aa810301d401b8ac715d62b942c4870f095a50acaa290b68087168c86084c3294202b49928b630086020400f83a70dc2110a040c4c3294202b404083ec80874fe480e400b8656002c16a816f00864b2439984c320fa153468c9197023e4f9c8b6404382de010c0a9867880870cac0f582d5287e1ccc19584c320fa06ac0d881a5023e0cb42d0812d004e17d40b7815300164fe4277880b008606340a3944d23e606cc01386c508b618cc0ed8fff035245ac1c18dd30502421c0dc81b51e663c34797885d1e5506d60da8f0f0377109401b41b99df23bfc77e8f051eda21720dac21b013504b608f82d5025906c60d586c50b420b549f991b68357130c16a935b02de0fb425541a99e2a4e549cf9062834b0b54324943e833b27cca5040438e66047c6838043065905be16a93088103006435c9285010e538c04081310a9d01c6734842f02dd002e35c873309860b541028b9d1e26185430386132a76501c038925b023e341c0058577033a0cb40d2869d2cca4b620d2c2a9028e4b9a0ced3c50cb21a72038c4c3173a184c30382d51e26081435c87332a76501c0388027023e475c6ad854d082a4ae40619665278a4b64196407189860b5410286b90e662494038969b0dc632aa048c4392636047c26791971a0e06947e9801b005a009c017915d0e660674908818f05c247340d492150356211c04841ab831e3ffc35b818f21be031c0d5822f065a09ec32c84770d3906ae6e78feb0aee1a72048c6b7012206cc83a869721c906a6013801b099e00bc08f9197005a27640d3c32f280d069600d802d004e00bc312915c833b10249f78c690a59064e69e8c6f25a5062e35c8e36815f550c057870a8313555c73f8278830b18bc9c0417b99aa0d9c6894179a2c64c7a0bbd25f28721aac6b0417387321cdc22581730b262b2429990d5119e414c3b585e90b4e1d843378d6e82e714cc98d95c482df39a42168f2682db288c52d81a114c903d607a8a9c821f4fec0dc40fb8caa398a068c35b0d5a200cb528e2a812303440af91b480bb017433680c880bb017454486bd0192165c990405d95260244299805d151e03242c4816d006e12b43398a911f22))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4a9d8aee80f30b5403c80ad25a202ec1b080d0817701e405d92d1015a47043639549004246aa068c021069502b686a80d125a2116c46d883b11b2223c468807925622a9438692450176050c92988af0d5e493c8f88c370c0e06844b280ad072903460088ac2815b034415a8c31015a30da068cbc7179a02b629e91de80f3491416a801125a2076c0f281eb015a1c5439d88d1112a52dc03c80871ad501e696881db015a1c5439d88d1112a52dc46790531b7e0b540e185f5287a01e459c8d8c815b1ad400892d103d607946df8aa5248a0b545b792551aca0d746b986a7015903363a38d908177435446d883b11a6234455280d1017639b406b83612936169c49480cc81a34b4486a80d111a2225438a8aa505aa076c0798c3d186252dc39984cb287a310c90a85f5009a254c0e18f65183903ce57390d511b620ec468871505aa1ab483085f5287a2f1c0bc8b6481a3004403c90d511b620ec4698aa501ae03cc53480d1013503ce35586ad1839034686a88db1076234415a916706b6077c06887c508da2d62066cc1f0199035e3868bd3187a35946c7805106c23a845b740cd912a552495892d11ae6076c58194b7188605e45b940bb927a552203cc01121aa2344552870d248a0b5496881e503d61ad403c8b6f1aca0d74b4780ad9b36021e11a8f2125d901e655290d525a2076c27988d1112a01e40b990a9296e188c6b583b9078e4fa46c1810f16e501e627990d5119e414c38a8737046a2ce496286b906c24fb439a91c10b4e1b1c96881db03d6070c65590511abd011600585672635010630c8737033e041c20780870082168c02286ab0176010c26283190772576c90c80790bce03342c48547095a1cfc46888d910c6223c23a80ad0bb5033630c80870e6e041c05d8041033e103c02184c506324864aed8079008a1aac1dc81c50d723224547873b11a2236c44a881f1076188c0ed80cd1a3a4adc64640cd8082017c0cf40bb808a1aac05a819f0082021c05d8c130786071402f8c368177011405a8041010e03345ee888d0e2a02ea066c71b017622340828bfc8177169c0cf861901763a5c0a840bb8b121aac2d183c30a8e12b439d88d111b2218c44784752bfa02b603a819702d5011605a819f020e0104043867b0296103c0228c0f17be306438d873b11a2233c40f8813015a02ec2d38e96817702d4207804517be1c6c39d88cf20a63c6c5ff40ad8a8e1c6c5ff8bed12b6463462d9241038246643fd407980f2374c8ac85ac80f308d435c896b155a446434e4045833e010426285a30e6e010c043856709d50106043840f008e035c0208acb2ace01e463e89f71a6251fc2a2815711a2233c46d8751112a21d4409883b09ba1bdc37d8045020a573497495650c3e4264319849b07b901e620780411596021cab38047020e02d430c86ab27fa055c6098d450a360542020c04100a6021c2078107033e02d430c807902a20ff4607407980820f142a1873f01ae236c41d804725e21d44871840f020e067c05a80790352041c0cf836d2382041497481312ac901e60c18c168083035c043840f020e067c05a80411a5a31ec03c80bb19e62ed203cc547081e31ec60a81071aaa146c1b5927d1975010602080d7010e041c05a861902a23044079851b1a75010635580d7008e067c0a580b50a8e22341e184ad112e1cfc9fe80ad11a2235c46c84f3112a218c428888f077a188c2378475086257f424980cd008201e4951840681af011c043840f020e02d439b903901ae043467b8c6119d61aac281871b095a071439c8d0b11a2218c6e0846e821b103c083819f00a62ffc4e58c5f19d21ae438d9027171e438c39c86f725e233e44688751112a207c2cc8bb908aa0ff430f8fff193a076c708827881af021c39b9039008e103c67d896123ea2b2a043c087022e055408680d7081e02d4a8a88cf20a6058c0b28bff0a7230020b2c40f020e067c0b28c5f07fa416464e4165820e067c29c8c6120b20ff464f416382aa035c08b840f19f614e456540d7810e045c207819f0e6e33e406b8d1100a634120aac155033d045e0cf811702ab1cdc06b4117810e1c5439d8047015a233c82980b50ee6103c08b819f020e05140aa844711b620ec870819c82ab103c8708a8f228e32f208bcc1917be541460b40bb982a051465d40ad881e041c0cf80b506aa1c5439d88d1119e2364829888f015a055456580bb028a420c8a38cc881772f84a828c22815b0d540568c19028a2a3a056c355015a051465d8165197902b660a8165182d021e04380ad022e03cc33780ba82ab1aac1e3805302c62a3a079c6ab27fa0f1c39b9479119e204c43d81db008e103c083819f016a18646b9835501e62f840a287b881e70d54ad182c905ae57445cc40bb822e02b404380f3033e011c355810702aa051405d8a8e82ab067c355810700a6051405d8cce81e7045c02380ad010e1aac0cf80b501e630a45f2854306da53bc869952d17ed045e637819e815b067c63780b5015a3004565808702aa041a056c0870d560f1c0e280530cde3472043c737081e041c0cf80b50c32021c67d8bff18be02b467b85430e7e233c82983fd193a411c2d3840b19fe59442644087833e31bc08b80b50cde067c2078183020e021c6aa8c7b28f20db4468949b103e169c2cc83fd265e32ec0958c5a810f) (q (ReplayFast.packedGroup 6 0x1a42c580d1010a4c2c35289bc81a301ac03489b11c62275a04fc06700d2027c98584df13a9027e26f8a8e8133020c049806b00d2208c41288a90fa24afc3458935007e19a44eb92bb09be282a049c03f000201ac034895f0126208c45492bf0d16027c4ae40938002019c03489452616251a041c093010600fc000809912be27ec1ae85911f6e164c2ca8a1314064aec38887d30eaa1aac3398a188133026406884df13ed034601f800100d601a47db85850b2616544ac8acb06ba1c447fa922d1416027e334893481330004068803f00d6026404f808512aa16aca688130810b01ac034835d25761f3c3e988a90109027e04f803e813300fc04c809f8d4e1a9433989f88133132c01f872b00d601a404c86890bea524204cc00101a200fc0358065116622c43e98867257619dc4a58949095a11c2049c083007e0004035806500d2251c4ed89c90d4e16443b38fb70d7e22242c989cd13aa0b5c04989d10e56132c33b870b138e17d425692e0812700fc0948677138d020e294803f8002258c4ee8083142e4aec3e59139007e270c3e788a90fa6162c1ae806b00d200444fe809314361aec04c8a1f0d4e021204cc9fd0f9644e401f89c30f9e219440389dd0002258c1ae806b00ca01a404b8607133a1abc13092310231024e000896313ba020c50b92bb0f9644e401f89c3002227f43e8858b06ba1c3c35588e0810700044b181431436164c2d98a1f01ae180c4ce403f93ba000e03380692615000649f800301060004aa4953b00130b5c6534001aa760024041806700d601941bf803f00022a3c4c3899f06b60db47708e151b56058403580690ece4c3caae9329137a307c4d989c10bf2162497a40018106002401f837f00ce01ac032806926160d9c4138ee11c2a36ac47c816102be395478e800102a21d92000c06700d24c2c41388f90b4e00044d688b92c1226a2000c06700d24c2c4138821102e0d9c0a5872105960d5404c80010126011c2e384d510e5024e1f98754807f019c4c489b113aa26841ab8375228a209c47c90bf20b2169cb0489d08013020c03380090b4e54ec01f8989136226841ab914522c2411a01fd53b06fe00fc00485770b4e020c0338065012603c41b38ddb04da5752049c06700d203cc4c3403f801215dc0338069007e024c1978ecc812726c4033806906fe26841ba8ece807f00242bb805d0b4e019c0348ce706ce1c74390871f1d9e0dfc0ca8383054a3b34761830b013e39ca004c91700d200fc00480932a760dfc4d083751f45024e01f806900ce0544673403f807e04c2042c6890dda1d5201fc03f021a54ec07e403f807e0214004815f0e3a019c034953b06fe247402e80df1921021601f8009010a1cac319806500d2024c6fc837f0af237dc4b6852b25fe15549934093821a024c07e410d86da460a07ec9a106ce267a049c06500d20cbc6fb4085810a055403380690b561c744dc8c9113a102163199537001200fc042815f01261d7c06fc0691e0e369c7d085cd01be1b245094093aa760dfa042c06500d2467431c8deb010a456c6fc408580ca01a404284ff2a7e3742004c09301060022049c68f2ba900fe0418093007e020c0498ebf00ce03f41218245018a00c40eb93a31c9a24d4a9b811702ae439c0338ee3021a16ac0424157a1ce3afc03381570c721d7c7634157a1ce019c3af8ede822f3bcc76586391ddd03f6049808300ce0194347869701fa045c6f040fd81261a5c347808300ce019407e8ddf022f1d9c37489eb22e9037e04187670ce6037a07ec0930d2e1a3c041876701fa19cc505870f01bd03f603380650b9a1ba44f591752156375a049c06700d23b5c08b80fd0125037e033806913aa0e84547899514164c2c3568827237a1d52049c06900ce3b640498a130d9204c2049c06700d237640418ed30b9a172475d8ed501be055caf384790126007c65a415780ce01a43a48ecc822f019c0348ed70ece1b1c6ec808300ce01a408b868d2bce3aec0aa85cd1da50556033806913aa2a3c64881518e3a04c63368934822f12843638dd900ce01a4769810d0b9a3aec06f95e708f2024c00f8458821b019c035806913aa2a3c4ca8a1326161aa49f08686820b019403580691bfe031425384a3175624d4710820f1be102164e883671371020e35f95d48007167c7db95dd0cee1af40014009aab24edc1224003abba1a8c2cf876900ca01a400185590aa604146da82ef05d61c2416c862d251209d490185e12bae41ec5ca868f1dd1000eaee86a30296019c034843f020a05540018009026209b476a842d1da100262cf815f2b69000eaee86a3087e04140aa859f02960194034816b000606b40a880090106043433682f5022e24d41fa896f010a25f20aac62b07d1002604c800900d601940a8868f1c361eac71341518132002403280691c061eac6fd413181320024033806b1de238d43d58ee6822f247415a890e821b01ac03280691c0a38246fa84210d1e4f2c703410580ca01a44e3898d148a27844ef835b056a27fc50a40f3930a1c8467340f19362267ca98896681af4afc45988090d4a260c032806906be4d32068c58b0b12252a05dc06700d64354468881f115603441a0904b0ea21a2405d40d1a1aa23444558895192e12a44dc89bd203a03c44e040bb93a240744ed40ad804e00bc8e7860a80f3) (ReplayFast.packedGroup 6 0x4d8457740658e8e02c45758053158e2bc403190b71d420d8466385f9008a2b4c1e386ab00ca2bbca5486c921d1019625f804515a60f1c35589410c1e0bb40ed81e50c42094c44d8add089621dc18940538ada011402380b115d62b4c0299305216e1a0c8b98af0808b250403292f70b520bac198806b0ada0112035c065155225045b18aeb01364bdc1768a6d009222740928e8115e23a4c577406596c62bac56386ab00ce00dc1e1940703b601ac840858915ca137c2d9806480d7019c5548b6306b642dc5368f9f0086043c2b388fa80d3026c0ef8ac70e1e45a45544067819e4c6a032ca6d15e2026c0ef8aa9011e552402e406395ca026c563858915d62bc42fc86a50e1e230c44c806315a6019453681df2b2e3cdc55c83b9019e3e9a032caeb15e22b1c0318ad300861792031cae50b121a94387955e80a70ee41e38f3b158d01260ef86ad06b60ad441d8809195a0e3412e934700b900fe2d786cd24dd00362c5819b0b62175a001c3310009000600088d1012d000604b800305ae0bb401f80010006003440f88030f9a2474032806903b60124029835b01260262029c91d132a4aec4a140498932014a01fc00d2696014a000c00300a60034000873700c64b1416b8205007e55a48429427061a428a01fc003001a079416b805325da051caa28053046a0b5cb5b8205258a018c7a68af505520afa001c0010e6e032440f8003123900360418085013e00fc03380530d72018c22885cf03ca07ac3e4880d29964b940c780bb1c924a44340800d203a387c11285c10a0204147ae869c801b014c9728451014201ac03493190b76177c2f1804920ea3d747d88e8f1f523ebc0068f0a80cf207c029891d00c6019c03481e503d64c2c4d9823505ae3e0a05dc68300a5027e0428dbf0001021602980850c0e00fc04f898f222a081c15180112711027e0ed881f10062474032806906b6026612d82b5013d0216042881f1006247403280992846027e48e806700d225bc008930b12cd0266033881f123a01a44c7930b0022261a042c81f123a019c034809f13f1020e46790530002020c04c92d11006076c049899700ce200c0ed809308b6207c3e6891d00d24c2c4c3808512864aec0a18994810b014c0318084813300fc40f809900a62474000806300ce01a46df81eb00fa48ec98586c7137a5a047a6409980ce207c029891d0002018c0348dbf05aa07940f5930b010e26f2049c91d00ca01a41ad96a88107218c40f8803123a000403280690d56024c041819f134e41344da809913220d6c13081df12e502661fe80528107000443180930d56236c41d881f123a019c034930b136a020c6b98591195e253a041c053123a0d6c1ae899107fa253a029c0990176020c4fd809711a2218c02980931405014e04c80bb010627ec3558001020e019c035806500d2225440f886300a60ee40e2861b08e624d42fa86f90ea61cc41a093371381014e2628863112a014c04c80bb010627ec3558001020e01ac0328f3f13da46441e1893526061cc409c895e80a7026405d808313f61aac000891d00d6019405a8a131336014c2c480d114061cfc46887cd10c64aec239895f0772043a041c0990106000205dc0990002020c04c8001123a041c2b680b51426266c068873f119e414c05d8a030016281c45c8011138102ee00080990ada02d44cd8a13123a034439f88d10f9a4aec4af808d0d7a01a496e866b0dee1bcc37d80ba81a3000408381730a86002c50140998002247404c90d511a21f3450c814314264aec058895e813300044568001123a041c04c89350e621c34033806b00d2034433389f921aa1a9c4688689103e17d498589bd05ba365c5008b4f0b1a2574457835b0952265a068c001013224d43339317123a019c034881f013f4c2c00889bc813301ac034868a812f4354000409380d601943559310810b0be42c08fc28107435495e92be807f4b44000c91d007e0004487403f9212024c1ae806700ca01a415a803f0106097c3a7815d0fa220e48b3403f81260684496803f03be050c4984083900e20dc8b3403f81260ad41ae806500d2096c4038837007e0cd4489403f8106076c4b4803e810700fc396809306ba0194034832f05aa19cc336893501061ab42fb95530c39020e032806912f20ad412d8805100e1fbc41b821f288a0e32000c0010132251c04186b9007e1d9c4448911139a272404289b106b2025c33989d6812f01ac03286ab078e28544329302810b026401f8083010a1d9c48889c90d7222244e68001128e162c0358065012e146c4eb8935078e17dc4998e5a81330214041803f00ce01a4049835d0b164aec3e587d320a644e49858099013e035c06d80d11379036e339803e81af1c3c90740d18ece4c9428d89350e3a0b5c11a86b901a1027e35c89b3046a1d9c992851b126a1c7404f870701a34bb4963857106c2501434e409fa0560b04363856f255e53744d2409981b600fa049c0011209021604186b9007e0214a0189d4810b020c35c803f0002018c04285cf012e500c4fb8a0b0d5625641ae85910e1e01ac03288c310ca11cc1dc83c707262b2a042c0830d7200fc0429403151d021601f806709be25dca9d89ad0cda45ec49a408380ce01a40418093010a27044ed930b104a1f4495d84df142502160418093007e026404f867300ce))) (q (ReplayFast.packedGroup 6 0x504118806080770e94a9d92051c5e0b5401d835105d6501cb028113009a0bcc78483ed01fe002c276856d0acd00ee902822d018e54ec1d28e2f05aa08c4030804500360e94a0396051eba00ec68c8f0907da10442d08e3a808b481416a804502de46ea030d20505aa00be8b6832a80570b540308031005600bc00f83ad075e0ec4031928110b628243968419018a02cc0618065258601a4120878d0cf101a63598e3680cb01841d8801f05aa00ac01883ad10b600bc1d78a090832030c05980c500ca08fc0c5824680cb0004030802f0762007c16a802b0062018c42d83af141210640618123018a083c0598487271a4a0439682f10cf2050c012863103da159c58e81b7029250a414882930fca3a6415380d505165b32031c06107620ebc00f802f005600c416a806310b6282420c95451b65018e16a830d2501018603182d500c202cc032406180c6433c0309695065e0b540348379093a128c0358ea70ac901ae20896dd0cf2189c983406980c601846d982d500cb05642094063a19e01841858309065e0b5417880630186061c0ca837b082623b42f582910986133c68b969500ca0a4c9b881130145018e8678061061638bc16a806300d24eec29540698996018a032ce99118e01c2031d0cf00c20cbc83d8413082e48ac06280b30706199c74d8065163a3e9c03140658bd61dac0d7859f0bd1018e0db8071002e520c0238dc3272a119407a40619c5e0b540308413082e030c32a86472351018671782d500c61454284832d00c21054062882a80c7433c19780570172104433c8d29004a050c8da80711f864b4478a405780ae1052030c2d50a2a5b7432d966a80af0b54843851d0caa59aa029c2530c0a07ca027ce63031101261bf95b100c101161028fbe8087010c24d848d2069010e819848f207500e60228493092e123424d80391d663ac40248eb68073124c24b848d093609240218ffb208a40f481883ad00a614742928e6b007210746d74039891a124c81e849b208a02742d3803900ae3cc4027870b1dda0ce47d980f71e06472c1788f9323fa399c14e90aa80af02740528d490f161f6c8f04053892e12348188493207a126cb8d90448087124c246848700c6014c28a80430832104c8208ff70cba195c02b40538492018c24b848d0936027405284870b4e3fc481a900b00a63c0c775833900ca142c28b960b01f2013c09090eb1e56030480780691f560cdc730814d23c6479a034c6952cb5019605787450661014e187830b060e014c032953f0e9601ca032c50b0c95014e8078f8d05e2014c7d580652c161a4436e829d11d63f42032d53f00d63baa031c497091a121c20e8065086e3fc4805866f00c639eca9f900f1dd601a4178830f00a63e347d5806b8fce086c3718fd080d354fc77581271cc223747954063a016123424b809d090e169c2a880631e063bac19c960b01f20484875900f17121a547d5834f066e16bc54740638a2e142c20e82f1061e0c1c0298f8d2c16514c7d586910872406c01e91fd0432018c7ab4065892e123424d843720690116022809a80c7189c30b4057a50602ba029c6950f45013e18380f923b901260248eac808b124c24b848d056a01143718fd71fb23f44024c3ad1b75011624b848d0936121c75b9045208240d421b83ad11e1010e28a907a807709ac6f740178076005c0228add0086011456e8083009e005c024805d15520d9c85b8ad300a6021441d901d158e035cb028aea80a71c440418ae5002e013c35c804900ba2aa41b390b700a602c45638aeb01ae1aac65b882713de23cc530889909d1011657280171552012485b805d09e637f478a804500a602c4569844b158e12ec575404f802e012402e8aa9009e2b4c022804315ba00ec5728f151bf9013e578803b15ca1c4400b804900ba2aa41b390b7009e2bac03186a500a64a7451d404f809202c43338f1515de1b2402b403b89be005e024805d15520d9c85b809b14da0ad400b8ad30e2200ec575804f15e21aa483681430105013e01d8aeb13a6013a01dc04f1552026c024805d14da0d9c01d4017809e2aa404d804900ba29b41b3801715d600ee0ef86ad0076023c1738aef15e208843068206802f013c2d089411c7e0f840f881e9002d013e554809b009201745368cad107620cc15a8367216e2b1c357806515d601a456980451476013c2c893eb01c61bac11088e7290e0e6c57840698e2248d2032cac71552026c024805d14da32b44198619060601a42c68ad2809300440328a6d01262bac563806f15a6163416b809b155201241ad80d680cb01bc5698ac701262bac1e386ab0b1a0b5c554930703b642041ae8a3b00ca2044035409385ae4c240a18ae5158e01bc5698a6d016228ec1af84e10cea2ae2034caeb008a01a451d408594762aa478a835d071d01be0228a3b158e1654049808515d6050c5728aa91e2a0d741c788311072414c447914715ba5a8c01b806f2bf9024e12584c5008a0b5c4a08361069a051c049814321fa19d455481b31e2a00dc1b68a8326b250f4577913715ba159c5aa8f2c81270d849618ac7008a28ec2c882d701362bac554835d01ae0124536933f046a018a042c04514762b1c38786ab010a01a60348a6c810b011451d933f15ca4a745544083a1da0114023406b85ae02c40328aeb260e04ec28d81db0d8e) (q (ReplayFast.packedGroup 6 0x137437b86fb013a01445bd8c090132301204ed0d511b2223c467881311ae229457c8b45168202660fe955110924c8a04bcc5f17b6206c7c3408f97be2c8c5dd8c7c80fb00546df8737006e00940a183bb244a014ca77807d0d5e2ddc5c190f915e501f65c58afb21f22eda025c7370661005600a804b008100aea709214802b041c551808f01261c5439d88cf20a600ac0838015011e2a8c04987150e76236c41d8097263614cc087807d18aa526c1aa8d3f02ce45942d381972432069204bc107028a024a047c08f0127000c53e408f8e6e039400a402ba55e1b1c18d8f1b0b4e24bc0f592d0802703640094015802a1cdc01b91ef0e7e233c829810714fa2a8c957800306b60d543638a670276032200ac03723de1cdc39f88db1076233c8298331020e19ec53e92cb1546000c85f905722ae0e3404d849b051231b406c86b32b4200ac2b480150da100a61b3835520960cfc169812f221600a2042c00705b5020e1e2803680e71c3c35580d720da479484087810df2085a038c66f00f101be32186410ebe36c2035c715167256449834049a5a240540f5920505aa012496292ed06c2470436381471e99012686a88d1112a4b440ed94b70d562b12001c2f1020e1acc037806b25a2000c0cf8cfd00924bac03b4049a58a08d4ad8804923d901be178819f00064b5c65282cb05e2041c38d8ba52c965944691836b0442279439d406b80060bc40cf810700d604dc691406b80060bc40cf8ba52ca20044652400380060db4178819f020e1c6c39d91c12936234446d86c7107601ac1c691a125ae0d7483c8b6e80d7207c0358b01056a2c545b7836b0442146c8268b3480d70a2424d867b288205d406c86d1005722ec015400386da0bc4083800300d60ab4359876b23821b1c374406b85e2000c1b6819f020e1c6c39d88db10760e348d080ed25ad000e0cf86330e361cdc39d88db107601ac87c92d11602398c001406b8e361cec46d883b119e204c46b88a506da4704366949b16ce0d74a20838d033200ec88e8bcb03fa574417e86f9059e0bec320406981b205d400940659a7a02d4a35406386aa5a7a030c70f0d5a2182016c5af0059016e003810680af0a1c06e802c800707f400140538a8a5ba2026ca670d522ba201fd1a50bad003639c88db1076236444781070cf6014c40d8be317ca2c1c006803f03f60132029c36d03fa4ac461b8b3b162d01362a3858b034250648fc85db22ce45dc35880dd005501160a1804d1a1e300468480451a162e840ef8e8111262274409882f0fe6014c675800718c207f46ae872712ae087c64f8d0507ea109c15682d70ada25ec2a983e918a5014e0a1804d0cee343a026cd0918021ab40228d0b23a62e82025c007020e1acc00395a1033d01163368d0f008a050c684876b0cde001c0838f01033d011633680450cce3422022cd0f008219bc0034043a6da2fba00ac63306da07f40758fe68003000400a403b800202fa01cc001220100be00087e0805b00043ce402b80021e9a014c0010151004e0009132800f00dc01592eb0052433c195802d0056170c009800705e21d5c3ad81430dbe1b949b18e5d1e7a09d4705802f061e44345b48f4701d200e42f0863f0716457a01cc001050e05f4074901f222e125c021402f80020cac0038013005600a40a1875b0eae433c19786df26c609d43728f3d1c161afc30586930c6600b4017853305e219944808705050a5d7c2b28045203e14c401d810b06164b047a392c30302086c8e280390fc501162f0917d0c7e231c5b4403b8bde14c43f6830b00420aaa014d0cf00560cbc014402f8e021cccbaf8564805b004c00382f48057004c00382f5219e0cbc0098ea88053050c33c40138052199c16a800700520bb4017832f009a1cc416a83a9030a207401580130b4215b4370936303e600b474f402f809a1cc416a83a9030a0c940569363002600ca016c00b0acd00ae026805a80530e8c3bd40279e2a006e0b680b52729004e026802922a207cc2d086c527e5001e016801300560e9471782d50036001cb4a916d05d9001e01583a505aa38bc0038013005a00bc0138056805f006c1d28e2f05aa3124026832a80370e940038e2f05aa006c11580c51b661dc4196401b800e0e9471782d50036009e0628db308225aaa00dc3a52bda006c01382d5082a1814784800b00a6509a016c02b074a38bc16a802d2c3a00ec28e8b9c805b00ac01686472b5d00b60158013023e441c1d28e2f05aa02e4017401380560b5400981cd05d9004e01683a51c5e0b54009803b0a3a1c2a01dc22b0186048a009c029003a0e9471782d5008a10541058329065a00ec0094045805a00a400383a51c5e0b546d9832d064e04cc0d3403b805a00a400e83a51c5e0b5420a8413041646dc19483ef065e005c63192d0800f00ec0038615008a08f42524007807648141d28e2f00c2006cb01804b1e5257b46a0822b000e486a025d60300360e94306860725725994a13403b874a38bc01d806300960182031c03b074a38bc16a804501661274032870b00c650f420b4065805a0074902861121fa07344b4867880c7007433392372432139435e954903fd011600e83a5082a104c72384c30bb100ee1d28e2f007602cc20a8413008a079416f404580160b54030804513ce46ea01dc3a51c5e00ec061837b277a) (ReplayFast.packedGroup 6 0xc0f581e5003e43544688895014200643a380210057233c829892f0b4e52941fe805c802b0b5400a402182960b5467d89cb0a0a2a7c00ac733002a04b4492401fa1aa234444a832b03b652dc0018a9d003e1d441aa802109523342010c00321aa234444a832b03b64ce430e85f505aa26dc0f281eb119e414c0358685199d007e86a801900061d1c56588d1196e2aea00cc0030d8a003422080188037007c01883ad076a014442d85628033103c16a90d511a2225400c914f296d0066008800309be000c00685a9081e0064010802b05aa00b400d82ec805b003420780190042000c86a88d1005600b42d4805b011600cc023807505aa1f34362859709a611fc6548dc30892047401e96eb0256057459b9143168d00f62bb8d070b8100b600c8003001a16a420780210056016c36289e30036165c36284848037000c0f581db001a43544688875112a0ee400d861f0c4605cc37b874f09ba2b42015c4df260a0b14013c08d0b4a05ac8a48c45220a5092010c00321aa234444a86c50b72076ca5b893a80330064850401da1aa236c41d916529b6491a00cc00301c2006200dc0911ad9006600683cd07b6000c2b6840f0022165c228801927ea0b4436d8597144a2034a6592e5044a056c94890b50dfe0314415832c803308cc31d4009a1aa233c82991c11fde4342001c02b0012186400c800321aa170c46c88db016a223c41d800d00ee107400d8b0917d22de45f681a10e2a16a41ca838f17de0a1c15c83710a86408c01689ba8037006400185c30c3202d4004873700362c2c01391428037006400185c321aa236c41d80b521e6296a00cc021003a006c98b80090e1a006402388af0d4a29aa00cc56d013a0b54010801d0056006c98b80090c321c3460f88af008e00640518bed01de2fba010c01d0056435446d883b262e200c00486ad016a008400c8303007a459ca11819700ea4a6201ec0a3172d00862b680b4803b01e402f801b262e225430c8c1f004200741dc97088043029405a401d9faa542200dcc730036027498b889500120b5400e82ed026a008437f803d0641007605a809f196e297a00dc02b18e602d435990d5119e414c98b8875003616a400e8043180a491c7f794a4808700ac30c801d008e019401ac5a527e602248508095153e0ee401a8a9c803b011c2d293f3016a2a3c5f78543011242841dc80428037001c04e40198b3e1dac0069329020e435416a88d1112a2d3454e80ef173e2ffcb2f8d008007006c30c800d000600642d48557003a4b446f781db039a01c401ec6ab007901c686a88d1112a02f4311403d8056186435186ad181a307c34d8bed0d8e491a001d0d511a22254038800316162be4057965f282649cc8028b46800701c40cf82d521aa233c82988d10c32000c0158009007a2c245889143294a03bc0cb85a719ba2c3a01ed0d511b620ec46b87f111a2200c44a86ad0152077ca098d8f1d02459c15a94230c3a11b412e821f007a034c03d85fd051a1fac10440a98d5a028c57b4071833e435446d883b11a200ac00480b900e21ab40bc83030b1e028c5cc4071833e02e4015800900e21d3c2c78bef01470d9c0514071805602e400690d511a2002438688af0d561a9435190d511b620ec054807117f102a60548bef17da44fc0598bf081531a8c05440b985aa003486a88d100561c3454e858f015e2fa407793eb17fe331489f8a9f0167480485040af80120632054d0d511b620ec038d24722ca1b1c1568ebc803700ac0048619016a3014547801b228500ae01580b500e2011c05480af1626164403c8c18815f00ac0388111008d02a602385890b16044403c8b0e80e31864015804100e200440244071801235ca015c02b0b3e3da2015c02b033e0b74a1e85f50022435446888950c324b440ed90150c3900ae015807080f316a4006402b898a166c0cf861925a2076c015873121aa234444a800d00f22c9c79f4071a1aa234444a856d25a2076c03886ad267202a454e8303228202b6337800c81534b440ed90d511a22254311933900121c341e288af006e19bc8a04071a1aa234400486192b7a29d40388d7b14bd01c66a994ee80131cdc00480c9272e49fa004c737280e00243a881db001a21ec038409f85aa2b2c0778c188013041c0cf8009013e2f62052cb4d001900660068557019600640f992d0814744f46b9949b032e1614acd40a18d564caa04fc2f1033e0276020859f0d26041a04ccc9b227e34f204bc5430bad023e6138a9d2dbe4e1203ec0e71a35016e0f293b680a7308404d405185ea10ec01b404b8ce22b62006c007001900963a887370896435446d883b11b2223c02385d5091a06040128057072900962d58a9e802b1c14227400d802a4b4402d8dbf0e6e00343178667004a00dc19882ba804b18bc7148ef70206103416b815925f9003604b80510096016c00a8dbf0c321cdc01b80250cce050c414871521aa014c00288db1076023c03e83350019023e39b8015004a36fc40d805100b6199c86a88db1076012c41480050286011c01b80530e2a025c30c8d7300fa0034357808e80a3014404bc01500b64b4439b80250cce35e410140518e2a00dc00a8dbf153a1514025805b0e6e0094333814324e620a404b800500a22fec5cf40518a8a435446c888f119e204c46b88a511a221d4469870d0782)))) (q (q (ReplayFast.packedGroup 6 0x1c01e80a6801f000c003800f008b0dfc020c6770079003e00180411dea1da401a80450ab2003c01181bb1fbe447c7f0404580061d343948fe7004a00747f095af1fbd001e001876921961574003404180061da4020855d05d10106001866d0081010e33680028083001c84280a7000e42141bf821100a500fe7a4821d1f7500f6001803d0e96551201ec2d7000e064400182d72a8a02143a181090cda132c68a40378ce6000a01ac677000500ce228848080630b2c0fe801f05fd00b60a9800280571074200402987f200da013c3fb006d00962138036804710ac01b402180b200da00ec42d006d006e21780368033150401b4017865e0f7a00ac355230100461399300801b1c446498c3d1a4635941ad836d0c11002e6b88c23230a3202004c3c3006d000e00b800d1b7e1cdca0380ad000600742e180191a7a1cfc00580210012006c3ac8453001a052c008809b03d607940158ca51a461414b288a9f002a319a010c0031599007601180030042007468d4023801a0024056800328f20332010c00d00121d1c4679053002200340058009015a026c0018d91151e33cc1b394a5191647042d382d50d8e081418d892e8037002400680110d7251ea006c0090162002c02e80190006002400886b32b4234f4023800d21aa236c41d800b013600d461a8cad1a350036001800b221e0044359801921aa2344004870d2b42011c80a88ae80171cdc0048b630ffe002400883fd0016166409f852f0655002e16e937d0013006c26f92d10036079401182d5040a00440049245010d00260018009003636fca7292d103ca008c16a820521aa2364447800d00224e54005809900fa175c2d391d1101a00843998925023e3e92010c00329ca000c97d8ad680171cdc00585e48037007400490d511b620ec04d80030042006c03b86d518362d5c5dd8cfc801315b400690d511b620ec008809b0006009c33a8009186a4e548b38d1a8013000c00685a90cea2b340048003001a16a433a804708b6435446c888f083a49249ca8d73012e007c012402780460044001800d0b5236fc69e8047272a009c50685cf00f9009e86a88d9111e000c00492fb06c242e4070817a804700840018092803b16cc008401b80060202008c0210036008c008801d1ae601e460f401b8022006c00e8585004e5624968402780f2004200dc00d002200742d492d11d120ddc0b9801d0022006c968860b004e169cafa8cd929c61c4c6f787392586233c1b08782804f007400d80110b524b44744860b183e05cc011800301361c3408390d511a63364a718ea71bde471c22c80c302924b0ca14830d116a32642ab94e48047007400d80032491004600d8011003a009c014804700064d7a008c01d004e006c5b8800321aa00a446d883b183e026c00880311afe000c0114029a27e0032013c01d0036026c001802724921de4013817329de000c73e80290b1e004402280a3199900a600180111686028c59a4027808e000c0b98027249253ba013cb71183e435446d883b000635fc0088031004743cc01e401d80062ba426f801b015600740018b67002253940bb8d7306ba346a00ec0ab151e00340018d1b248e1b24011401b8036029400d92eb0d4615b43a390d511b620ec468802700061c3400e8197221e023c457858d1982450c67e401d803615b497586a30e8e435446880270b3e000c386910f115e26bc2d380031982526c00e92952dbd009e00d859f0c06552200dc107005a1ad400d40238cde364200dc00d0046006c016800301362a4435f8003004e02ac6924027a1aa236c41d88cf20a6234440f814b248e31aca5291650936172c63681a3055a0acc13c82210051008e00d802d151e435446d883b004e008c94d8046804f000c02a82ad1a71008e001871502ee22dc68d401b805a000c083801b1b262a3c68d835502ce491c0bb80410d9253bc6c88c75008d006e016801b021e046c2d4813d1461006e01686bf03ca041c020859927ea07ac40682d528f6000c39b80470036008c16895d707524d6c2d38733007e158c65c91b3216a065c06284a70dce4ebc86b8c86804707948ac80272399006e023802d03ca041c020859927ea07ac40682d50e6e3cec663803300365784aeb85a7007e065c0118043018a32e400187371546424403640438b324fd487b8c7f0946158c0284041800614cc0b990bd1a7900b600695490006435446888cf103e22ac82980410086168c2d4910f032600b46c98c35151e040468d404380824354468954900061c34023910f115d0106001804c807b32b461a403199c61aa45fa402d80061c3460f88af0b12490c0b48cfc804319d4006401f8b4e23f200ec76b06aa007435180a28007000c00cc0670019000e0018019020e0104788819e80334354467905311a2225446980030e1a0cac0ed94b7003e008454e80190d56137c02388b51c7a0d740358b6080330084001801909be2b2a00cc021153a006400f8b5306ba1c5486a88db1076186487991c3009232ea010c01f001a107419590d511a222540ed8019014200b40188021145900c600c832b21aa234444a81db01422a6a016c32b21aa234444a81db0142000c26f8019157d00861ae88db1076236444785430342358c811838f072a12340c08056803f435446888950656076c00f80a1296e0064562832b03b6) (q (ReplayFast.packedGroup 5 0xe34017838e80ab042c002803907ea1d0201dc1fd000a00e438e88190f02229447c96d91e360fd42d3800b0996149a015c71d118a2054ae84013800a00e41b686cd0d9e1c7425c86fb002607f4ae882ff1256206440b85a702ea229441a96d9071a0fd41cf84fb0076149c892802b0081004e37d836d0e3a004c02a8300802700d425c80050072042c00985a70a560102009d0c7291205c400940558f02205c47c88350eca0e3c034838c800b01540024059803e00fa013c01b004d0096012801b00b100968078025202501660dd90108067165c019401d803e00f401f801d014e401a00ec01f007a0dfc02c801d2025016684180832c95000e0a7800280af154c00140558e86000a029c7670005012600180450ece19cc64286ad0d5601245f04051800e2d72025c00715f90126b4c8c7a808b001c5924027804e003c022801f009601240018045003e026c0268fc5043a086c7a98f811cc603ec3388025201d012e0078045003e170c02382ad0096026c0268dad00ba014454e8a7706aa41b439080152192521c351867d159e0884363966715a1014600186770031013600f80a68097003c022801f0093000c002874b014e404a022c003003e011201cc0030e960012013c035003e00f401f802718ca2a3c04d8003000a29ec01c874b202500e6550801d004a401c807911f1ea6087410c80151f02195457040278006010400f803f007a154c04d80a7202600740129007201e447c7a9821d04323f147c086551cfd000601c8027000101060428004800f001c279800b800a00d40424007806e001c2c880470046353c2c2801f00061da454e800520e22ef4042800b0095001e00380371599007ea9d8002802f000c3398bc0800f000c00f8acb000e005c011c6010005007e0018767153a0684387835d2a7601040248677007a420c992929d071e1aac41a881714ee000c54e81a106ba431c011866d003e35545da8d5d1975012600180412a761d9c54e81a10e1e32043ba86ab0f92353a020ca9d03420d740208bbd0092308a020c0032a762a740d0870f06ba19dc020803d0eea018c62740499c5a5502020c619153a1ab46ba8d5317c2007c8634023953a068438787750d561a942cb8d56800b000ca9d80030cee000c336803f0082008c020803f009a3f84024802d000a084c88f8052809b00fc02081bb1fc90126ad7802380463f7a002c003008a001201fc03d06fd00160018041006a026c0248005053200fc3368e628093026c02081f5271e30840018041018a030405b86730cda3ffc7448fe5082a06ec7f0402380463f92020c0032a76029c007c0410005001e0018677001e) (ReplayFast.packedGroup 4 0x40fe836d255e314447a86f911ed00162fb84448007000402180050d7a1afc0018bd3001a002c6be4003800a010c00080350d7e1af4020803d007e004400183e900ae315c08a8027201100169758001000a010c573800f006a0046020803d005a315c023809b154a0184534400f95ce003c0098ae1009e0dfc62b803500162a94023803900a61c8404d805d159e0d5400c808300e645cc493900915862bb400880328027002c0298721006a00f462b875d20b656842c2811501362a94561937300e5002e016800a800b00040218a7e800300d400f8001007200f401f80a70049000631980350d8e1b24000801f15024c9c02986b30d321a7437487072e021acc029800525021ba4a148414800f001c59840018d92000401a8037008200f404d82f1014e00b454e8aa3154e01740418d510d5600c454d40018d9e004c04d836d0e3a54c419a81fd056a20d43f788171146574417e82cd059e05fc824806f03ba00d401080290001004e0098355006a00f402e4013806e1b1c3648013013600d401e805d006a00f402081fd00720db431980150596281415682ff102a169c40f83b3044200ac61f81030d66499c34d402b80a61afc37440138136004c0fe836d00760bf4005870f0bee00ac16781fd06da1b34367871d09e6015432088a71076))) (q (ReplayFast.packedGroup 3 0x9c01b86bd004a00b4005802b000e00160008004801300f400f8013003600dc0048017001e00a400c85f70e4a00040f1912d243d002601e801f004e1c740008763001a23cc0088015005e225400494a88037004c01e801f014e00dc0108059013600c404180392012006c00e4031801a007c53e40138026007c01e8c570e2200dc5738a7f1586000c39086ab0b1a01741aa88ee8017002c028401d80160072017c00b009100b60058044802f002c00b402b8016012a014c00b0fbd009e0059082804b014c834402180160fa200cc00b176900560058c7a800f002c003401380162b3a008c00b1909003e0058b8c801b) (q (ReplayFast.packedGroup 2 0x1af40128037003e000c020803d003e29fc02e8a370e42430c0118ae08003001c020803d003e1af40058b870e3a000490f802511f24a3441d838f032e5ac402b8b20801700dc00f800d14fa1af401e801f0106029c2fb800d00021c7401e801f0ec6009447988f5122a2254451807f244e187a003c03d003e) (ReplayFast.packedGroup 1 0xd4000803d003e00dc021800301362a8c552805d000a29c2001c03d0099000602180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38716 : (runProg 6 (evenMask 217) (s38716,get4 s38716 0) p38716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h4 h12 h28 h63 h64 h74 h76 h84 h90 h94 h96 h104 h109 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R Z7763 u28 28),(R u1 Z4 1)⟩,⟨Z935,Z4567,Z935,Z935⟩,⟨(R Z1787 u3 3),(R Z5237 u96 96),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z2521 57),(R Z6977 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z287,Z3753,Z287,Z287⟩,⟨Z1129,(R (R Z4809 u12 12) u76 76),Z1129,Z1129⟩,⟨(R Z1974 u104 104),Z5464,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2735,(R Z7197 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R Z436 u74 74),Z3947,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1364 u28 28),(R Z4915 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2209,(R Z5604 u96 96),Z2209,Z2209⟩,⟨(R u121 Z2956 121),(R Z7418 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4182 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5063 u84 84),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R u109 Z2346 109) u125 125),Z5777,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3339,(R Z7600 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7808 u104 104),(R u65 Z25 65)⟩,⟨Z1023,(R (R (R Z4733 u12 12) u76 76) u84 84),Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z5266,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2585,Z7016,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z309 7),Z3786,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5512 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2771 u125 125),Z7258,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4003 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,Z4954,Z1387,Z1387⟩,⟨Z2233,(R Z5636 u96 96),Z2233,Z2233⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7457,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z774,(R Z4319 u96 96),Z774,Z774⟩,⟨(R u1 Z1675 1),(R (R Z5117 u84 84) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2391 126),Z6073,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3385,(R Z7655 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R Z7836 u104 104),(R u1 Z41 1)⟩,⟨Z1072,(R (R (R Z4754 u12 12) u76 76) u84 84),Z1072,Z1072⟩,⟨(R Z1893 u45 45),Z5301,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z2637 u52 52),(R (R Z7097 u28 28) u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z3830,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u56 56),(R (R Z4853 u12 12) u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2099 57),Z5536,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z2815 126),Z7313,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z637,(R (R Z4044 u12 12) u76 76),Z637,Z637⟩,⟨(R Z1472 u61 61),(R Z4984 u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2253,Z5674,Z2253,Z2253⟩,⟨(R u116 Z3105 116),Z7508,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z823 1),Z4407,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z5151 u84 84),Z1723,Z1723⟩,⟨(R Z2452 u127 127),(R Z6892 u74 74),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3443,(R Z7693 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3671,(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1101,(R (R Z4774 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1931,(R Z5433 u96 96),Z1931,Z1931⟩,⟨Z2658,(R (R Z7153 u74 74) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3873,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z4884 u12 12) u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2162,Z5570,Z2162,Z2162⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7364,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z687,Z4114,Z687,Z687⟩,⟨Z1553,Z5017,Z1553,Z1553⟩,⟨(R Z2290 u76 76),Z5734,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7563,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z887,Z4475,Z887,Z887⟩,⟨Z1755,Z5212,Z1755,Z1755⟩,⟨Z2487,Z6929,Z2487,Z2487⟩,⟨Z3495,(R Z7734 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,Z7772,(R u1 Z12 1)⟩,⟨(R Z943 u3 3),Z4650,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1796,(R Z5242 u96 96),Z1796,Z1796⟩,⟨(R u121 Z2541 121),Z6986,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z3758,Z291,Z291⟩,⟨(R u7 Z1139 7),(R (R Z4815 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),Z5474,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2744 u61 61),Z7218,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R (R Z3979 u12 12) u76 76) u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1372,Z4923,Z1372,Z1372⟩,⟨Z2217,(R Z5611 u96 96),Z2217,Z2217⟩,⟨(R u121 Z2963 121),Z7427,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4203 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1609,(R (R Z5089 u84 84) u96 96),Z1609,Z1609⟩,⟨(R u62 Z2362 62),Z5803,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3353,Z7608,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,Z7814,(R u65 Z29 65)⟩,⟨Z1047,(R (R (R Z4738 u12 12) u76 76) u96 96),Z1047,Z1047⟩,⟨Z1829,Z5272,Z1829,Z1829⟩,⟨Z2596,Z7026,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3801,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2031,(R Z5517 u96 96),Z2031,Z2031⟩,⟨(R u62 Z2781 62),Z7268,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z545,(R (R Z4014 u12 12) u76 76),Z545,Z545⟩,⟨Z1391,Z4961,Z1391,Z1391⟩,⟨Z2237,(R Z5645 u96 96),Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z7464,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z782,Z4335,Z782,Z782⟩,⟨(R u65 Z1694 65),(R (R Z5125 u84 84) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2406,(R (R Z6549 u28 28) u104 104),Z2406,Z2406⟩,⟨Z3412,Z7667,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R (R (R Z4758 u12 12) u76 76) u84 84),Z1076,Z1076⟩,⟨(R u109 Z1899 109),(R Z5418 u96 96),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u116 Z2643 116),(R Z7121 u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨Z1235,(R (R Z4859 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u121 Z2119 121),Z5542,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 Z2836 63),Z7325,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z646,Z4075,Z646,Z646⟩,⟨Z1490,(R Z4989 u96 96),Z1490,Z1490⟩,⟨(R Z2264 u12 12),Z5691,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3116,(R Z7522 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u65 Z843 65),(R Z4427 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1734,(R Z5163 u84 84),Z1734,Z1734⟩,⟨Z2459,(R (R Z6896 u74 74) u104 104),Z2459,Z2459⟩,⟨Z3449,Z7705,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R (R Z4779 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1939,(R Z5438 u96 96),Z1939,Z1939⟩,⟨(R u116 Z2694 116),(R (R Z7158 u74 74) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3877,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z4890 u12 12) u76 76),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),(R Z5587 u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7377,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4136 u84 84),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1558,Z5037,Z1558,Z1558⟩,⟨(R Z2294 u76 76),Z5741,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3302 126),Z7581,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 Z899 90),Z4494,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1759,(R Z5222 u96 96),Z1759,Z1759⟩,⟨(R Z2501 u104 104),Z6955,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3503,(R Z7741 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,Z7778,(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z4658,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1808,Z5248,Z1808,Z1808⟩,⟨(R u121 Z2548 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z295,Z3763,Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R Z4820 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5492,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2757,(R Z7238 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z512,(R (R Z3990 u12 12) u76 76),Z512,Z512⟩,⟨Z1376,Z4927,Z1376,Z1376⟩,⟨Z2222,(R Z5618 u96 96),Z2222,Z2222⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7439 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4215,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1630 u64 64),(R Z5100 u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u62 Z2368 62),Z5838,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3372,Z7615,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7823 u104 104),(R u65 Z33 65)⟩,⟨Z1054,(R (R Z4742 u12 12) u76 76),Z1054,Z1054⟩,⟨(R Z1839 u52 52),Z5280,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2611 u122 122),(R (R Z7048 u74 74) u104 104),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3808,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,(R (R Z4842 u12 12) u76 76),Z1184,Z1184⟩,⟨Z2052,Z5523,Z2052,Z2052⟩,⟨(R Z2795 u56 56),(R Z7278 u104 104),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4027 u12 12) u76 76),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z4969,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2241,Z5656,Z2241,Z2241⟩,⟨(R u121 Z3059 121),(R Z7479 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4371 u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1701 65),(R Z5132 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2411 63),(R Z6884 u74 74),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3418,Z7674,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R (R (R Z4763 u12 12) u76 76) u84 84),Z1080,Z1080⟩,⟨(R u109 Z1905 109),Z5422,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u116 Z2647 116),(R (R Z7130 u28 28) u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3859,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1253 57),(R (R Z4864 u12 12) u76 76),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5547,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R Z2848 u56 56),Z7335,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z656,Z4084,Z656,Z656⟩,⟨(R (R Z1498 u94 94) u125 125),Z4996,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2273,Z5710,Z2273,Z2273⟩,⟨(R u62 Z3192 62),Z7532,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4435 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5176 u84 84),Z1743,Z1743⟩,⟨Z2469,Z6905,Z2469,Z2469⟩,⟨Z3456,(R Z7713 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3696,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1115,(R (R (R Z4800 u12 12) u76 76) u96 96),Z1115,Z1115⟩,⟨Z1948,Z5444,Z1948,Z1948⟩,⟨(R u116 Z2700 116),Z7173,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z4899 u12 12) u76 76),Z1341,Z1341⟩,⟨(R (R Z2188 u74 74) u122 122),(R Z5593 u96 96),(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u57 Z2939 57),Z7384,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4150 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u63 Z1563 63),Z5043,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u109 Z2330 109),Z5755,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3319,(R Z7589 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u90 Z910 90),Z4506,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1763,Z5226,Z1763,Z1763⟩,⟨(R Z2505 u104 104),Z6965,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3512,(R (R Z7749 u28 28) u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,Z7793,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4679,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z5261,Z1816,Z1816⟩,⟨Z2560,Z7009,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z302 7),Z3780,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z4826 u12 12) u76 76) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z5504,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2766 u125 125),(R Z7248 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z3996 u12 12) u76 76),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1381,Z4933,Z1381,Z1381⟩,⟨Z2226,(R Z5623 u96 96),Z2226,Z2226⟩,⟨(R u57 Z3021 57),(R Z7449 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z761,Z4234,Z761,Z761⟩,⟨(R u1 Z1663 1),(R Z5105 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5848,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3378,Z7629,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3618,Z7829,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1062,(R (R Z4747 u12 12) u76 76),Z1062,Z1062⟩,⟨(R u116 Z1858 116),Z5294,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2632,(R (R Z7077 u74 74) u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z3821,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1199,(R (R Z4847 u12 12) u76 76),Z1199,Z1199⟩,⟨Z2083,Z5530,Z2083,Z2083⟩,⟨(R u126 Z2807 126),Z7289,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4035 u12 12) u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1464,(R Z4979 u96 96),Z1464,Z1464⟩,⟨Z2245,Z5666,Z2245,Z2245⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7491 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4387,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1712,(R Z5142 u84 84),Z1712,Z1712⟩,⟨(R u109 Z2428 109),(R Z6888 u74 74),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3427,Z7684,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3665,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1090,(R (R Z4770 u12 12) u76 76),Z1090,Z1090⟩,⟨Z1920,Z5427,Z1920,Z1920⟩,⟨Z2652,(R Z7141 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3863,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z4871 u12 12) u76 76),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2147,Z5557,Z2147,Z2147⟩,⟨Z2863,Z7342,Z2863,Z2863⟩⟩,⟨⟨Z666,Z4095,Z666,Z666⟩,⟨(R u62 Z1510 62),Z5007,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2280,Z5715,Z2280,Z2280⟩,⟨(R u126 Z3202 126),Z7548,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z859,(R Z4450 u96 96),Z859,Z859⟩,⟨Z1750,Z5208,Z1750,Z1750⟩,⟨(R Z2479 u64 64),Z6920,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,(R Z7723 u104 104),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z268,Z3716,Z268,Z268⟩,⟨(R Z1124 u94 94),(R (R Z4804 u12 12) u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1960,Z5452,Z1960,Z1960⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7181,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z3886,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,(R (R Z4908 u84 84) u96 96),Z1359,Z1359⟩,⟨Z2198,(R Z5599 u96 96),Z2198,Z2198⟩,⟨(R u57 Z2946 57),Z7411,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4167 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R Z5059 u84 84),Z1590,Z1590⟩,⟨(R u109 Z2339 109),Z5770,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3323,(R Z7593 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z922,Z4531,Z922,Z922⟩,⟨Z1768,Z5231,Z1768,Z1768⟩,⟨(R u57 Z2512 57),Z6973,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7758 u28 28),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R Z7765 u28 28),(R u1 Z5 1)⟩,⟨(R Z938 u3 3),Z4575,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z1788 u3 3),(R Z5238 u96 96),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z2524 57),Z6978,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z288,Z3754,Z288,Z288⟩,⟨(R u7 Z1132 7),(R (R Z4811 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1975,Z5466,Z1975,Z1975⟩,⟨(R Z2740 u61 61),Z7208,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z3974 u12 12) u76 76),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R Z1366 u28 28),(R Z4916 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2210,(R Z5606 u96 96),Z2210,Z2210⟩,⟨(R u121 Z2957 121),Z7420,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4183 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5066 u84 84),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5779,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3341,Z7601,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨Z1032,(R (R Z4734 u12 12) u76 76),Z1032,Z1032⟩,⟨Z1823,Z5268,Z1823,Z1823⟩,⟨(R Z2586 u52 52),(R Z7017 u104 104),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),(R Z5514 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2772,Z7261,Z2772,Z2772⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4004 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1388,Z4955,Z1388,Z1388⟩,⟨Z2234,(R Z5638 u96 96),Z2234,Z2234⟩,⟨(R u57 Z3032 57),Z7458,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z778,Z4322,Z778,Z778⟩,⟨Z1680,(R (R Z5120 u84 84) u96 96),Z1680,Z1680⟩,⟨(R u126 Z2393 126),(R (R Z6149 u74 74) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3386,Z7657,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z7843 u104 104),(R u1 Z42 1)⟩,⟨Z1073,(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),Z1073,Z1073⟩,⟨Z1894,Z5303,Z1894,Z1894⟩,⟨(R Z2638 u52 52),(R Z7100 u74 74),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z331 71),Z3833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1212 120),(R (R Z4854 u12 12) u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2112 121),Z5537,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),Z7320,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u109 Z638 109),Z4055,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1484,(R Z4985 u96 96),Z1484,Z1484⟩,⟨Z2254,Z5678,Z2254,Z2254⟩,⟨(R u116 Z3106 116),(R Z7512 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z825 1),Z4415,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1724,(R Z5155 u84 84),Z1724,Z1724⟩,⟨Z2454,(R Z6893 u74 74),Z2454,Z2454⟩,⟨Z3445,Z7698,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z194,Z3672,Z194,Z194⟩,⟨Z1102,(R (R Z4775 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1935,(R Z5434 u96 96),Z1935,Z1935⟩,⟨Z2659,(R Z7154 u74 74),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z3874,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1279 121),(R (R Z4885 u12 12) u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2164,Z5573,Z2164,Z2164⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7369,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z693,Z4115,Z693,Z693⟩,⟨Z1554,Z5019,Z1554,Z1554⟩,⟨(R Z2291 u76 76),Z5736,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7568 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z888 u26 26),Z4478,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1756,Z5215,Z1756,Z1756⟩,⟨Z2490,Z6939,Z2490,Z2490⟩,⟨Z3498,(R Z7735 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,Z7775,(R u1 Z13 1)⟩,⟨Z958,Z4651,Z958,Z958⟩,⟨Z1799,(R Z5243 u96 96),Z1799,Z1799⟩,⟨(R u121 Z2542 121),(R Z6987 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z292,Z3759,Z292,Z292⟩,⟨(R u7 Z1141 7),(R (R Z4816 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5488,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2745 u61 61),Z7220,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z493,(R (R (R Z3980 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1373,(R Z4924 u96 96),Z1373,Z1373⟩,⟨Z2219,(R Z5612 u96 96),Z2219,Z2219⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7428,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z742 71),Z4206,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,(R Z5091 u84 84),Z1614,Z1614⟩,⟨(R u62 Z2364 62),Z5805,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3355,Z7612,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,(R Z7818 u104 104),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z4739 u12 12) u76 76),Z1049,Z1049⟩,⟨(R u4 Z1831 4),Z5273,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u116 Z2598 116),Z7031,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3803,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,(R (R Z4838 u12 12) u76 76),Z1177,Z1177⟩,⟨Z2035,(R Z5519 u96 96),Z2035,Z2035⟩,⟨(R u62 Z2789 62),Z7272,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z599,(R (R Z4022 u12 12) u76 76),Z599,Z599⟩,⟨Z1392,(R Z4966 u96 96),Z1392,Z1392⟩,⟨Z2238,(R Z5648 u96 96),Z2238,Z2238⟩,⟨(R u121 Z3047 121),(R Z7469 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z783 u12 12),Z4342,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5127 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2407 63),Z6577,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3413,(R Z7668 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,(R (R (R Z4759 u12 12) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1900,Z5419,Z1900,Z1900⟩,⟨(R u116 Z2644 116),(R (R Z7123 u74 74) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z3840,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u57 Z1248 57),(R (R Z4861 u12 12) u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5544,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 Z2840 63),Z7329,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z652,Z4079,Z652,Z652⟩,⟨(R (R Z1495 u94 94) u125 125),Z4991,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2269,Z5700,Z2269,Z2269⟩,⟨(R u116 Z3117 116),(R Z7524 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4428 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1735,(R Z5172 u84 84),Z1735,Z1735⟩,⟨Z2461,(R Z6897 u74 74),Z2461,Z2461⟩,⟨Z3451,(R Z7707 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1109,(R (R Z4780 u12 12) u76 76),Z1109,Z1109⟩,⟨Z1940,(R Z5439 u96 96),Z1940,Z1940⟩,⟨(R u116 Z2695 116),(R (R Z7163 u74 74) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3878,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z4892 u12 12) u76 76),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5588 u96 96),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u57 Z2933 57),(R Z7378 u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4142 u84 84),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1559,Z5038,Z1559,Z1559⟩,⟨(R u109 Z2323 109),Z5743,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7584,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u90 Z907 90),Z4498,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1760,Z5223,Z1760,Z1760⟩,⟨(R Z2502 u104 104),Z6959,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3505,(R (R Z7743 u28 28) u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R Z7787 u104 104),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z4659,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1813,Z5251,Z1813,Z1813⟩,⟨(R u121 Z2550 121),Z7002,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z296,Z3775,Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z4821 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z5494,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2758,Z7239,Z2758,Z2758⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z3991 u12 12) u76 76),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1377,Z4930,Z1377,Z1377⟩,⟨Z2223,(R Z5619 u96 96),Z2223,Z2223⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z749 71),Z4226,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5102 u84 84) u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5839,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3373,(R Z7623 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7824 u104 104),(R u65 Z34 65)⟩,⟨Z1056,(R (R Z4744 u12 12) u76 76),Z1056,Z1056⟩,⟨Z1846,Z5281,Z1846,Z1846⟩,⟨Z2613,(R Z7049 u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z3809,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R (R Z4843 u12 12) u76 76),Z1187,Z1187⟩,⟨(R Z2053 u56 56),Z5525,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7283 u104 104),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4030 u12 12) u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1447,Z4972,Z1447,Z1447⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨(R u121 Z3060 121),(R Z7482 u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4379,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1703 65),(R Z5136 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2418 63),(R Z6885 u74 74),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3422,(R Z7678 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R (R Z4764 u12 12) u76 76) u84 84),Z1082,Z1082⟩,⟨(R u109 Z1908 109),Z5424,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u116 Z2648 116),(R (R (R Z7132 u28 28) u74 74) u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z3860,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u57 Z1254 57),(R (R Z4866 u12 12) u76 76),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5549,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u120 Z2852 120),(R Z7338 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z657,Z4086,Z657,Z657⟩,⟨(R Z1499 u125 125),Z5002,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2274,Z5711,Z2274,Z2274⟩,⟨(R u62 Z3193 62),(R Z7534 u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4442 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,(R Z5178 u84 84),Z1744,Z1744⟩,⟨Z2472,Z6910,Z2472,Z2472⟩,⟨Z3458,Z7714,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3707,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R (R Z4801 u12 12) u76 76),Z1118,Z1118⟩,⟨Z1949,Z5445,Z1949,Z1949⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7176,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u1 Z401 1),Z3882,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1352,(R Z4904 u84 84),Z1352,Z1352⟩,⟨Z2189,(R Z5594 u96 96),Z2189,Z2189⟩,⟨(R u57 Z2940 57),Z7396,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4151 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1564,Z5047,Z1564,Z1564⟩,⟨(R u109 Z2332 109),Z5759,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3320,(R Z7590 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z913 u84 84),Z4516,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1764,Z5228,Z1764,Z1764⟩,⟨(R Z2506 u104 104),(R Z6966 u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3515,(R Z7750 u28 28),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7798 u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4687,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,Z5262,Z1817,Z1817⟩,⟨(R Z2581 u52 52),Z7010,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3782,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),(R Z5509 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2767 u125 125),(R Z7250 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z3998 u12 12) u76 76) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1384,Z4935,Z1384,Z1384⟩,⟨Z2228,(R Z5632 u96 96),Z2228,Z2228⟩,⟨(R u57 Z3022 57),Z7454,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z762,Z4239,Z762,Z762⟩,⟨(R u1 Z1666 1),(R Z5108 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2386 126),Z5853,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3380,Z7636,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3619,Z7831,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1064,(R (R Z4749 u12 12) u76 76),Z1064,Z1064⟩,⟨(R (R Z1866 u68 68) u104 104),Z5296,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2633,(R Z7078 u74 74),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z327 71),Z3823,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1203,(R (R Z4849 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z5532,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7295,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z631,(R (R Z4036 u12 12) u76 76),Z631,Z631⟩,⟨(R Z1469 u61 61),(R Z4980 u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2247,Z5667,Z2247,Z2247⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7494,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z811,Z4394,Z811,Z811⟩,⟨Z1713,(R Z5143 u84 84),Z1713,Z1713⟩,⟨(R u109 Z2429 109),(R Z6889 u74 74),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3428,(R Z7688 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3666,(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1097,(R (R (R Z4771 u12 12) u76 76) u96 96),Z1097,Z1097⟩,⟨Z1924,Z5429,Z1924,Z1924⟩,⟨Z2655,(R Z7145 u74 74),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),Z3864,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z4872 u12 12) u76 76),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2151,Z5566,Z2151,Z2151⟩,⟨Z2864,Z7346,Z2864,Z2864⟩⟩,⟨⟨Z667,Z4096,Z667,Z667⟩,⟨(R u62 Z1515 62),Z5014,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2282,Z5718,Z2282,Z2282⟩,⟨(R u126 Z3207 126),(R Z7557 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,(R Z4455 u96 96),Z864,Z864⟩,⟨Z1751,(R Z5209 u96 96),Z1751,Z1751⟩,⟨(R Z2480 u64 64),Z6923,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z269,Z3722,Z269,Z269⟩,⟨(R Z1126 u94 94),(R (R Z4806 u12 12) u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5454,Z1968,Z1968⟩,⟨Z2719,(R Z7192 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3895 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z4910 u84 84),Z1361,Z1361⟩,⟨Z2200,(R Z5601 u96 96),Z2200,Z2200⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4172 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R (R Z5060 u84 84) u96 96),Z1591,Z1591⟩,⟨(R (R u109 Z2342 109) u125 125),Z5772,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3326,(R Z7594 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z924,Z4539,Z924,Z924⟩,⟨Z1770,Z5233,Z1770,Z1770⟩,⟨(R u57 Z2515 57),Z6974,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3522,(R (R Z7759 u28 28) u104 104),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,Z7769,(R u1 Z6 1)⟩,⟨(R Z940 u3 3),Z4594,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R Z1790 u3 3),(R Z5240 u96 96),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2535 121),Z6984,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3756,Z289,Z289⟩,⟨(R u7 Z1135 7),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u104 104),Z5467,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2741 u61 61),(R Z7210 u104 104),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z3975 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1369,(R Z4919 u84 84),Z1369,Z1369⟩,⟨Z2212,(R Z5608 u96 96),Z2212,Z2212⟩,⟨(R u121 Z2961 121),Z7422,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4195,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5071 u84 84),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2348,Z5784,Z2348,Z2348⟩,⟨Z3351,Z7605,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7811 u104 104),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z4736 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u4 Z1825 4),Z5270,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u116 Z2589 116),Z7018,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),(R Z5515 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2777 62),Z7265,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4006 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1389,Z4956,Z1389,Z1389⟩,⟨Z2235,(R Z5639 u96 96),Z2235,Z2235⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z779 u12 12),Z4327,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1689 65),(R (R Z5121 u84 84) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),(R Z6409 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7659,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7845 u104 104),(R u1 Z44 1)⟩,⟨Z1074,(R (R (R Z4756 u12 12) u76 76) u84 84),Z1074,Z1074⟩,⟨(R Z1895 u45 45),Z5305,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u116 Z2640 116),(R (R Z7102 u74 74) u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3835,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R (R Z4855 u12 12) u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5538,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u126 Z2818 126),(R Z7322 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u109 Z641 109),Z4067,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1485,(R Z4986 u96 96),Z1485,Z1485⟩,⟨Z2256,Z5688,Z2256,Z2256⟩,⟨Z3107,Z7515,Z3107,Z3107⟩⟩,⟨⟨(R u1 Z827 1),(R Z4422 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1726,(R Z5158 u84 84),Z1726,Z1726⟩,⟨Z2455,(R Z6894 u74 74),Z2455,Z2455⟩,⟨Z3446,(R Z7700 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R (R Z4777 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1936,(R Z5436 u96 96),Z1936,Z1936⟩,⟨Z2665,(R Z7155 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z3875,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u121 Z1280 121),(R (R Z4887 u12 12) u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2167,Z5579,Z2167,Z2167⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7370,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4131 u84 84),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1555,Z5024,Z1555,Z1555⟩,⟨(R Z2292 u76 76),Z5738,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7571,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z895 90),Z4486,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1757,Z5217,Z1757,Z1757⟩,⟨Z2493,(R Z6941 u104 104),Z2493,Z2493⟩,⟨Z3500,(R (R Z7736 u28 28) u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7776,(R u1 Z14 1)⟩,⟨(R Z964 u84 84),Z4652,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1802,(R Z5245 u96 96),Z1802,Z1802⟩,⟨(R u121 Z2544 121),Z6988,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z293,Z3760,Z293,Z293⟩,⟨(R u7 Z1143 7),(R (R Z4817 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5489,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2748,(R Z7222 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z505,(R (R Z3982 u12 12) u76 76),Z505,Z505⟩,⟨Z1374,Z4925,Z1374,Z1374⟩,⟨Z2220,(R Z5613 u96 96),Z2220,Z2220⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7429 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z745 71),Z4207,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5092 u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2365 62),Z5807,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3357,(R Z7613 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3611,Z7820,(R u65 Z31 65)⟩,⟨Z1051,(R (R Z4740 u12 12) u76 76),Z1051,Z1051⟩,⟨(R u4 Z1833 4),Z5275,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u116 Z2599 116),Z7033,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3805,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z4839 u12 12) u76 76),Z1182,Z1182⟩,⟨Z2041,Z5521,Z2041,Z2041⟩,⟨(R u62 Z2790 62),(R Z7273 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z620,(R (R Z4023 u12 12) u76 76),Z620,Z620⟩,⟨Z1393,Z4967,Z1393,Z1393⟩,⟨Z2239,Z5653,Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z7470,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z799,Z4343,Z799,Z799⟩,⟨(R u65 Z1698 65),(R Z5128 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2408,(R Z6581 u104 104),Z2408,Z2408⟩,⟨Z3415,Z7669,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R (R (R Z4761 u12 12) u76 76) u84 84),Z1078,Z1078⟩,⟨(R u109 Z1902 109),Z5420,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 Z2645 116),(R Z7124 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3854,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R (R Z4862 u12 12) u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z5545,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 Z2842 63),(R Z7333 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z653,Z4080,Z653,Z653⟩,⟨(R (R Z1496 u94 94) u125 125),Z4992,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2270,Z5703,Z2270,Z2270⟩,⟨(R Z3120 u122 122),(R (R Z7526 u28 28) u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4431 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R Z5173 u84 84),Z1739,Z1739⟩,⟨Z2463,(R Z6898 u74 74),Z2463,Z2463⟩,⟨Z3452,Z7708,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z4782 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1942,(R Z5441 u96 96),Z1942,Z1942⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7164 u74 74) u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u1 Z395 1),Z3879,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z4894 u12 12) u76 76),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u74 74) u122 122),(R Z5589 u96 96),(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u57 Z2935 57),Z7379,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z705,(R Z4146 u84 84),Z705,Z705⟩,⟨(R u63 Z1560 63),Z5040,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u109 Z2325 109),Z5748,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7587,Z3317,Z3317⟩⟩,⟨⟨(R u90 Z908 90),Z4499,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1761,Z5224,Z1761,Z1761⟩,⟨Z2503,(R Z6961 u28 28),Z2503,Z2503⟩,⟨Z3506,(R Z7744 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3574,(R Z7788 u104 104),(R (R u1 Z18 1) u3 3)⟩,⟨Z969,Z4666,Z969,Z969⟩,⟨Z1814,Z5258,Z1814,Z1814⟩,⟨(R u121 Z2551 121),Z7003,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z297,Z3776,Z297,Z297⟩,⟨(R u7 Z1149 7),(R (R Z4822 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z5497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2761,Z7241,Z2761,Z2761⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z3994 u12 12) u76 76),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1378,Z4931,Z1378,Z1378⟩,⟨Z2224,(R Z5620 u96 96),Z2224,Z2224⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7446 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z751 71),Z4227,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5103 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5841,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3375,(R Z7624 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7826 u104 104),Z35⟩,⟨Z1058,(R (R Z4745 u12 12) u76 76),Z1058,Z1058⟩,⟨(R u116 Z1847 116),Z5292,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2625,(R Z7062 u74 74),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z324 71),Z3817,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z4844 u12 12) u76 76),Z1193,Z1193⟩,⟨(R Z2054 u56 56),Z5526,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z2803 126),(R Z7284 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z626,(R (R Z4031 u12 12) u76 76),Z626,Z626⟩,⟨Z1455,Z4973,Z1455,Z1455⟩,⟨Z2243,Z5663,Z2243,Z2243⟩,⟨(R Z3069 u127 127),Z7483,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R Z808 u96 96),Z4383,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1704 65),(R Z5138 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2420 63),(R Z6886 u74 74),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3424,(R Z7681 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1084,(R (R (R Z4766 u12 12) u76 76) u84 84),Z1084,Z1084⟩,⟨(R u109 Z1911 109),Z5425,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u116 Z2649 116),(R Z7139 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z3861,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4869 u12 12) u76 76),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2136,Z5553,Z2136,Z2136⟩,⟨(R u120 Z2854 120),Z7339,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z660,Z4087,Z660,Z660⟩,⟨(R u62 Z1504 62),Z5005,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2276,Z5712,Z2276,Z2276⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7535,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4443 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z5181 u84 84),Z1746,Z1746⟩,⟨(R Z2475 u64 64),(R Z6912 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3469,Z7715,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z247,Z3708,Z247,Z247⟩,⟨Z1121,(R (R Z4802 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1950,Z5447,Z1950,Z1950⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7178 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u1 Z404 1),Z3883,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1355,(R Z4906 u84 84),Z1355,Z1355⟩,⟨Z2194,(R Z5596 u96 96),Z2194,Z2194⟩,⟨(R u57 Z2941 57),Z7404,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4162 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1566 63),Z5052,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u109 Z2334 109),Z5768,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3321,(R Z7591 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z917,Z4526,Z917,Z917⟩,⟨Z1765,Z5229,Z1765,Z1765⟩,⟨Z2507,Z6971,Z2507,Z2507⟩,⟨Z3517,(R Z7751 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7799,(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z4694,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z5263,Z1818,Z1818⟩,⟨(R Z2582 u52 52),(R Z7011 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5510 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2769 u125 125),(R (R Z7252 u28 28) u104 104),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z531,(R (R (R Z3999 u12 12) u76 76) u96 96),Z531,Z531⟩,⟨Z1385,Z4952,Z1385,Z1385⟩,⟨Z2230,(R Z5633 u96 96),Z2230,Z2230⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7455,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z768,Z4247,Z768,Z768⟩,⟨(R u1 Z1672 1),(R Z5111 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2388 126),Z5858,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3382,Z7639,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3620,(R Z7833 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1067,(R (R (R Z4751 u12 12) u76 76) u84 84),Z1067,Z1067⟩,⟨Z1871,Z5298,Z1871,Z1871⟩,⟨(R Z2634 u52 52),(R Z7088 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),Z3824,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u56 56),(R (R Z4850 u12 12) u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2091 57),Z5533,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7298,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4042 u12 12) u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1470 u61 61),(R Z4981 u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2248,Z5670,Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),Z7497,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4399,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1715,(R Z5148 u84 84),Z1715,Z1715⟩,⟨(R u109 Z2438 109),(R Z6890 u74 74),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3430,(R Z7690 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3668,(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1098,(R (R Z4772 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1925,(R Z5431 u96 96),Z1925,Z1925⟩,⟨Z2656,(R (R Z7147 u74 74) u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z4874 u12 12) u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,Z5567,Z2157,Z2157⟩,⟨(R Z2877 u127 127),(R (R Z7357 u28 28) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z676,Z4099,Z676,Z676⟩,⟨(R u62 Z1516 62),Z5015,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2285,Z5732,Z2285,Z2285⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7558 u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z876,(R Z4463 u96 96),Z876,Z876⟩,⟨Z1752,Z5210,Z1752,Z1752⟩,⟨Z2481,Z6925,Z2481,Z2481⟩,⟨Z3475,Z7729,Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z270,Z3725,Z270,Z270⟩,⟨(R Z1127 u94 94),(R (R Z4807 u12 12) u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5457,Z1969,Z1969⟩,⟨Z2723,Z7193,Z2723,Z2723⟩⟩,⟨⟨(R u65 Z430 65),(R Z3903 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z4911 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2204,(R Z5602 u96 96),Z2204,Z2204⟩,⟨(R (R u57 Z2948 57) u61 61),Z7416,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4175 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1600 u96 96),(R Z5061 u84 84),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5774,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3328,(R Z7596 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z926,Z4547,Z926,Z926⟩,⟨Z1771,(R Z5235 u96 96),Z1771,Z1771⟩,⟨(R u57 Z2516 57),Z6975,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3524,(R (R Z7760 u28 28) u104 104),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z7771 u104 104),(R u1 Z7 1)⟩,⟨(R Z942 u3 3),Z4607,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1791 u3 3),(R Z5241 u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2538 121),Z6985,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z3757,Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z4814 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,Z5471,Z1977,Z1977⟩,⟨(R Z2743 u61 61),(R Z7217 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1370,Z4922,Z1370,Z1370⟩,⟨Z2216,(R Z5610 u96 96),Z2216,Z2216⟩,⟨(R u121 Z2962 121),Z7425,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4199,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),(R Z5088 u84 84),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2360 62),Z5800,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3352,(R Z7607 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7812,(R u65 Z28 65)⟩,⟨Z1046,(R (R Z4737 u12 12) u76 76),Z1046,Z1046⟩,⟨(R u4 Z1827 4),Z5271,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u116 Z2590 116),Z7023,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3792,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),(R Z5516 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2780 62),(R Z7267 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4010 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1390,Z4959,Z1390,Z1390⟩,⟨Z2236,(R Z5641 u96 96),Z2236,Z2236⟩,⟨(R u57 Z3034 57),(R Z7463 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z780 u12 12),Z4331,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1692 65),(R (R Z5123 u84 84) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6457,Z2401,Z2401⟩,⟨Z3390,Z7663,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R (R (R Z4757 u12 12) u76 76) u84 84),Z1075,Z1075⟩,⟨(R Z1897 u45 45),Z5308,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2642 116),(R Z7103 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3837,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z4857 u12 12) u76 76),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u121 Z2117 121),Z5540,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2825,Z7323,Z2825,Z2825⟩⟩,⟨⟨(R u109 Z644 109),(R Z4071 u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1487,(R Z4987 u96 96),Z1487,Z1487⟩,⟨Z2259,Z5689,Z2259,Z2259⟩,⟨(R u116 Z3114 116),Z7518,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4423 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R Z5160 u84 84),Z1729,Z1729⟩,⟨Z2458,(R Z6895 u74 74),Z2458,Z2458⟩,⟨Z3447,Z7701,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z4778 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1937,(R Z5437 u96 96),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7157 u74 74),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z387,Z3876,Z387,Z387⟩,⟨(R u90 Z1316 90),(R (R Z4889 u12 12) u76 76),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2173,Z5582,Z2173,Z2173⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7371,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4135 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1557 63),Z5036,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2293 u76 76),Z5739,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7578 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z897,Z4487,Z897,Z897⟩,⟨Z1758,Z5218,Z1758,Z1758⟩,⟨Z2499,(R Z6954 u104 104),Z2499,Z2499⟩,⟨Z3501,(R Z7737 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7777 u104 104),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z4654,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1805,Z5247,Z1805,Z1805⟩,⟨(R u121 Z2547 121),(R Z6992 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z294,Z3762,Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z4819 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),Z5490,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2755,Z7232,Z2755,Z2755⟩⟩,⟨⟨Z506,(R (R Z3983 u12 12) u76 76),Z506,Z506⟩,⟨Z1375,Z4926,Z1375,Z1375⟩,⟨Z2221,(R Z5615 u96 96),Z2221,Z2221⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7437,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4211,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5095 u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z5809,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3359,Z7614,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,Z7822,(R u65 Z32 65)⟩,⟨Z1053,(R (R Z4741 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u4 Z1836 4),Z5278,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u116 Z2602 116),(R Z7046 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3806,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1183,(R (R Z4840 u12 12) u76 76),Z1183,Z1183⟩,⟨Z2048,Z5522,Z2048,Z2048⟩,⟨(R u62 Z2792 62),Z7274,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4026 u12 12) u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u90 Z1424 90),Z4968,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2240,Z5654,Z2240,Z2240⟩,⟨(R u121 Z3058 121),(R Z7474 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4350,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5131 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2409 63),(R Z6609 u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3417,(R Z7673 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3651,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1079,(R (R (R Z4762 u12 12) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1903,Z5421,Z1903,Z1903⟩,⟨(R u116 Z2646 116),(R (R Z7128 u28 28) u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3858,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1251 57),(R (R Z4863 u12 12) u76 76),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),Z5546,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z2843 63),Z7334,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z654,Z4083,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z4995,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2271,Z5708,Z2271,Z2271⟩,⟨(R u62 Z3191 62),(R Z7527 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4432 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5174 u84 84),Z1740,Z1740⟩,⟨Z2467,(R Z6900 u74 74),Z2467,Z2467⟩,⟨Z3455,Z7712,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,(R (R Z4799 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1945,Z5443,Z1945,Z1945⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7166 u74 74) u104 104),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3880,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z4896 u12 12) u76 76),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5591 u96 96),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2937 57),Z7380,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4147 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1562 63),Z5042,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,(R Z7588 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z909,Z4500,Z909,Z909⟩,⟨Z1762,Z5225,Z1762,Z1762⟩,⟨(R Z2504 u104 104),Z6964,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3510,(R Z7748 u28 28),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,Z7791,(R u65 Z19 65)⟩,⟨Z971,Z4667,Z971,Z971⟩,⟨Z1815,Z5259,Z1815,Z1815⟩,⟨Z2556,Z7005,Z2556,Z2556⟩⟩,⟨⟨Z298,Z3778,Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R Z4824 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z5501,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,(R Z7243 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z3995 u12 12) u76 76),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1379,Z4932,Z1379,Z1379⟩,⟨Z2225,(R Z5621 u96 96),Z2225,Z2225⟩,⟨(R u57 Z3020 57),(R (R Z7448 u28 28) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z758,Z4231,Z758,Z758⟩,⟨Z1659,(R Z5104 u84 84),Z1659,Z1659⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5845,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3376,Z7627,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,Z7827,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1060,(R (R Z4746 u12 12) u76 76),Z1060,Z1060⟩,⟨(R u116 Z1852 116),Z5293,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2629,(R Z7075 u74 74),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z325 71),Z3818,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1196,(R (R Z4845 u12 12) u76 76),Z1196,Z1196⟩,⟨(R Z2055 u56 56),Z5528,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z2806 126),(R Z7286 u104 104),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z628,(R (R Z4034 u12 12) u76 76),Z628,Z628⟩,⟨Z1461,Z4975,Z1461,Z1461⟩,⟨Z2244,Z5665,Z2244,Z2244⟩,⟨Z3071,Z7485,Z3071,Z3071⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4384,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1706,(R Z5141 u84 84),Z1706,Z1706⟩,⟨(R Z2423 u45 45),(R Z6887 u74 74),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3425,Z7682,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3663,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R (R Z4769 u12 12) u76 76),Z1088,Z1088⟩,⟨(R u109 Z1914 109),Z5426,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2651,(R (R Z7140 u74 74) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),Z3862,(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z4870 u12 12) u76 76),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2141,Z5555,Z2141,Z2141⟩,⟨(R u120 Z2855 120),Z7340,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z663,Z4094,Z663,Z663⟩,⟨(R u62 Z1509 62),Z5006,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2279,Z5713,Z2279,Z2279⟩,⟨(R u126 Z3201 126),(R Z7547 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4447 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,(R Z5188 u84 84),Z1749,Z1749⟩,⟨(R Z2477 u64 64),Z6917,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3470,(R Z7718 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z267,Z3713,Z267,Z267⟩,⟨(R Z1123 u94 94),(R (R Z4803 u12 12) u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,Z5448,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7179,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z4907 u84 84),Z1358,Z1358⟩,⟨Z2196,(R Z5598 u96 96),Z2196,Z2196⟩,⟨(R u57 Z2945 57),(R Z7406 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4163 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1574,(R Z5058 u84 84),Z1574,Z1574⟩,⟨(R u109 Z2336 109),Z5769,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3322,(R (R Z7592 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z919,Z4527,Z919,Z919⟩,⟨Z1767,Z5230,Z1767,Z1767⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R (R Z7754 u28 28) u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7800,(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4715,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1819,Z5264,Z1819,Z1819⟩,⟨(R Z2584 u52 52),Z7012,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3784,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z4829 u12 12) u76 76) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),(R Z5511 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2770 u125 125),(R Z7253 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z535,(R (R Z4002 u12 12) u76 76),Z535,Z535⟩,⟨Z1386,(R Z4953 u96 96),Z1386,Z1386⟩,⟨Z2232,(R Z5634 u96 96),Z2232,Z2232⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7456 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z772,Z4315,Z772,Z772⟩,⟨(R u1 Z1674 1),(R (R Z5116 u84 84) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2390 126),(R Z6029 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,(R (R Z7647 u28 28) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3627,(R Z7834 u104 104),(R u1 Z40 1)⟩,⟨Z1070,(R (R (R Z4753 u12 12) u76 76) u84 84),Z1070,Z1070⟩,⟨Z1883,Z5299,Z1883,Z1883⟩,⟨(R Z2635 u52 52),(R (R Z7090 u74 74) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3825,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1206 u56 56),(R (R Z4852 u12 12) u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2097 57),Z5535,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7300,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4043 u12 12) u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1471 u61 61),(R Z4982 u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2250,Z5673,Z2250,Z2250⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7505,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4402,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1720,(R Z5150 u84 84),Z1720,Z1720⟩,⟨(R u109 Z2440 109),(R (R Z6891 u28 28) u74 74),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3441,(R (R Z7692 u28 28) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3670,(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1100,(R (R Z4773 u12 12) u76 76),Z1100,Z1100⟩,⟨Z1928,(R Z5432 u96 96),Z1928,Z1928⟩,⟨Z2657,(R Z7152 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z362 71),Z3868,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R (R Z4883 u12 12) u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,Z5568,Z2159,Z2159⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7363,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z680,Z4107,Z680,Z680⟩,⟨(R u62 Z1520 62),Z5016,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2289,Z5733,Z2289,Z2289⟩,⟨(R u63 Z3231 63),Z7561,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z877,Z4471,Z877,Z877⟩,⟨Z1753,Z5211,Z1753,Z1753⟩,⟨Z2486,(R Z6927 u104 104),Z2486,Z2486⟩,⟨Z3489,(R Z7733 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z286,Z3750,Z286,Z286⟩,⟨(R Z1128 u94 94),(R (R Z4808 u12 12) u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1971 u104 104),Z5460,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2729,Z7195,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z431 65),Z3939,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),(R Z4914 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z5603 u96 96),Z2207,Z2207⟩,⟨(R u121 Z2955 121),Z7417,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4176 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5062 u84 84),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5775,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3337,Z7598,Z3337,Z3337⟩⟩,⟨⟨Z928,Z4564,Z928,Z928⟩,⟨Z1773,(R Z5236 u96 96),Z1773,Z1773⟩,⟨(R u57 Z2518 57),Z6976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,(R (R Z7762 u28 28) u104 104),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38716 ok38716)
