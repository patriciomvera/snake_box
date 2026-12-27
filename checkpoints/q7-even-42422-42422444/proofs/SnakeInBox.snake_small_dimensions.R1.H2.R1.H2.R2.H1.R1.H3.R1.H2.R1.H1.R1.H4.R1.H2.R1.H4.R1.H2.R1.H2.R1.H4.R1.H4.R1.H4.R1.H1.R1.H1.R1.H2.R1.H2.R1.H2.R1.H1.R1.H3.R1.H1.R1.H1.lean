import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s37197 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7674755346455666966554) (lf 155653)) (node (lf 87046201075363972919787536) (lf 900825483422728216) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325087) (lf 8412580088802280210486) (lf 12819325087) (lf 12819325087)) (node (lf 61029808365607) (lf 828750301493461000) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 109960357789828) (lf 3539321) (lf 111061680865316) (lf 109960357789828)) (node (lf 1333091880732508196) (lf 6863008536317934354460) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1646665) (lf 8855446063959214129210) (lf 1646665) (lf 1646665)) (node (lf 132507192090799) (lf 6493947545257412608012) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11879587985) (lf 1008900883591462956) (lf 909835988728627270) (lf 11879587985)) (node (lf 7449468967) (lf 1008900880973791272) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 9150666034429723279432) (lf 6510223433) (lf 6510223433)) (node (lf 206716307161204) (lf 6125012668180596998164) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539944263818) (lf 1053965467436007520) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11437512780695877238806) (lf 8633895976193365557292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101304989) (lf 10067337238) (lf 15101304989) (lf 15101304989)) (node (lf 3490073) (lf 6494001593950499291158) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7453277327278972731424) (lf 1335443)) (node (lf 2885984291) (lf 14630469656) (lf 2885984291) (lf 2885984291)) (node (lf 106115624272048) (lf 136351656640566) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 7010528434717234380808) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 85771235328024) (lf 107763280150566) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 8855274910680699322396) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 119859653066816) (lf 1663051) (lf 1663051)) (node (lf 1657386792527724592) (lf 7674566187574735667212) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 12013756563) (lf 12483387450) (lf 114361960628286) (lf 12013756563)) (node (lf 62126769446957) (lf 1008908577555300392) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906933904) (lf 128657893703776) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577847519) (lf 7305631310497920057364) (lf 16577847519) (lf 16577847519))) (node (node (lf 121506840682651) (lf 819740897712504856) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361651925142) (lf 8412580083304722071596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008928926708908190) (lf 909820591069544490) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227941) (lf 104463671476246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7453376406470775062560) (lf 10000343173)) (node (lf 55528357437477) (lf 1117015860944044056) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 8634112154473037873206) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458493610) (lf 108860778528776) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187975) (lf 837755301926486044) (lf 7453340383171314171946) (lf 1187975)) (node (lf 24741897609229) (lf 123155772080156) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315529797) (lf 8634085138372831739968) (lf 7315529797) (lf 7315529797)) (node (lf 974899) (lf 7231916387398939181068) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 981894675969933319) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080969475564880044) (lf 704552) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1835208) (lf 1117019159478976598) (lf 1835208) (lf 1835208)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 109955994943512) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550665770) (lf 1035922479141011500) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714698912) (lf 5460866824533992112136) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391789) (lf 6125039693076896153626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3482023) (lf 7453250307880231714852) (lf 1237127)) (node (lf 56628003282983) (lf 1026906483658653724) (lf 56628003282983) (lf 56628003282983)) (node (lf 43435608825923) (lf 125356808634426) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906726061) (lf 7453151215494289850380) (lf 15906726061) (lf 15906726061))) (node (node (lf 2214731789) (lf 1105960) (lf 7453340386469849055280) (lf 2214731789)) (node (lf 130304007577765) (lf 8486529180390187106332) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448519) (lf 131954818023496) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 108861046964236) (lf 2023543) (lf 2023543))) (node (node (lf 32437673615379) (lf 15704612970) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 1053965465221333032) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 8855473108646722584676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 7453178242589612261398) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 1116987273641295896) (lf 14966579351) (lf 14966579351)) (node (lf 4362575901) (lf 9150620983040286703660) (lf 4362575901) (lf 4362575901)) (node (lf 8634112179769926238370) (lf 81372987424776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506491) (lf 6272640667264605274138) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 114359544709146) (lf 1106053)) (node (lf 123708011454623) (lf 1008911876090232856) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 8043681236124437119030) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 6125057697579801018376) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 221195) (lf 3391869) (lf 7453250308979743342630) (lf 221195)) (node (lf 1400875) (lf 819740899860201500) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8855464078357723643962) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194287) (lf 7305604284502109274124) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1116987274916986924) (lf 999910180299456586) (lf 1204243)) (node (lf 12819243183) (lf 1116987273641295912) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 15435874390) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1007723) (lf 7010456383720266088468) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236565) (lf 1053967666459263076) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957911) (lf 102266124582956) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034767) (lf 792721503199559712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 6494019608349008805910) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1089541) (lf 3440993) (lf 909828290536620064) (lf 1089541)) (node (lf 11476967587) (lf 16107044888) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8412697182392592056374) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 7453277314084833198088) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 6346382602072256233604) (lf 9328459800) (lf 7674755353052736733222) (lf 6346382602072256233604)) (node (lf 129205167022243) (lf 8043645193033766928412) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 128655746220096) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507057660081) (lf 7010501415318493364236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 1053944576715079738) (lf 8191291225207982391364) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 1080966172666970152) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151123) (lf 131956697071716) (lf 5839151123) (lf 5839151123)) (node (lf 16510730462) (lf 6272631656766815633428) (lf 16510730462) (lf 16510730462))) (node (node (lf 88521223348365) (lf 10469212184) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526455) (lf 9150449846254446313516) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348688) (lf 882802292242808880) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 8191237156723686408214) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 8191264183819008819232) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1053968763756265496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4899512387) (lf 9150639002936354357302) (lf 4899512387) (lf 4899512387)) (node (lf 7584194667) (lf 8781559980984648679432) (lf 7584194667) (lf 7584194667))) (node (node (lf 1302667) (lf 981870490002604060) (lf 7674737340853250474026) (lf 1302667)) (node (lf 59926672416781) (lf 131951865233436) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 909828289194442764) (lf 811059) (lf 811059))) (node (node (lf 100066162565254) (lf 1080973870792310856) (lf 100066162565254) (lf 100066162565254)) (node (lf 1080969475564863632) (lf 15435874344) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16644833480) (lf 8634085152666482901082) (lf 16644833480) (lf 16644833480)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 131948911853592) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276699) (lf 8265123224305089069100) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 6124949611188743929864) (lf 6778806339) (lf 6778806339)) (node (lf 3211569) (lf 7010483408616565243930) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13745036271621) (lf 3391859) (lf 96768029491236) (lf 13745036271621)) (node (lf 88859811120685952419553286) (lf 6715389547731715719196) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 136351925076026) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080994218402152620) (lf 5903633720499123699724) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3288473609) (lf 123154631229480) (lf 7674737344151785357360) (lf 3288473609)) (node (lf 1062946280693907620) (lf 8855473069064303984668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 1035937872303800392) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 8781559983183671934988) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 16644137080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416491669) (lf 1053968763756265512) (lf 12416491669) (lf 12416491669)) (node (lf 999920078253801626) (lf 9150666049822886068324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 6493974572352735019030) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749209) (lf 100061329932312) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 7084387493895012302902) (lf 35738356211743) (lf 35738356211743)) (node (lf 107598678076771388835266596) (lf 6493929528659879837704) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277119) (lf 7453250302382673575962) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 90170691190816) (lf 1597573)) (node (lf 123708011454609) (lf 1080969471201902616) (lf 123708011454609) (lf 123708011454609)) (node (lf 1441187619047702576) (lf 9150485880549023481910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 135805726941351) (lf 90169080578056) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1269899) (lf 3506557) (lf 7453277330577507614758) (lf 1269899)) (node (lf 58827831861283) (lf 8855256896282189807644) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399367) (lf 8855491099955487916090) (lf 14027399367) (lf 14027399367)) (node (lf 16040911055) (lf 6125039685380314759180) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 981884783653765174) (lf 15973417070) (lf 5570256915)) (node (lf 16040452267) (lf 12214255656) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353737) (lf 123159932829786) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007709) (lf 7674539170375017906196) (lf 1007709) (lf 1007709))) (node (node (lf 33537051025421) (lf 1117019160754192486) (lf 33537051025421) (lf 33537051025421)) (node (lf 101717107859607) (lf 8412553061706957799468) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913153249393756454942) (lf 10738425888) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 7674638250666331865110) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 7453340377673756033056) (lf 4630585349)) (node (lf 12013854883) (lf 136347495612440) (lf 12013854883) (lf 12013854883)) (node (lf 97322144410151951708749891) (lf 8412724203990356328502) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407546245291) (lf 999900281473581064) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 774704907278172292) (lf 196619) (lf 114360350015526) (lf 774704907278172292)) (node (lf 8633913990596238000266) (lf 8855301932278463594524) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1053962173398212746) (lf 1080969471202082880) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507124760752) (lf 7453232280287582666764) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 85771907383428) (lf 12886040640) (lf 8191264204709729747014) (lf 85771907383428)) (node (lf 106114751783085) (lf 1008911876090232872) (lf 106114751783085) (lf 106114751783085)) (node (lf 119860928987282) (lf 136354877866086) (lf 119860928987282) (lf 119860928987282)) (node (lf 135255903944894) (lf 91269397528596) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 720662262378037388) (lf 1035913683047514136) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1531963) (lf 11543429164) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 11812167728) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522857) (lf 108861718052886) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 122056528871456) (lf 13221798021)) (node (lf 11611185285) (lf 1117024657037197336) (lf 11611185285) (lf 11611185285)) (node (lf 125907571876035) (lf 8412580091001303466042) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584194661) (lf 5534689831825006821388) (lf 7584194661) (lf 7584194661))) (node (node (lf 1433735) (lf 1035913685531148316) (lf 8781559999676346351658) (lf 1433735)) (node (lf 90673421238059478307602444) (lf 8412697168098940895260) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 9150639008433912496192) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7453340366678639755276) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 14630838362) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499315) (lf 123151745466408) (lf 1499315) (lf 1499315)) (node (lf 104576584825608357357961290) (lf 9150612001129799385178) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 111060607123476) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 900814488306286616) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454618) (lf 9150566939844758159404) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 7453115184498247565320) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 7674566195271317061658) (lf 3408183) (lf 3408183)))) (node (node (node (lf 79790579942186610048679940) (lf 3539315) (lf 7305793448880598712356) (lf 79790579942186610048679940)) (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 8265123232001670463546) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 6493929530858903093260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5436219409) (lf 128652189450280) (lf 114361021104176) (lf 5436219409)) (node (lf 3288719403) (lf 9150666010240467468316) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 8486484168583169130568) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 5903633724897170210836) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008792731) (lf 1008926172358901850) (lf 102815008792731) (lf 102815008792731)) (node (lf 11946721428) (lf 1117021358502264872) (lf 11946721428) (lf 11946721428)) (node (lf 6510321755) (lf 909801899371872264) (lf 6510321755) (lf 6510321755)) (node (lf 3195157) (lf 7453205264187376533526) (lf 3195157) (lf 3195157))) (node (node (lf 35736342700049) (lf 1116992771199516696) (lf 35736342700049) (lf 35736342700049)) (node (lf 11732417495893667069982) (lf 8633913996089433210934) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307497435301) (lf 7453160220494521352200) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408193) (lf 828759098794573850) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 91270202834976) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1035937872303685656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691389105) (lf 125356540198966) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 7305658325498614562824) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 24740957921293) (lf 85771235328007) (lf 7453340380972290916390) (lf 24740957921293)) (node (lf 90068884532267569981440010) (lf 8043618171436002656284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 900825484362317888) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856716849) (lf 7010483400919983849484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161191059) (lf 1053942377691824182) (lf 108864402407486) (lf 14161191059)) (node (lf 1450033) (lf 1116992771199516712) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 131956025983066) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 761917) (lf 6493974571253223391252) (lf 761917) (lf 761917))) (node (node (lf 85837127663781805736280084) (lf 1117024658043895920) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 100617327796375) (lf 9150422824656682041388) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321423) (lf 11141029926) (lf 15101321423) (lf 15101321423)) (node (lf 3244321) (lf 909828289865531414) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 7453367399271520305184) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1026943867054456856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 7453367386077380771848) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647185) (lf 123154631229464) (lf 7453277332776530870314) (lf 647185)) (node (lf 33538393350187) (lf 8043681221830785957916) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436432397) (lf 8855419045659984740416) (lf 5436432397) (lf 5436432397)) (node (lf 958547) (lf 7453250294686092181516) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 1080969473014235200) (lf 8191291228506517274698) (lf 47832447000599)) (node (lf 132504104607917) (lf 981894675969933352) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 1026943867054456918) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3219847) (lf 96766955749396) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489035404) (lf 94560953106456) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 33539064422427) (lf 126455380754476) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305041) (lf 1507451) (lf 15101305041) (lf 15101305041)) (node (lf 3260715) (lf 8781559988681230073878) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3375473) (lf 7453232293481722200100) (lf 188423)) (node (lf 1026915284114751620) (lf 864776894657396764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026930679425286276) (lf 109963645616186) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693613) (lf 828743704692031500) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 94567328481320) (lf 909828291610361904) (lf 1695919)) (node (lf 95119232770189) (lf 8486511165991677591580) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 123158724870216) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7453367388276404027404) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 15033171979) (lf 1269787) (lf 1269787)) (node (lf 12550856883) (lf 1053962166686400552) (lf 12550856883) (lf 12550856883)) (node (lf 122610379350219) (lf 9150666044325327929434) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765))) (node (node (lf 10671579287) (lf 1008900880973791256) (lf 10671579287) (lf 10671579287)) (node (lf 4362575931) (lf 8855464070661142249516) (lf 4362575931) (lf 4362575931)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 6493992588950267789338) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 7453376408669798318116) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 8486276978811053899804) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 9150566947541339553850) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503516619794991923246) (lf 82472767504396) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14026940557) (lf 900814492534374444) (lf 909834889216999492) (lf 14026940557)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 7583965263) (lf 8855464086054305038408) (lf 7583965263) (lf 7583965263)) (node (lf 16577781943) (lf 7453160227091591118868) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073885339) (lf 1117012563684425818) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 100067101294636) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 747680009367633942) (lf 6510321693) (lf 6510321693)) (node (lf 3227927) (lf 6493992586751244533782) (lf 3227927) (lf 3227927))) (node (node (lf 87045020344130017658339344) (lf 1035930175722176536) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953575599) (lf 105565330604086) (lf 12953575599) (lf 12953575599)) (node (lf 1062975421309026468) (lf 6272586614173472079880) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522881) (lf 7453340374375221149722) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 8191264180520473935898) (lf 286725)) (node (lf 87046201075363972785569808) (lf 12885426200) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12819292335) (lf 8855301946572114755638) (lf 12819292335) (lf 12819292335)) (node (lf 56631493189671) (lf 7231844327605877866504) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 109960827576454) (lf 3187075) (lf 114360215797796) (lf 109960827576454)) (node (lf 1333088032240467976) (lf 7084369465202851627036) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535120453701) (lf 9150593969139103825978) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194343) (lf 828747003226963980) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 1053936879865249836) (lf 936857586492899398) (lf 14027071633)) (node (lf 7449600047) (lf 1035922479140667432) (lf 7449600047) (lf 7449600047)) (node (lf 7583965257) (lf 14630469718) (lf 7583965257) (lf 7583965257)) (node (lf 25233924212) (lf 6272586620770541846548) (lf 25233924212) (lf 25233924212))) (node (node (lf 8043618171440365453450) (lf 1080987064931844192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11437512784544503480342) (lf 8855256905078282829868) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123160135155868) (lf 891797396467007514) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162395) (lf 828753600967917590) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3342687) (lf 7674638256163890004000) (lf 1597587)) (node (lf 2886000675) (lf 15033171992) (lf 2886000675) (lf 2886000675)) (node (lf 106115624272032) (lf 1026920777310191670) (lf 106115624272032) (lf 106115624272032)) (node (lf 1925227) (lf 7453250292487068925960) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 2684551175) (lf 7453376409769309945894) (lf 95117487743109)) (node (lf 129205167038635) (lf 9150422815860589019164) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181295691) (lf 123158187999296) (lf 7181295691) (lf 7181295691)) (node (lf 132507192107217) (lf 87970325725196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161240211) (lf 102263641784378) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 35737416572945) (lf 1026922976333217832) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069898621072) (lf 131956428636256) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577847487) (lf 7453205263087864905748) (lf 16577847487) (lf 16577847487))) (node (node (lf 86322065875085) (lf 837755296490422296) (lf 86322065875085) (lf 86322065875085)) (node (lf 9076626847213796245654) (lf 8486367059599694495788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 909820591472197674) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7674737335355692335136) (lf 11074084997)) (node (lf 55528088969221) (lf 1053967664244621336) (lf 55528088969221) (lf 55528088969221)) (node (lf 15235375299) (lf 8855473083357955145782) (lf 15235375299) (lf 15235375299)) (node (lf 1062978719843958954) (lf 7674755336560062316552) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302673) (lf 900805696441352220) (lf 7453367404769078444074) (lf 1302673)) (node (lf 33538124898317) (lf 125354795368476) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436383245) (lf 8855446067257749012544) (lf 5436383245) (lf 5436383245)) (node (lf 1007715) (lf 7453277316283856453644) (lf 1007715) (lf 1007715))) (node (node (lf 819742003734659206) (lf 981894675969933323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961229026328720) (lf 14630469672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 2031840) (lf 1117021358502264918) (lf 2031840) (lf 2031840)) (node (lf 3326211) (lf 7674728321559367811092) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 327704) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550665754) (lf 1053936877918928940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 6272613645666841002010) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3506545) (lf 93469494558756) (lf 1368199)) (node (lf 56628540153895) (lf 1053928081825529884) (lf 56628540153895) (lf 56628540153895)) (node (lf 56629748359235) (lf 126456320278586) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175177957) (lf 7674512144379207122956) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 1138728) (lf 104465416306736) (lf 3288473613)) (node (lf 130304007577741) (lf 8634103132980131954716) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 136352864600136) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 7674755338759085572108) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738740763) (lf 16107266160) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416606373) (lf 1117015860944044072) (lf 12416606373) (lf 12416606373)) (node (lf 122610245001371) (lf 9150621013826612281444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 84672461881366) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 864791188308672536) (lf 14966841503) (lf 14966841503)) (node (lf 4094009373) (lf 8855491092258906521644) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 5682272789415183171592) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 7453232287984164061210) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 6125057710773940551712) (lf 1138821)) (node (lf 106113677893777) (lf 1026926274868150296) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356260897) (lf 8265042165009354391606) (lf 35738356260897) (lf 35738356260897)) (node (lf 13208400242012121219110) (lf 6272631650169745866760) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 352267) (lf 3416479) (lf 93469628776486) (lf 352267)) (node (lf 32438613270563) (lf 8264961085922410414108) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455614661) (lf 9150611983537613340730) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943847) (lf 7453178237092054122508) (lf 16040943847) (lf 16040943847))) (node (node (lf 1543675923) (lf 837769595577647158) (lf 13557497930) (lf 1543675923)) (node (lf 16040468655) (lf 837769590141796392) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573321) (lf 15704342614) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 7231817312605183361044) (lf 1007707) (lf 1007707))) (node (node (lf 18143888236557) (lf 1080989263955099748) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015777091751) (lf 837764094462738476) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690001999) (lf 792721503602212896) (lf 53332690001999) (lf 53332690001999)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3473761) (lf 936849888300892192) (lf 872488965)) (node (lf 12013838499) (lf 16643981336) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 8634058111277509328950) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261412394) (lf 96766150443016) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 702640716170477700) (lf 100064886702104) (lf 8191264187117543702566) (lf 702640716170477700)) (node (lf 6862972516324592599178) (lf 8412580074508629049372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129207314768067) (lf 131954281152576) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124990160) (lf 7453223273088327909388) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10182728842672787832836) (lf 1080966174479351866) (lf 114362363281476) (lf 10182728842672787832836)) (node (lf 91880723694654925561987088) (lf 1116994970222805032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12470404365078690807826) (lf 136354743648356) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16510730430) (lf 6493992585651732906004) (lf 16510730430) (lf 16510730430))) (node (node (lf 121506840682645) (lf 85767678558232) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622839) (lf 109962706092076) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348640) (lf 909823889604427824) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 107762206408726) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 111061412429856) (lf 13221601413)) (node (lf 11611185315) (lf 1117019159478976536) (lf 11611185315) (lf 11611185315)) (node (lf 6778560579) (lf 9150666024534118629430) (lf 6778560579) (lf 6778560579)) (node (lf 7315742821) (lf 114358336749576) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433739) (lf 1008892087498440732) (lf 7674755355251759988778) (lf 1433739)) (node (lf 90673421238059478307651620) (lf 136349911810076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 9150611986836148224064) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 936849886958714892) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 1106006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466419) (lf 15704342568) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 9150593986731289870426) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 108861583835156) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 136347495235608) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 8486484153190006341676) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 6272523563778688778248) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 7231844337501482516506) (lf 3244337) (lf 3244337)))) (node (node (node (lf 22541666164741) (lf 3424627) (lf 909828290805055524) (lf 22541666164741)) (node (lf 88859811120685952352403462) (lf 6862963500321660567580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834057990211) (lf 1026922976333447226) (lf 47834057990211) (lf 47834057990211)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 125353654517800) (lf 108863462883376) (lf 5435957257)) (node (lf 1062946280693907596) (lf 9150620974244193681436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1053952271081717832) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 114358605185036) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897477251082) (lf 123154362794070) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12349489316) (lf 1080990361923141672) (lf 12349489316) (lf 12349489316)) (node (lf 990912328639266970) (lf 9150639029324633423974) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 828750302432985110) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732825) (lf 981884780365135896) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148527) (lf 102266795671606) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382180388) (lf 828744803935240200) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309887) (lf 7674611231267590848538) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 6272640670563140157472) (lf 1138823)) (node (lf 864779649745649808) (lf 13422362648) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1441187619047702560) (lf 12214517814) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 131407143297191) (lf 6272640657369000624136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1400971) (lf 3539325) (lf 96768163708966) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 9150404801462079504412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614601) (lf 9150639005135377612858) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 6272613637970259607564) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 7453367415764194721854) (lf 10134659219)) (node (lf 12819226791) (lf 1008906378532012072) (lf 12819226791) (lf 12819226791)) (node (lf 123709085524113) (lf 125358956118106) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007677) (lf 6051252713483388846100) (lf 1007677) (lf 1007677))) (node (node (lf 51129237069837) (lf 1080992562489983082) (lf 51129237069837) (lf 51129237069837)) (node (lf 135802102669463) (lf 8486340038001930223660) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913153249393488019486) (lf 909817292534661156) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 96767089967126) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 7674701306558673305632) (lf 1409392645)) (node (lf 15235080355) (lf 1053962166686400536) (lf 15235080355) (lf 15235080355)) (node (lf 13356277955) (lf 8634085132875273601078) (lf 13356277955) (lf 13356277955)) (node (lf 130307900137643) (lf 12349145096) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 139275) (lf 1138712) (lf 122056931524646) (lf 139275)) (node (lf 8633913991695749628042) (lf 9150449837458353291292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053962173196812426) (lf 1116998268757917760) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506990543024) (lf 91268860657676) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1237015) (lf 105562176667712) (lf 8191291226307494019142) (lf 1237015)) (node (lf 132503030849709) (lf 1116998268757737512) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 131957099724906) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162371) (lf 6494019607249497178132) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 1053928081825431576) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34638710399019) (lf 119858310889516) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321425) (lf 111063023394890) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 130852622024736) (lf 7231862348606289805445)) (node (lf 15369347237) (lf 774704900767809564) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 8633941019886220738618) (lf 125907571875973) (lf 125907571875973)) (node (lf 925805) (lf 6051198665889813790732) (lf 925805) (lf 925805))) (node (node (lf 1695879) (lf 1053928084040663068) (lf 114360618450986) (lf 1695879)) (node (lf 97318390292645) (lf 8855419025868775440412) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 9150666030031676768320) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 7674701295563557027852) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 14630871130) (lf 18143619751945) (lf 18143619751945)) (node (lf 1532083) (lf 126450683002920) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961242) (lf 9150621008329054142554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 8781559987581718446100) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 11543085080) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 8634085127377715462188) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 7674476113383164837896) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 87971265249306) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 7453367401470543560740) (lf 79791760533807327459983364)) (node (lf 1035927981061849222) (lf 8043555121041219354652) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007083520195) (lf 8412697184591615311930) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856897103) (lf 7231799293808627335180) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9731940489) (lf 131950724382760) (lf 130853695766576) (lf 9731940489)) (node (lf 3288719399) (lf 819749693805658152) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 8634058121173113978952) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194837147) (lf 1026940571136852058) (lf 120407194837147) (lf 120407194837147)) (node (lf 12349374612) (lf 1117024657037197352) (lf 12349374612) (lf 12349374612)) (node (lf 761947) (lf 909801899774525448) (lf 761947) (lf 761947)) (node (lf 3227925) (lf 87970996813846) (lf 3227925) (lf 3227925))) (node (node (lf 53328528744465) (lf 864793387331960856) (lf 53328528744465) (lf 53328528744465)) (node (lf 11732412989545260630046) (lf 8855274924974350483510) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 129757741859012) (lf 7674521149379438624776) (lf 129757741859012) (lf 129757741859012)) (node (lf 3440961) (lf 7453277323980437848090) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 6494019613846566944800) (lf 1204363)) (node (lf 1008911880453079184) (lf 1053952271081603096) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691389089) (lf 126456051843126) (lf 106115691389089) (lf 106115691389089)) (node (lf 1071983720075411622) (lf 7453232278088559411208) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3020038157) (lf 9328459783) (lf 104464745218086) (lf 3020038157)) (node (lf 102816082665643) (lf 8412553052910864777244) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490495625) (lf 8043681241621995257920) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792662171728) (lf 7231844329804901122060) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403111059) (lf 1080963975456096310) (lf 7674755366246876266558) (lf 10403111059)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322158224) (lf 136354072559706) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14020074998952721350716) (lf 828750302298767380) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85837127663780156267462668) (lf 1117024658312331376) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 135802505322647) (lf 105564659515436) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101321375) (lf 11141079078) (lf 15101321375) (lf 15101321375)) (node (lf 3277089) (lf 999900282413105174) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3539301) (lf 7674728328156437577760) (lf 4630683653)) (node (lf 1351717) (lf 1035951066443415576) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8634103147273783115830) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 7674728314962298044424) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 128652189450264) (lf 96768432144426) (lf 647199)) (node (lf 26941055131661) (lf 8486403079600620503068) (lf 26941055131661) (lf 26941055131661)) (node (lf 5033730061) (lf 9150566950839874437184) (lf 5033730061) (lf 5033730061)) (node (lf 1007735) (lf 93467883945996) (lf 1007735) (lf 1007735))) (node (node (lf 47832447049751) (lf 13422362631) (lf 114362765934666) (lf 47832447049751)) (node (lf 132503030833297) (lf 1053952271081603112) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 1080989262411497558) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227907) (lf 909828289731313684) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 100059182333976) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 128654404042796) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101304993) (lf 13288562758) (lf 15101304993) (lf 15101304993)) (node (lf 3309867) (lf 114359276273686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3408241) (lf 91270471270436) (lf 319495)) (node (lf 1368103) (lf 10469310492) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 12482953274) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892973) (lf 7010429357724455305228) (lf 892973) (lf 892973))) (node (node (lf 7600842271574581133446) (lf 100064886702120) (lf 936849889374634032) (lf 7600842271574581133446)) (node (lf 130303739125925) (lf 8634085118581622439964) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 125357748158536) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 107761535320076) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 32437673631771) (lf 15033524320) (lf 32437673631771) (lf 32437673631771)) (node (lf 12282388643) (lf 1080983764853276712) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350171) (lf 8486529217773582450784) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195149) (lf 6051225692985136201750) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 1026915279751708696) (lf 12819095707) (lf 12819095707)) (node (lf 4094124077) (lf 9150611975841031946284) (lf 4094124077) (lf 4094124077)) (node (lf 15504007331) (lf 6493920521460625080328) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 7010501423015074758682) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3449251) (lf 7674737337554715590692) (lf 79174032212100)) (node (lf 22542605918217) (lf 8633850931400998748188) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 8412724206189379584058) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192090855) (lf 6051225687487578062860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10805715081) (lf 11543830572) (lf 936856486981271620) (lf 10805715081)) (node (lf 4228243499) (lf 11543085096) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 8855473093253559795784) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 82473304375316) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 1026943869403299936) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 819749695953223724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 761885) (lf 882787998591647766) (lf 761885) (lf 761885)) (node (lf 3277079) (lf 7453223278585886048278) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 1053944574500093976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575583) (lf 864791189785149494) (lf 12953575583) (lf 12953575583)) (node (lf 129757741613220) (lf 7453178234893030866952) (lf 129757741613220) (lf 129757741613220)) (node (lf 3547567) (lf 107762474844186) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3490125) (lf 111061009776666) (lf 286739)) (node (lf 106113677910173) (lf 105558888153112) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819292319) (lf 9150449851752004452406) (lf 12819292319) (lf 12819292319)) (node (lf 65428391780391) (lf 7453205256490795139080) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 1138699) (lf 3219847) (lf 122056797306916) (lf 1138699)) (node (lf 1333091880732508168) (lf 7379517370382741323804) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 40136939708425) (lf 8486529196882861523002) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058063) (lf 7010456379322219577356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14027202705) (lf 1053936880133685292) (lf 13289062470) (lf 14027202705)) (node (lf 11879702699) (lf 1053936877918584872) (lf 11879702699) (lf 11879702699)) (node (lf 7584096337) (lf 15033172054) (lf 7584096337) (lf 7584096337)) (node (lf 16712130745) (lf 6493947549655459119124) (lf 16712130745) (lf 16712130745))) (node (node (lf 8043618172539877081226) (lf 1117015861950873696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091763) (lf 9150404810258172526636) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826911) (lf 909811794976522266) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 7453232285785140805654) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3375457) (lf 96767761055776) (lf 1597603)) (node (lf 6644129827) (lf 15301640216) (lf 6644129827) (lf 6644129827)) (node (lf 106115624206496) (lf 1080963973643943990) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076604459) (lf 93467615510536) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 9060024344) (lf 7674737338654227218470) (lf 95118293082253)) (node (lf 129204361715875) (lf 105563585773596) (lf 129204361715875) (lf 129204361715875)) (node (lf 7181262915) (lf 125357211287616) (lf 7181262915) (lf 7181262915)) (node (lf 132507192107185) (lf 6272631652368769122316) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7748434236364146507923) (lf 1008908580172857402) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 1035930175722176552) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 16577716415) (lf 7674566191972782178324) (lf 16577716415) (lf 16577716415))) (node (node (lf 121506572230805) (lf 864776894657298456) (lf 121506572230805) (lf 121506572230805)) (node (lf 9076653869361651826838) (lf 8633941012189639344172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 101166881873968) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 7453367393773962166294) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3539303) (lf 108862389141536) (lf 13221568645)) (node (lf 55528357404677) (lf 1080989262411497496) (lf 55528357404677) (lf 55528357404677)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071985919098699946) (lf 8191264170624869285896) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433745) (lf 10470121500) (lf 107763548586026) (lf 1433745)) (node (lf 59926403964941) (lf 126454307012636) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241787917) (lf 8486529200181396406336) (lf 6241787917) (lf 6241787917)) (node (lf 1007667) (lf 7674638245168773726220) (lf 1007667) (lf 1007667))) (node (node (lf 86871553228934) (lf 981894679258415176) (lf 86871553228934) (lf 86871553228934)) (node (lf 8855301943827497320592) (lf 15033172008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 2031816) (lf 1117024657037197398) (lf 2031816) (lf 2031816)) (node (lf 3449251) (lf 107762072190996) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 123151745089560) (lf 2080595991) (lf 2080595991)) (node (lf 94905178115550791936065562) (lf 1080958476085805100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6913040483) (lf 5903588682303826657288) (lf 6913040483) (lf 6913040483)) (node (lf 3522861) (lf 6493974574551758274586) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3539313) (lf 7010555471708161441828) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 1080949679992406044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 128655343566906) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177901) (lf 81373255860236) (lf 16175177901) (lf 16175177901))) (node (node (lf 5435957261) (lf 119856096297000) (lf 107763951239216) (lf 5435957261)) (node (lf 130303739076749) (lf 8855464061865049227292) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 981894675970048072) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 8191264172823892541452) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707987) (lf 16643981319) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416606357) (lf 1080989262411497512) (lf 12416606357) (lf 12416606357)) (node (lf 999920078253867210) (lf 8855491123045232099428) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 6125039690877872898070) (lf 3211535) (lf 3211535))) (node (node (lf 8191210140627843104918) (lf 900819985864507416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 9150638997438796218412) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 5903633718300100444168) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211583) (lf 6494019610548032061466) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 6272631663363885400096) (lf 1204357)) (node (lf 123705863938193) (lf 1035933474257109016) (lf 123705863938193) (lf 123705863938193)) (node (lf 35738356162593) (lf 8633977046484216512566) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 614411) (lf 3441021) (lf 828759099599880230) (lf 614411)) (node (lf 58827831877675) (lf 8412535038512355262492) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490512069) (lf 8855473085556978401338) (lf 13490512069) (lf 13490512069)) (node (lf 16040943823) (lf 7674539165976971395084) (lf 16040943823) (lf 16040943823))) (node (node (lf 1812111379) (lf 12214919222) (lf 1071967774337515594) (lf 1812111379)) (node (lf 11745452199) (lf 864791188308672552) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 16107044950) (lf 132505178595529) (lf 132505178595529)) (node (lf 1007675) (lf 7305604288900155785236) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521691) (lf 1053968765970890854) (lf 51129505521691) (lf 51129505521691)) (node (lf 105015777091735) (lf 8043618180232095678508) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690001951) (lf 909815093511405600) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 828759098526138390) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 999900283084193824) (lf 1409359877)) (node (lf 15235063971) (lf 119852807929880) (lf 15235063971) (lf 15235063971)) (node (lf 5570601027) (lf 8855419040162426601526) (lf 5570601027) (lf 5570601027)) (node (lf 109412288167125515646877738) (lf 891813890416492552) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774698310208405636) (lf 102263909990424) (lf 111061815083046) (lf 774698310208405636)) (node (lf 8633859947400709554314) (lf 8486367050803601473564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 136352327729216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507124990128) (lf 90169349013516) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10537312403) (lf 1116994971498381370) (lf 122058944790596) (lf 10537312403)) (node (lf 91882494582086001678942224) (lf 12885426216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 128658296356966) (lf 14698569923) (lf 14698569923)) (node (lf 16510599358) (lf 7453223277486374420500) (lf 16510599358) (lf 16510599358))) (node (node (lf 121506840682637) (lf 981870486713761816) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 8043681230626878980140) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323032608) (lf 936845487368699952) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408169) (lf 7453376400973216923670) (lf 3408169) (lf 3408169)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 8781559994178788212768) (lf 11074183301)) (node (lf 125905692565667) (lf 1080992560946429976) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778593349) (lf 105565599039546) (lf 6778593349) (lf 6778593349)) (node (lf 893035) (lf 122054918258696) (lf 893035) (lf 893035))) (node (node (lf 1695883) (lf 1008892087766876188) (lf 8191264189316566958122) (lf 1695883)) (node (lf 90673421238059478307651596) (lf 1026906483659030556) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 8855473088855513284672) (lf 5436465223) (lf 5436465223)) (node (lf 111830139851395718072385586) (lf 12349177868) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768341) (lf 704523) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 16107044904) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278171) (lf 8486529214475047567450) (lf 51133398278171) (lf 51133398278171)) (node (lf 3383707) (lf 7674755343157132083220) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 837764092583575576) (lf 6375596055) (lf 6375596055)) (node (lf 102816351084699) (lf 8634058105779951190060) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913024067) (lf 6493884492663606050824) (lf 6913024067) (lf 6913024067)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873)))) (node (node (node (lf 22541666230281) (lf 3473779) (lf 7453340379872779288612) (lf 22541666230281)) (node (lf 127005875298467) (lf 7084324429206577840156) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151012419) (lf 1053944574500323386) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929895) (lf 6124994649384040972300) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288604689) (lf 126453166161960) (lf 7674755358550294872112) (lf 3288604689)) (node (lf 1062944631225090188) (lf 8855491083462813499420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 122055186694156) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897410068490) (lf 128652189450326) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12349489300) (lf 1117019159478976552) (lf 12349489300) (lf 12349489300)) (node (lf 999919527894007962) (lf 9150666053121420951658) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 7010483406417541988374) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777241) (lf 1008906378532012056) (lf 53328528777241) (lf 53328528777241)) (node (lf 96111964126363120197550110) (lf 8043618185729653817398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130307497681061) (lf 7231799291609604079624) (lf 130307497681061) (lf 130307497681061)) (node (lf 3350935) (lf 93468823470106) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 828753601639006240) (lf 1204359)) (node (lf 1008894837821505680) (lf 981894675969933336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1441187619047604256) (lf 119858981978166) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805189808295) (lf 6494001586253917896712) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1663115) (lf 3383707) (lf 909828290939273254) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 7084387479601361141788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512009) (lf 9150666026733141884986) (lf 13490512009) (lf 13490512009)) (node (lf 8855513644349823500462) (lf 6493974566855176880140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 1026920779927552054) (lf 7453376422963449479230) (lf 10403094675)) (node (lf 16040452263) (lf 1035927976698888232) (lf 16040452263) (lf 16040452263)) (node (lf 132505178546321) (lf 126458467762266) (lf 132505178546321) (lf 132505178546321)) (node (lf 893021) (lf 6125039689778361270292) (lf 893021) (lf 893021))) (node (node (lf 18143888187405) (lf 1080992562758418538) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642841255) (lf 8633913990591875072044) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321435) (lf 909817292937314340) (lf 15101321435) (lf 15101321435)) (node (lf 3178785) (lf 882806692101259286) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 104464342564896) (lf 2483134469)) (node (lf 12013887651) (lf 1080983764853276696) (lf 12013887651) (lf 12013887651)) (node (lf 13624713411) (lf 8855446061760190873654) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 7453340364479616499720) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 253969) (lf 9060401176) (lf 130853024677926) (lf 253969)) (node (lf 1417261) (lf 109961632350236) (lf 1417261) (lf 1417261)) (node (lf 8634058124478159274122) (lf 8412697187890150195264) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974965) (lf 6494019602851450667020) (lf 974965) (lf 974965))) (node (node (lf 30238247673875) (lf 1008911878707740736) (lf 114362497499206) (lf 30238247673875)) (node (lf 132504104607919) (lf 13422362664) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907527) (lf 136355146301546) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1080949679992307736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638710399003) (lf 123156845821996) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321377) (lf 111063023444042) (lf 15101321377) (lf 15101321377)) (node (lf 3195179) (lf 8191264178321450680342) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1105927) (lf 3309935) (lf 6272640672762163413028) (lf 1105927)) (node (lf 125905692565637) (lf 819740897712603164) (lf 125905692565637) (lf 125905692565637)) (node (lf 125357748953282) (lf 8855301948771138011194) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584194605) (lf 6124985642184786214924) (lf 7584194605) (lf 7584194605))) (node (node (lf 1433759) (lf 1080949681804935196) (lf 855785096081817648) (lf 1433759)) (node (lf 97318390292621) (lf 9150566931048665137180) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 13422477384) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 104463000387596) (lf 1859795) (lf 1859795))) (node (node (lf 10330320810210796666888) (lf 15033171975) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1466531) (lf 136347495612456) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357895706) (lf 8855491117547673960538) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 114359142055956) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 94563771711512) (lf 12819112095) (lf 12819112095)) (node (lf 102816283967642) (lf 8855446056262632734764) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 76974940848136) (lf 15369789603) (lf 15369789603)) (node (lf 3506487) (lf 6125057707475405668378) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 7674728330355460833316) (lf 79791760605864921497911300)) (node (lf 1035927981531652230) (lf 8264916049926136627228) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 8634058113476532584506) (lf 127007486189767) (lf 127007486189767)) (node (lf 110620845065368920025317422) (lf 7453160222693544607756) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10805715085) (lf 136348770959400) (lf 909831590682116158) (lf 10805715085)) (node (lf 4228259887) (lf 837764092583575592) (lf 4228259887) (lf 4228259887)) (node (lf 5436465225) (lf 8855419050058031251528) (lf 5436465225) (lf 5436465225)) (node (lf 2023655) (lf 6493929535256949604372) (lf 2023655) (lf 2023655))) (node (node (lf 102814874558611) (lf 1053962168901124186) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 675616918174089228) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 6125057705276382412822) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 12482723864) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575611) (lf 9150422830154240180278) (lf 12953575611) (lf 12953575611)) (node (lf 129757741858980) (lf 82472499068936) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473729) (lf 96767358402586) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 7453250305681208459296) (lf 1335435)) (node (lf 1008911880453062800) (lf 1080973869248479256) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691323553) (lf 128655075131446) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 91268592222216) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3020005381) (lf 123154362793995) (lf 7305793449980110340134) (lf 3020005381)) (node (lf 129204361732267) (lf 8486340029205837201436) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027399305) (lf 8633977051981774651456) (lf 14027399305) (lf 14027399305)) (node (lf 1657386792662171696) (lf 7305631306099873546252) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 12013723795) (lf 1116992772475125814) (lf 8191264200311683235902) (lf 12013723795)) (node (lf 35737416605737) (lf 102260353220648) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080978823360086160) (lf 125359358771296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1941725) (lf 7010483405318030360596) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397525) (lf 85764591550488) (lf 88521223397525) (lf 88521223397525)) (node (lf 7010591510958326464662) (lf 864785692227010604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967070927) (lf 792727000757698602) (lf 14967070927) (lf 14967070927)) (node (lf 3293473) (lf 12349259798) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3359079) (lf 8191237162221244547104) (lf 4630814725)) (node (lf 55528088969251) (lf 1053965465221333016) (lf 55528088969251) (lf 55528088969251)) (node (lf 14161600707) (lf 8855464076158700388406) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690250) (lf 107761266884616) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 81605370723245044590002182) (lf 85771235426332) (lf 909828291207708714) (lf 81605370723245044590002182)) (node (lf 59926672416811) (lf 10469687324) (lf 59926672416811) (lf 59926672416811)) (node (lf 6241738765) (lf 8412724209487914467392) (lf 6241738765) (lf 6241738765)) (node (lf 974947) (lf 828759097855049740) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 13422362635) (lf 122059347443786) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 1080973869248479272) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950537) (lf 1117018059967332438) (lf 16711950537) (lf 16711950537)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 102258474024984) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 131952938975276) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890896033) (lf 936859781019861066) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326251) (lf 122055857782806) (lf 3326251) (lf 3326251)))) (node (node (node (lf 581639) (lf 3441009) (lf 6494019616045590200356) (lf 581639)) (node (lf 30239321546787) (lf 981870486713860124) (lf 30239321546787) (lf 30239321546787)) (node (lf 125357547602052) (lf 119859250413626) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175177963) (lf 7231790286609372577804) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 102263909990440) (lf 12349472816) (lf 1187857)) (node (lf 130303739125901) (lf 8855446047466539712540) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 126457259802696) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 7453376395475658784780) (lf 991349) (lf 991349))) (node (node (lf 32437539397651) (lf 15704580202) (lf 32437539397651) (lf 32437539397651)) (node (lf 12282388627) (lf 1117012562409111592) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 9150612004428334268512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 6272586621870053474326) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 1053936877918584856) (lf 14966579355) (lf 14966579355)) (node (lf 4094124061) (lf 8634112148975479734316) (lf 4094124061) (lf 4094124061)) (node (lf 15772442819) (lf 828743704423596040) (lf 15772442819) (lf 15772442819)) (node (lf 3440955) (lf 7453223280784909303834) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3473785) (lf 108862657576996) (lf 900799099506311300)) (node (lf 26940786663433) (lf 8855211860285916020764) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177416278150) (lf 8486511182484352008250) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194347) (lf 6125012663782550487052) (lf 16175194347) (lf 16175194347))) (node (node (lf 11879456905) (lf 11543863340) (lf 13154844740) (lf 11879456905)) (node (lf 7449468971) (lf 94563771711528) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 9150620998433449492552) (lf 62127843434569) (lf 62127843434569)) (node (lf 206716307161204) (lf 5903651739295679725588) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6862900449933387776138) (lf 1035951068658057312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11437512784544503578662) (lf 8043600165833586163756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 909809595953266710) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 90170020102166) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919820312) (lf 1080966172666970136) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325111) (lf 8043645207327418089526) (lf 12819325111) (lf 12819325111)) (node (lf 1892455) (lf 6272613635771236352008) (lf 1892455) (lf 1892455)) (node (lf 3391811) (lf 7453376403172240179226) (lf 3391811) (lf 3391811)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 8781559990880253329434) (lf 77978150488493595035746308)) (node (lf 123705863954589) (lf 981890277923356696) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084410014100092207262) (lf 109963377180726) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 61029808136231) (lf 87970057289736) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 106507) (lf 3375485) (lf 6494019617145101828134) (lf 106507)) (node (lf 1333091880732491784) (lf 100066027552796) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 44535120453641) (lf 8634103149472806371386) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194319) (lf 7231817308207136849932) (lf 16175194319) (lf 16175194319))) (node (node (lf 7674638256168252833928) (lf 1080958477897957420) (lf 936859785516154954) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 1080958476085461032) (lf 11879702695) (lf 11879702695)) (node (lf 7583965201) (lf 15301640278) (lf 7583965201) (lf 7583965201)) (node (lf 16712122552) (lf 828747003763834900) (lf 16712122552) (lf 16712122552))) (node (node (lf 1286173) (lf 1035953267949748324) (lf 1286173) (lf 1286173)) (node (lf 101717107957927) (lf 7084387488397454164012) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690034775) (lf 909811795379175450) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 91269531746326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 891813892027105312) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 15704342552) (lf 11208532131) (lf 11208532131)) (node (lf 106115221553312) (lf 1116992771199778870) (lf 106115221553312) (lf 106115221553312)) (node (lf 109412288176133265261609034) (lf 7231916385199915925512) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293049477) (lf 2684551179) (lf 108862791794726) (lf 95118293049477)) (node (lf 129205167055019) (lf 864776896133988380) (lf 129205167055019) (lf 129205167055019)) (node (lf 7181393995) (lf 126456722931776) (lf 7181393995) (lf 7181393995)) (node (lf 132507191877809) (lf 6493992581253686394892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 1026922978950807610) (lf 111063828348996) (lf 1220629)) (node (lf 62125695639569) (lf 1053944574500093992) (lf 62125695639569) (lf 62125695639569)) (node (lf 6107619411) (lf 128658162139236) (lf 6107619411) (lf 6107619411)) (node (lf 16040845503) (lf 87970862596116) (lf 16040845503) (lf 16040845503))) (node (node (lf 121506572230797) (lf 900805692213133336) (lf 121506572230797) (lf 121506572230797)) (node (lf 9076653868811560468630) (lf 8855301941074556616748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555735073) (lf 101166881923120) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227943) (lf 7674728322658879438870) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 7674755349754201849888) (lf 10000375941)) (node (lf 10773096719422698307588) (lf 1117018059967332376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 8855491097756464660534) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613))) (node (node (lf 1695889) (lf 85771235803164) (lf 7453376411968333201450) (lf 1695889)) (node (lf 26941055082509) (lf 128653330300956) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285802479628) (lf 8634103152771341254720) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 811091) (lf 96766418878476) (lf 811091) (lf 811091))) (node (node (lf 100065692762246) (lf 1008916276754251848) (lf 100065692762246) (lf 100065692762246)) (node (lf 1080969475564880016) (lf 15301640232) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16644833480) (lf 8412724223781565628506) (lf 16644833480) (lf 16644833480)) (node (lf 3482023) (lf 7453376399873705295892) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 128649974317080) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276715) (lf 1116987273641639980) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 6051162634893771505672) (lf 7181475939) (lf 7181475939)) (node (lf 3178801) (lf 828750302701420570) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3359091) (lf 7453277329477995986980) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 1116978477548240924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 131953878499386) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 5682272791614206427148) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731785) (lf 123154362794024) (lf 7453376415266868084784) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150611967044938924060) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893198023) (lf 1008916274136924232) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 111060070252556) (lf 8121147447) (lf 8121147447))) (node (node (lf 85231410240267290920763402) (lf 16644104312) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12013838485) (lf 1117018059967332392) (lf 12013838485) (lf 12013838485)) (node (lf 999920078253867162) (lf 9150639028225121796196) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 6272613643467817746454) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 12214255640) (lf 1318945) (lf 1318945)) (node (lf 35738356244535) (lf 9150666019036560490540) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604257418382426148) (lf 6272568599774962565128) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244351) (lf 7010528444612839030810) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7453223284083444187168) (lf 1335429)) (node (lf 123708011454621) (lf 1053947873035026456) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738221944865) (lf 8855337975369133785142) (lf 35738221944865) (lf 35738221944865)) (node (lf 127008828350631) (lf 7453223270889304653832) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155211) (lf 3473789) (lf 7305703377987562766374) (lf 1155211)) (node (lf 58827831894059) (lf 8486322014807327686684) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 9150620990736868098106) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 6051252709085342334988) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812127763) (lf 12214951990) (lf 13960151120) (lf 1812127763)) (node (lf 12819226795) (lf 900819985864507432) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 16643981398) (lf 132506252353743) (lf 132506252353743)) (node (lf 1007725) (lf 7453178241490100633620) (lf 1007725) (lf 1007725))) (node (node (lf 15944730714125) (lf 1080990363735162982) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505339063) (lf 8264979109117012951084) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232909938767) (lf 909815093914058784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391773) (lf 7453277321781414592534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 12349341728) (lf 2483101701)) (node (lf 11476983971) (lf 128649974693912) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 131407546245323) (lf 909828288926007304) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 774704907479523466) (lf 1105944) (lf 8781559997477323096102) (lf 774704907479523466)) (node (lf 8633913991695816810634) (lf 8633941003393546321948) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1053955576127045770) (lf 1035933474257289280) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1085498367919390896) (lf 6272640659568023879692) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10537312389) (lf 12886007872) (lf 7674755370644922777670) (lf 10537312389)) (node (lf 91882494649641645491159056) (lf 105558888153128) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 131956831289446) (lf 14698569875) (lf 14698569875)) (node (lf 15973728446) (lf 7453232284685629177876) (lf 15973728446) (lf 15973728446))) (node (node (lf 121506572181645) (lf 1026906483658555416) (lf 121506572181645) (lf 121506572181645)) (node (lf 136352328261814) (lf 8855337969871575646252) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321437) (lf 11812118576) (lf 15101321437) (lf 15101321437)) (node (lf 3457321) (lf 7674737329858134196246) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 114359947362336) (lf 13221666949)) (node (lf 15369281699) (lf 1117021358502264856) (lf 15369281699) (lf 15369281699)) (node (lf 6778560517) (lf 8043645209526441345082) (lf 6778560517) (lf 6778560517)) (node (lf 7315742765) (lf 130851011411976) (lf 7315742765) (lf 7315742765))) (node (node (lf 1302663) (lf 1026906486276390940) (lf 111062083518506) (lf 1302663)) (node (lf 90673421238057828838834188) (lf 1116978477548617756) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 9150620994035402981440) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 1071957875780075532) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 1138774) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405331) (lf 16643981352) (lf 3691405331) (lf 3691405331)) (node (lf 50033349713947) (lf 8855464095949909688410) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 8191264177221939052564) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 864785690750451736) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454634) (lf 8855419034664868462636) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 7231754255613330292744) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 7453205266386399789082) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3506547) (lf 104464611000356) (lf 40134926082057)) (node (lf 819750800901554310) (lf 7379472334386467536924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 56630687883331) (lf 1080966172667199546) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929871) (lf 6272568601973985820684) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5436088337) (lf 128651921014824) (lf 111062486171696) (lf 5436088337)) (node (lf 1062946280693858444) (lf 9150638988642703196188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 5682272796012252938260) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 131950455947350) (lf 87421711769747) (lf 87421711769747)) (node (lf 101167016476820) (lf 1080992560946429992) (lf 101167016476820) (lf 101167016476820)) (node (lf 1810525) (lf 792708309462679560) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 7231844335302459260950) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293661) (lf 1080963973643681816) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732417495893935505438) (lf 8264979114614571089974) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 125909316706469) (lf 7305586267904576503816) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 8781415875692177211418) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 7453232291282698944544) (lf 1335431)) (node (lf 1008911880453079196) (lf 1008916274136809496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1441187618913386528) (lf 123157516910646) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1108016365720846534) (lf 828753600028393480) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1155085) (lf 9059893259) (lf 12349390886) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 102265050841116) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027399365) (lf 109964048269376) (lf 14027399365) (lf 14027399365)) (node (lf 1974385) (lf 828750301761896460) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1035927979182309430) (lf 7674737351848366751806) (lf 12013707411)) (node (lf 16040583343) (lf 1080963973643681832) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 128657491050586) (lf 132506252353681) (lf 132506252353681)) (node (lf 892989) (lf 6272613642368306118676) (lf 892989) (lf 892989))) (node (node (lf 51129505521685) (lf 1117021359777448042) (lf 51129505521685) (lf 51129505521685)) (node (lf 105015642841239) (lf 8855274919476792344620) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195679) (lf 792724802137096230) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 891813891356016662) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 7305793446681575456800) (lf 4630618117)) (node (lf 15235113123) (lf 1117012562409111576) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 9150593966940080570422) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 104462731952136) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385041) (lf 123154362794008) (lf 7305703380186586021930) (lf 385041)) (node (lf 26941055131685) (lf 900805693153017884) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436432453) (lf 8634058116775067467840) (lf 5436432453) (lf 5436432453)) (node (lf 958563) (lf 828755799320117260) (lf 958563) (lf 958563))) (node (node (lf 30238650343447) (lf 1035933476740448320) (lf 122059079008326) (lf 30238650343447)) (node (lf 106114751766673) (lf 109956934729768) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641372183) (lf 136355548954736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7453277320681902964756) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 1116978477548142616) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 33539064487963) (lf 125355869110316) (lf 33539064487963) (lf 33539064487963)) (node (lf 123710025113761) (lf 1507445) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244331) (lf 111060741341206) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3342703) (lf 7305658340891777351716) (lf 73735)) (node (lf 15369281669) (lf 837755296490520604) (lf 15369281669) (lf 15369281669)) (node (lf 109964384813188) (lf 9150449853951027707962) (lf 109964384813188) (lf 109964384813188)) (node (lf 893029) (lf 6272559594774731063308) (lf 893029) (lf 893029))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 882806693846089776) (lf 1695903)) (node (lf 130304007577771) (lf 8412724189696705167388) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 119860189937736) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7305793435686459179020) (lf 1859763) (lf 1859763))) (node (node (lf 1261025489527685140) (lf 15033491552) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466515) (lf 1035947767908483112) (lf 1466515) (lf 1466515)) (node (lf 104576584816600607743361050) (lf 9150639022727563657306) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 122055723565076) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 981879282806915096) (lf 14966595743) (lf 14966595743)) (node (lf 855786745484361882) (lf 8634103141776224976940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 5682263782215928414216) (lf 15772475619) (lf 15772475619)) (node (lf 3522871) (lf 6272631660065350516762) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 107763145932836) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 8412490002516081475612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 8855419042361449857082) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503521126143666798638) (lf 7674521151578461880332) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 11879456909) (lf 837764098019508268) (lf 891820490707484740) (lf 11879456909)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 6510223439) (lf 9150566955237920948296) (lf 6510223439) (lf 6510223439)) (node (lf 2023607) (lf 828744804740546580) (lf 2023607) (lf 2023607))) (node (node (lf 120407060603027) (lf 1080983766665396314) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680279) (lf 7084369473998944649260) (lf 34638307680279) (lf 34638307680279)) (node (lf 794717) (lf 747674512212148236) (lf 794717) (lf 794717)) (node (lf 3211543) (lf 6272631657866327261206) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293649) (lf 1026922976333217816) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575607) (lf 7379562420672666271798) (lf 12953575607) (lf 12953575607)) (node (lf 125909249589412) (lf 5903651732698609958920) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506497) (lf 909828290133966874) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3277151) (lf 7674611234566125731872) (lf 1597579)) (node (lf 2617548835) (lf 704536) (lf 2617548835) (lf 2617548835)) (node (lf 106115288670369) (lf 131953610063926) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720617126) (lf 6494019600652427411464) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3020136461) (lf 85770966892568) (lf 7674728331454972461094) (lf 3020136461)) (node (lf 102815948431523) (lf 8633913981795782049820) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 12885606464) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13577312605488510795824) (lf 7453205258689818394636) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14161207443) (lf 12482723847) (lf 111063425695806) (lf 14161207443)) (node (lf 62125695672361) (lf 981886979388424232) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898670224) (lf 126458870415456) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1933532) (lf 7231844334202947633172) (lf 1933532) (lf 1933532))) (node (node (lf 88521223397517) (lf 774704900767711256) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070879) (lf 855777395541000234) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 7453340372176197894166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 107762877497376) (lf 9463472261)) (node (lf 55528357404707) (lf 1080987063388209176) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235342531) (lf 9150611981338590085174) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690218) (lf 7453376393276635529224) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187979) (lf 819740903416971292) (lf 12349423658) (lf 1187979)) (node (lf 33538124898341) (lf 119857237147676) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241787973) (lf 8486511185782886891584) (lf 6241787973) (lf 6241787973)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 13422911560) (lf 130855843250256) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 1117002666804314152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16644833480) (lf 1053968763756265558) (lf 16644833480) (lf 16644833480)) (node (lf 3293443) (lf 104463537258516) (lf 3293443) (lf 3293443))) (node (node (lf 2214846487) (lf 105557411561496) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 136350985551916) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101206689) (lf 936859781422514250) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 6051252716781923729434) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122439) (lf 3457393) (lf 7010528450110397169700) (lf 1122439)) (node (lf 30239724216359) (lf 1008892084880736284) (lf 30239724216359) (lf 30239724216359)) (node (lf 125357748953220) (lf 123157785346106) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726117) (lf 7305577262904345001996) (lf 15906726117) (lf 15906726117))) (node (node (lf 1140957193) (lf 105562444922920) (lf 7305766433879904206896) (lf 1140957193)) (node (lf 97318390243469) (lf 9150593952646429409308) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 128656283091016) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 7674737324360576057356) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 15704342539) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824099) (lf 1035951066443415592) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 9150666047623862812768) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260685) (lf 7010456384819777716246) (lf 3260685) (lf 3260685))) (node (node (lf 12819095703) (lf 1080958476085461016) (lf 12819095703) (lf 12819095703)) (node (lf 4362575917) (lf 8855473077860397006892) (lf 4362575917) (lf 4362575917)) (node (lf 15772442787) (lf 7453151213295266594824) (lf 15772442787) (lf 15772442787)) (node (lf 3473723) (lf 90170288537626) (lf 3473723) (lf 3473723)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 7674755351953225105444) (lf 900799099506311300)) (node (lf 26940786647049) (lf 9150359765465805717532) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177349128326) (lf 8634085135074296856634) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090831) (lf 6272586616372495335436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940553) (lf 94567060389932) (lf 1071964475802632260) (lf 14026940553)) (node (lf 4228243495) (lf 981879282806915112) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 8855491107652069310536) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161204) (lf 6051225691885624573972) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043492070650799079562) (lf 1053965467167572064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11437512784544503578646) (lf 8264961094718503436332) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 909809596355919894) (lf 14832853149) (lf 14832853149)) (node (lf 3424537) (lf 6272640665065582018582) (lf 3424537) (lf 3424537))) (node (node (lf 87046201075363972919820304) (lf 1116994970222805016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325103) (lf 8265006136212335362102) (lf 12819325103) (lf 12819325103)) (node (lf 61029808365639) (lf 6493974564656153624584) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 7674737332057157451802) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p37197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2607b92c6896b025425a52c780c60c1c06d524f838e022492752c586f247ea927c10f06f2493a961c299000a059a960c0c7068d4afe92887b68ecf02f43b3925100e91db63b680bca57b015c0a8813ea5771d8c05e52afa55e02f2434c88b10d21b3295cc43308ad4ade02b827b005e01c295ac3bd07d94ace92887caa56347a403c4477886611da914c15101ce09f417991fa865f1034197521d8b4a14228fdc0570eae20843d58265000a000c8fd475780ae1d5c3be922884d3487413452af8ed21fa642987e8a55b0ad419f52ab821e071404583bd06f2059c94792210f0d481600380bd240a1cda954c8210f754a9e03081e102894a96089926490071fb440152a38fd64a86410878aa53f1d9405e5207877a02f49038166a53b0c2c35547718ee204a294dd279082d4a6607b833ea52f11448b95295830e07e2949d25303f148561139214a523015c06f80a100e649443ae528f821e04f2149c3bd05254a362b885270b0e154a8f1c06323c54a2e0458292a5130a043d7887ca50f0f7c18e84168fb7222c3ed5285a4421e62941c8530f714a06050927f8f7620843b0527d81ee0b7c19f527b811e03dc16f923ea4f321e43f95277860e09ba37fc6ff24eb1c6c43b888b11111ebe43087aea4e7030c0679222a3c70c1c8f145238a4616aa40ac88b102949c61928410a4df48843db487990f621e291dc76b017946863d991a106551f66111923b23d51d36208874d0fb149b61078424a4d7109c934c0f523cd1dc63b888850ea1499e27280daa46303cc918526580c2077c1c68142a4c7106c07d8212a4c30a5492fc0bd240a1ed292ec8830f65496e079807aa4b3102419752578446181c135525590e61e9a929c79924a321cc3a9524580b609f4922524f80b202f490f8140a49b22543ec524b820649262df821aa48f1ed4912832ca48b00b4038475b910a1d6a8b5c6cd0e3645ac43352438ec61ecc05e8163053147ce36691f31065490607c923f809202a291ec08b00b6088c915923b852a48e63d29237910a1ed290ed21d0f4d48d61078426a467016c9155231811e00fc054522f8ece02f23ffc0bd08e21d9c43987fea45b1e8c91548018f562084400522b8446099a914c071000204f2913c0a106561d6c912c8850f91488e020807a8f9b1f3405e522190e61de290fc779243b21cc3b347cd8ed2466409e47418e821f328f3c08f0352479a90dc8830ee91cd602c8734a433016401780e702a2485e03891e9817a47a43a752158626018c1c5826ea427214c3c4521187160daa907c40903f148360e2813ca417220c3d15209910a1e12903c785240b22143b252038f2a07ea39ec0ed0e79480620484c90e7b07e405e91e90f29060604881808e73030c19f4735821e02f43b187650ece1cd439c873d0f2a1e143bc81fb02d2161c09f51ff8226050a8fec77b10a61ea28fdc13d00e21dd4441874ea3f307e48fbc1290f2e47d64428770a3e7225443351ed812647b28f8c7410f5547be01f807a9093222c42451ed861e0aba0c2c091030947ae1118264830b046c0c251e991061d8a8f3c04701514796031831323c7089c13751e180be02028efc0630626089c138485f8d3a1d1e3a3885ea3bb011424c51db81f601ea8ecc09103091f5e341872a8e971d2c3eb4233846208cc36d51d784b60df28eac6e30df9474e0af8198a387470c3ec474590f21d143f98410a3a307d420951cf86a20db23a6c74d0fdd4736114804904b1472e3f787cf912a1f3a8e4c6cb06fd471e09c837e90d721ac36651c58dde1caa3c0c599236d1d263a487808fc3206c41787e09027225440951c3912a21d28e0c101067d46fe2c081b4a37b154c366881710f621aa405c895101546ee1e883d306be0ab28dcd1b50db546de19e833501b546d601080230bc146ce11b8311055946c637681390a7146be18782aaa35b0c3415651ab8dfa16a4291c87910f620a228cc519018e148a8d4c00d0046115a115c22b04520f528d3c3d107aa024c114830f055946961fa83d0a347017c07e807aa2ff10ec8bf51a191061f1a8cfc4ed03c216828cec0c701ae08528cdc06508ed4666429877aa32f0d4c1b55195819a034c01351938e3620dc43d888c845b08ac11686daa3230194273847680fb017c081849d00f9463e07d918d83a6084a8c5c1190a61462627181d70b41461e07d918580be01ea10ec1130261085e10e80c3042d460e02f80fd00fd4606080841f068d45fe04a84e7095945f62de871ea2f7075c10a85b10e3d45e604a843522f1122e2708065091610cc23c449980be03fc24c807ca2f3137c256517789c2124c23b51758e361044444888b0fe145ce12b824f004d45c62b9870b094e19348b7c55122db1c6c409916b912a221a8b4c63122cf0c441575165845e0aaa315c70b0c9a129c31551638dba1bfc2f3916190ee20d64458834a2bf1c2c2b9865b22bb0b2c3e1c71b0f862184447515b8e1615cc2538556a2b3142c28980da8e031b743728700a2af048c0bf51558daa1b4430e8617062a09ba381c6dd0e05454e36e91518dce1c0262acc5507b20f845504c5595620f7462a514f99560f7c5de514d87c20f8c5d3514b95620f7c53e51498caa0c8435051478e1a0d341f383d907814516117830d04ed450e2b8870b0b0e149c2a8514184c60a0237ec6dd0df9) (ReplayFast.packedGroup 6 0x1324214846d222a019423b4465838a03a4111808904fa0bcc02d8c2d20620544232818908ff3cf423f923d052a17f43db87b510e622143a987650f9201c403c80bd065a00c423392f688ff0adc619447780b611dc23f874f0bfa220c916447780e201e4018848108ee444a232c151021e0714044805b02d21e1c3c28873110a1d4c3bc87a70eca1e5c0388079257a099c05e81fb006211942fe84fb247130b60e280e90446022413e82f300b603d4616814f1e7a11260d491e708920ad488e82950f6a22143b287c925c60cac873911a985b043c0e280e9044602241798c2d052a1edc4398753248a4adc79e8c3386d241b2616c0f501d2022404782b5056e49a48368f3d00924914054874f030e220c3c181688f130224616475784d230cc84890891c363f8c7c282f501160ef40e3810f02da4bcc3ab81670f12405c20681891e5e48fc967c7b5110a493e3f283eea47f022c17a829904421f9e1b490588f13061c04582f501ea1dec3c4844921551e263da88850fca1d94927477b8116023c14c829704420ad491f905888c31edc3da8873110a1de43b28461027d1d5e08781c701d20ef404582f50f0e1e143c48873110a214c3b987970f720a6414b800304420ad482c8757202e054420681f903120da479747578092023c07a926901523cbc0c3814f025105b608781c701d2015c1de808b05ea4c140b68167030e4c2c855875702a2405c07a84488eaf071c0748057077a022c17a928f0eea1dec3bc888310a621cc3a787570f721f9c14b831d25691d5e02b808b0eae20843dd92cf05314c2e98581410efa4bf697e83f2a617163c957d2af07e54c1602b808b0f0e1e2443988530ef21ee4947829702a2053c15a901724d23cba619c26918660de47db5303881a0fba980c089030e06a40b3810d1df130ce17f805b186637ec7f98fe91ec203a413e808b0446072c91491eb23f63f3c3d3814f10e63c3c3db9269056a0a52619c2ff0112071c61981c705fe023c85c8f8b1c4648a413e80e9203a47ec07a814f1e6a06a402380aaa5ff085c3ecc5bb0e3d11260eb85b5042909a622482690fb242448448e1b1fc63ac417a808b077a03a40e3802b05760a5c3da87bb110a20843b287e50ec202840c3818b202e493c85592ff081209aa97fc2f507dd493e02b82f525c642a41f790e788122ff62df82168fb30de497f8f6084d311243ec844917fa02240e382692122422475882f5077a0aec3cf829684d716d410b4269838e022402d82ff04d238a485c8f8f1d860ef4111810f01be00ac14c87b70f6a21cc442873b0f4e1d94003826b017a10a423685fd0992439c61ac06508fd09a617f81c7011209a4619c3bd04461fae14c879f8f6a22143f283f284d30bfc0e380890a963e2c7118eb9245209f4074901d260209a40e382ff01d209f48fd814f1e6a42f4914901d0056016c04490cd0fd616fc86592e30ec60da444190610f3e087c16382468fd743343f582ff00b6071c0448217030e30d492784c90b1213642678c33218e432c98381030922148261ac58f0b0e02f46198763260e220c61a875906420282980c2ff038e02242a584090fd64334134c1d70b6a09a42d047eb821e0bfc02d81c701120fc43f387eb10e620843bc876b028211862c780bc889342648708ff9218238d47cf8ed100b60bcc044822304fa03a40e2810f00560aec14a923d0f6e1ed42fe8873110a1cec3a987650f92001c03a80bd065a112423092f789fa48e688991150916446a5fed30517fa1f667f18dfb1fe63a2c7f4805b05fe09f404382bb0fb12ff69828089038e4c0c0e3808905fe2ff485c8f8f077a088c0878c2d82da30ae941829897fb0bfc5fe8409185609f497d90ce84d3016c26484ed09e209a4863860721a130ae0e380891c4637c41de92b5021e4a8c0b64bfd85fe071c0448bfd185648e413e92fb185a043c914901d0b6a085c0c381690f0a4a8644287e507e148e671183bd07a62fa2615c2ff00b6071c044840d185630b408792391c463ae480e80e90056075c2da82170436061c081816921961e1c3c28873110a1d4c3b2807509ea02f291cc2ff00b6071c04483bd254130b617f805b01123e2c73a83bd23d60aec91c829698570bfc0e3808904fa0c747118df1077a043c9804bfda5ee30ac5fe9307185a0c845be93098cc20baa983c67d0e5d4c169828fe306f23d82982c089038e4bfc981d09121123e1475882f5077a043c15d930182da0a5c941d2830f114bfe0e3808900b60bfc1bc8f8f1be23e2c73a827d01d20ef4111802b05760a643db87b50f7621cc44288210ea61d943e4876100e201d405e832d065602840f5848109921a5c27e8f711f66040c28e52fd90421faa97dc2ff00b6071c95a92fb23d54a868f5816d25421eaa97dc7a710e61f9a97cd0d904fa38ba97bc56d25eb1b4439652f3a12a4bc61bc8f98a347010c8d152ef91061e0a976c10b029a04f2975c09103ba4b5a974c4950c2d4b9e0e980daa5cb089c12c525fa4be0a628b3c09322cd4b8e07884cf01794b8601f91868ed31da405e52df8086461a96ec18702cd4aae02d92aaa5b7041427080daa5b3149c8b852d7820a4b5627180daa5a7050c00691daa5a3061c1095285a50a0802967c00300e109a613480bca59b0be48f544b1812a12c2965c33b01b5487e05e921f027d)) (q (ReplayFast.packedGroup 6 0x46ba256c095095902c604780b0815b023c056426f80c609ba257c095095d12ce04a84b284ef018c13b427380c609ca138c06304e109d603182748567024c15942ab81260aaa156c09305590abe04982ae8ea7024c8b242b181260ac239fc09322d111e60328478829701840a5408380be020a054c08f015102be04780ae828b01840a2407f80be01fa24cc09122ad05fe048817e82fb02440be41838122060a23dc06508f511f6032847c84d310ec8c840bd8086460a040c063228901ee134807b213243847fc90c100b60bcc0448223231240c40de80ed09323b4415d818b052a1ed43dd888510421d943b080bd014200a40158037010238d224cd0e1231240c47fc87ab1c6a08043e58f3c891f468414a432b856e41b41b490f4840303b40868153031200b43a9414780c21d5a03dc26900f608040a38ff31c52424485c8ec30112071c17f83bd0446037c14c87bb10421e2c24c90d90f8e40840c5922521863cdc160836920cd051e17a9189028e3f8c6fd8e8b1fd23f3c13e80870576088c14a873f0655051e17a8089038e123c0a38e231d724074074827d005610340c58785244e3cd4163906106d242f2873d29300e1051e17a80610446439c0a3524380b64adc0389241805648fe1b48eaa891f022417a90891c36405c75883bd01d2062c01582bb091d48e6074802d021a1d4a916cddf031e3742915c1d323ff01848ff420184d208047f99091217202240e383bd05fe088c14c87bb10421e2c0a19021244a1f2c79b5225811204340c48166828701840e98143001a0424055420180f609a41008fe92112388c0e39189203a10343c287cb1e69479e2ee80268f97044c3d9c061028d1e9e1b490608f0b03a40a98189252649123b1c0e90ea71dc4922420180f609a48f380610f0a1e9c6fd8fcf040248ac78744ff86d23f72197c0470f0d080620681c104fa03a4111805b01160bd40478153248a1d3c3a9888310e61d8c3d987990f9602f414a820103f20cbc15a82b709fe061c7ee924120011e9e03087a7244a48ae08981468f4f0bd40458223077a0a643da88850eca1edc43987a70ea61cec0e3805b021a1fac0c48e0501d209f401680bd2456001c03a84c90bfa10a4231848108f24102912c2f50116088c1de82990f6a22143f281c726063c8a3c2c08b05ea018470d8fe3202e03a40e383bd081a47ac79781130286030c92788850f0a1ed414c877b000a4b728f5c15303121e5c0fc51e7a31209a28edc0e9248946260e9814980c20522055c0f5011e1fac0c380aaa2db03d43c3c08f015501ee134806100f63fcc84890b90112071c1de82ff04460a643dd88210f161eac76184990f8e40840c587eb021a1e1c79b47c780c2074c0a14499811204240898167031e3cda03dc26905ea1f1c03d8fe90112126480e80ed081a1eac75c818b22da45de014804320c209e41639226a2db01843b54787a4e6050a3b5c76b1d7101ee24c87ab200a088c17a807b1d9240a407182bb0316430a03dc2f50446439c030878704f2050c061927300f61f2402187eb021a3cb2873c10902261fac3e4c7c90316062473047c99d3e063c791478785ea022c11183bd05321ed444287e5038e1e1c15d93031d3d1e1e17a808b077a0a643da88850f921edc43987a106563a7c07187872187022c1de82990f7620843b087eb00020282195c2f506551e1e74f818f1e460da43c3900e865703b4206832a985b0a543da87bb110a20843e487610656028420492d098570aec15b8eaa8fd7022c0e383bd1856059a3e3c2f521123f8c04581c7077a126480b80ed0f563ac415d818b052e1eec41087610f16439a3cbc08b0f361e5c42988850f721e1496147ab807e018492d473fa44a1ed224cc06103a64b4a247d281052d09a6134873f223d0206889805f01021264247911b099a44523c1d2df20d91d5e01f91da8e7f1cfc7f9909121723e3c04481c7077a0bfc11183790fd51cfe17a84490eae1e0c7f48f8b1d7202240e3810f06f21cfc3d1d06100861df602f876b80f6020407f849b2196130c861473f81c6016c02f821f04f20b1c01a82650f561e8c41088830ed61cfc3be87c7017a001c0a0832d085211ac27c90c722ee432a3c1c2f50116088c3c18f611cea071c1de80e305760a643db87bb10e620843d087610f1630b47b8818b21cf02840008166985b0aec11192df1ef609e43c3c035048d1e0e111808b05ea072c1bc87790f063a2c7e782bb081a0a5495087b48f070de40e582230116016c17a83bd021e0a643db87b50f7621cc44288210f4e1f943c591eb256a059c13c840d201e3a7c814818f06d23c8a3bcc3790446022c02d82f50ef23a2c15d82950f6e21cc3d391eb04f2461c0218fdc8ef30de40e5822301160bd41de87ea8eaf0bd402f90891fc63e14758808b038e0ef408782bb052e1eec410878b02ce062c0c790171e5e03ec911447f838e016c1bc928e88cb16dc8c44449807e03cc8c2426984d21d5c84c90e11ff2430471a8f9f00b60bcc13e808921ea088c07481c508ca05440a790311e7a03d4224446588ca07140748223011209f4179805b0ef211fa3bac10f038a03a4044874f0ea6220c43987750f061ecc3cc92bd02ce0a540fd83b9057a450c2b8916c8ef3043c0748223011209f4179805b005a49143a788830e661e8c921800704ce) (q (ReplayFast.packedGroup 6 0x75411182f101160a5424792450f6e102492a821b04ca0dd471787711c863b0c8be47718d32392418b8771080d4a3e33b8e48a51b0a54247924525521d8401a900f04920da4814525783be47fa124ce9f0f92495c79141939ba248b492b8dde806b0a543db87a1230600d40c881930492194485c52818ff21c6a93bc5110d65498e0ea914ca4b707541095169811645a424782bb1d55495e01980a0a49f49a40d482b5091e1024109524788923812922c2f1248e0a5291ec4c90ce6036c18b904ca433088c17882b724320a52914c4cf09a2489e72287271c9148967f9871ea433088c3db87a12431488e08e836ca3fb38a48fe87c6a43b0c5c06d52198072091a906c811101147be3b78128a3d70e348f4c1df029146ce050875d0ee604a28d7c8130b1215428d6c1bd031200b4873477581f202b2145c10f02a206f4178874f25de05a40b3828b0ee94686110802f23230a5495f807089f713ec0fd5189938e4c244dc5183806a08848bbc0a124fe0a528b4c08b056e088424751578426453610d8581036d43861c68148a1731c6c3fc8412887310e421b86da9fe70124761c2e501591dc61b183d486571dc4038416d8f6e1e84123407b80f60dd40b6832b1fe51de607d876b808246121f8c18f07490cae195816d0ef20fc4860876b21792236443882d0b511dae75c901d081a3fa40c5888d20c21dac7118ec321c11dae75c901d081a3fa40c580e301120bcc02f91770ed52236179827901c600d4163888c87e31de40b682f3065601ec1ba822321721ee43f4914d07e23fe28a6c16d00f60dd411182f3065642e43db925504ca09e43dc87e90ef2455c814914d21e9455e8ab911f01c60aec833888f081a1f248b2c369201d455e74f8ed1229b103483350b9852a42e415d8e8a8ef31de4867514ba3d2476a870c3691e691de60b682f3065601ec1ba82230ef2438474582bb052a1edc92a826504f209f47ee92df1bf5438611182f321721edc3dc92550fd2099413c827d21c21e0c71a50e184fa09e4111906708120c7419190e11ba2383c97c888f06d248b2870d18f230e061c021888f1d551de60b6822305e60cac03d837521c23fe47458f6105761de414a8dfb0f6e09f48a2d2551c51438611182f321721ee43f4911f05e60ef40e383f2a1730a6414a83bd05763b42195c16d00f60cac1ba8ff3a1c23fcc0e390b921870ef417d82230ef50cae19590ce912b12042a34891856a02b2400c047035245b2195c16d05e6112403d8375044620044488e351ff240c413e82011c523cf43d2923706560a52448c22305e60dd4448827d1c0a37ec20683bd20ce1f9614c92370fc9224611182f306ea38a43d287a9246e1fa414c83bd07e33f3c20681c107e1200611182f306ea03d44008e3504fa38a43d29237052a0ad415b879f20d9200611182f306ea200413c827d1c1e37ec024916d035202ac0868dde900303d411182f31c521e9491b8299052a0ef415a82b71fba1e7e02480ac8ef71e7c14c43a5821a1faa1cec39d0da60e9214bc80108e105b603d83751fc642648449091077a0bec0e3816d1d620aec3cf829682db3f8c84c81c721120bec1de909100f60dd42248e1b01d205b480b840d07da22443f28f2f246e0a64110905906d242520b6cfe302da3e140e981c7077a1dec44a81a91e5d22567f183bd038e05b47c281d3112a1dee07a82fb04261dec20487b90fd20fb244acfe3021a071c17d83bd030e059c97e878a9127073c9854891837a47aa230c1cd08c11cd60e48734891f0bc4247488f85f6430a446c087244d222e0df92188fd70bec3f5429381160a4a444c4cf2439221602e92569107021c948487b837e4bb2439c0fd23dd21c603292da90d706fc914486185f248f203ac05700e901c602b807080ef015c03b407380ae01ca03cc05700f118b6384862c8c531c2431446278e12189a2aac70b0aa9154638585508bd31b7c2f441678112059a132c05b04c90a56045829482d302240b4447180ba11c2050c087014105ae044816a84cf016c133414180b2050209fc059027d04f602c813c8533022c14c43c18e1a0f022abc70b0aad154e3858552878b1c341e243c38e1a0f0a14bc08b052d215e8a6914a8bd71b7c2f545e58dbe17922f3c6df0bcd21560309222909b21ec435484190f62102407c87b101d1f4e43d87d28eff21ec3bf483790f620da417c88b10e110c644584308f83222c3e0478f91161e3a39dc8730e751e8643987a08ee721cc3b947fb91064aea399c8830e651fe63fd87f88fc71fec3f147c58ff61f123d8c7fb0f6120b6417882c903720bc40d4811905e2042402c82f10091e4e4178792908f2184426484390c2210a41cc86110711d0e44a8742907b225442347ed912a20f2295c7ed0a55214e3f6885690471fb441148219042215240fc853103d1e6e429879a8e6f221439b471b91261c6a443c8910e3521c6444871a90df221c38d486d911e1c6a433c88d0e351b3643886cc901321bc36647fd90da1b323a1c8670d9914ae404852a88631ff421840078e86001a39dc73b000d1cde39b80068e671ccc00350e781ce015c8735067877a071c17d83ec9d87015c0de80e902a609f4016818921cd38a602d92cc8f8f043c02c920c8f77018c93b47b58e164a323d5c1d524c51e1604991b28ecb024c8d647578126) (ReplayFast.packedGroup 6 0xa5492285fd0f6e19cc72487271c8a136471f848b092238e423c803d08521cea761c08f0446016c178808b1b1e36fe91d92a9052a0adc8b44d8f8992133c26684d11c8a38fc72481e300ca48726c6c047230930b68fb81fa985706f43dc923724261e6c94f816903f613242a585890b4639143cfc1e30b411e7691b9229253d10c62648f4d099e13447a78f5303c648720c9c1bd04460bc40c980c301e603e46ef8e43031204348b683b108621d060a690e11be110c606180c501da06f402d82f1011610c4203840903f21e5413587fb0d32133c913443186ea0e348fe8df084d7030c06282f10f3a1e543a092592391064e11182f1032610c4135448f9d86101a218c22305e21edc92a826506ea11246ef814d23d237c20c9c22305e2064c135c295056e0ad4224879f1c1d064e07681bd00b60bc404587b9246e484c3cd929f0892377c0c4810d03f605a490c85891c1e39147f987270c82271a0c8d0ad04460bc403d803504f206440c98e9f201e40a415d80e3052a4aa43b083690491064e13e82790446064c3bc8e0f06d24be20c9c2f103263b2479d82bb01c6063c019917683270bc4135829525521d840c980e31dcd064e0c9918725be1eac01484311d5509ae15d8c2b25be37420c8c27d248e09f413c81d501ea064420d84490426383c0d6922483234b8497c415b8352084a0a0c35307a900d6856822305e2022c03d83e5006a03a40a0815b1b1a363c74f82bb00560a54247924525521d8405086530af6064485c415b828200d4856807b02b6031408180e904460bc4616826b220e3b2415d802b052a49143db92510a0601d2135d16503aa03a411182f101160f9420d92a523921d643a7826b057600ac050848f248a01d4329857b0322140c2098dbd1b7e4a02135c1d50446016c0458ee31cea0714087826b0762101c1ba8e2923e248ec3d4c4cf09a21ea4772426b81160a643dc923724264a7c0b384cf030e09ac772516584460bc491c8ec90576459492e8294a473075411182f1083647248b28e61029e438473a51658e9e1d6407482bb005602849228075031e140c7a64c2d81d2088c1788c2d22c94826038802b1d9130b640181d501d20bc420d91c90e9e01c49208c2ca393088c905925d2323099414c83750762101a616c0e923b601c40158e6082b7050401a90ad00f630b40ad51659d920aec0159190985b0754074822305e21dc46168ec903aa088c02d808b08364a9410d8e750b4607142df85b51dc63b94267923b0ed247c440f82650272164a616c22303aa1dc44018eab06d23b223d4c7271dd1056e8568223006a01ec0ea87710282056c764477181d20bc404582bb005630b2218c1870141056e0ea841b22ad050601a80e9215a01ec218815b23923c8c814814101f21dc482347a58a961ea23b8d2a51ee207148b2822300b60bc40458295248a48dc34c8771253d0506218807b215a00d40ad91c91e464a947b881c50282035c0f187a520911ea60c381688f4b011c07480ad0446016c178808b056a0a5492292370d2e4a7c26c84cf2082411c2c7c4910a3905069528f71021e071402380e90446016c178808b24720dd471487a50f5247c49049237233248ec14a814109920ad4054818702d2152c2c790490e4e168482685b309a2411a91cd2a51ee2023c074832f030e48e48b2c2b722c948e608781c50446016c178808b10c20a5424792450f7248dc2049213253e059c91e83b101a2101a8e4c14f1ee247ac814415b886200d40ad91c92051488e2159040a393200c8b2516d82ce4a0c14c415b886200d4401900f009203a4856822300b60bc4045807b1e4604348ed802d0e9e1d4492e91f5052a0a6415a8129030e056c05487fb01f23d1e82384d10ee3133c8268727209110c601a80e9215a088c045807b03aa03d43b88431249e3cec0a78f9903aa488c1cb836c886303d40ea841b0436084c2c0843101ea48922e6c1c5253e133c2da8f4e8863075407a841b042606a411182f108621d3c905925d04ca0a541ba82b71e5a053c0a48f7a8863075407a841b042606a410d85bf01d20f947a3810d005a053c03a916d091210c415b90e11ef510c6111805b05e2022c4308295248a1edc92a873b04ca173423186eb0d32182441f884508621d2c8e4516da43241fa7a3c0e904463cb47a682b7005e218492280750bfa1a642408489090e3d4c7a08f4709de36d621984788ee31dc48b68db4a447488c0a5516d809220048b68f3b030e48e26dac77120d6200e07482f1056e46823b8c0f503aa106c10d82130b02061c0d4922502db05b415b92391e5905b6074822305e2468414a8f2d0f6e49448ed4035a15a088c178808b00f60f943b880351b1a363c74f82bb01c64a3201ac03501e2038c6e88ee323ba05b476c4471900611c20b6c22305e24b7c6158eab052a00f40b6403584460bc404583e51b6a37446b88d7305760a54247924525521d840c98035252738bc8b4c3691c1d36d61f280fb252636d402191849b6b088c1789169185649146d98db51d9200d4835529381f6088c17892df0f5630ac0c3829525521d848c280290082028473092191d551dc63b89246a52313348205145a28a1eda3b8c07b0ee203c42248e431c5e03d40ea841b24913b0e18b87288ee303d403d90ad089220046ef92191c1e0124448804901ea)))) (q (q (ReplayFast.packedGroup 6 0x4bca6d1cda3067d388e32089fa9b7f16f46d1c2e30e3d36860f184069b2b36543a780710002000c3f54d95877a0bec977925d1116001414c4d9381ee224602487a291170ef40e3816690d70cfc1a388618cca0bb2401c77d00691e9e17086430dae0db23d2c30903c64b5a3d1c2df01591e76098811706d51df602f88728ee310e422d47638056062c873475b89da30d23a0c4ed08f916de2e88642806b00d4885446f83be103e08981448593494c0fd42bda20e124c8804035806a43ba145c2c1230508066df8128832300ac06f917680f7063c086802b01be0caa01ac03500f642b40c89005057a080475c828b02a6054479a92a51f150a2e015818b1b42368c13e81bd01da439c038840f0e9e1d443aa92ef0eb647d43cd80a103f60b242bb871b0fc60a2c79a92a51f16043c435914702cd0a2e086812884030bcc111820100560a2a100c27d040239849528e7502a2200c91f42bd857a3ae4711846f0b6e3e2c932800d0ef916de0a68f3500821df2237c2bd1d72388c23782790f4511be15e8eb90316079c75c899d0362462416387a6857b0af423785b71dce00cc7a892a51f6d1cde9528e608b6f11bc07682f3029a16dc6e88ddf0576062c8c191688b6f00a4773803723c2126c89344fd89364782237c2f3044611ba15ec223037a022407682f300b611bc27e82bd1dce0aec0c58033006e0a543dc92370f364a7c0fd84f71ea24a947d291dd1f6513f602d82f3044611bc00081bd011203b477382bb03160a543db87b9246e4884909879b253e04fc0b481fb08c2149c2b9855109ee122e40988250b5111be1458ee6857b37446f88033254a377a145c0ed03160aec8bb4191a15a0bcc01a807b03223fa47458fcf04460aec07181d5052a1edc928828b1bf609f40158075248a140c3b8810320010a2e96f87ab1fba061c8c141918322433a01ac03521dd09ae270919a81e30d8c36d4035889201ec01a90891fd2388c179808904fa03a40788f35254a3e2c0e2810f100240743d3815100b6087c95b802f11161d3c3a887370992486c9058429027e099c23785fd186a431a078cfe9021a00b4078901d0312054c3b140f181e2432c07c8fe9021a03a404482f300b6023c0ea841b032e3e2c0e2814f23b61d3c97787fb04d6434426e90cd0b6e11943d2821884d7132418b80db00ca1c9c86384d9219903c60748fe901120bcc02d80f1203a06f40a991db0e9e1fec26884cf21a21c9c86640f181d23fa404482f300b6023c07a80f1032e3e2c0e2814f2295065e0ea90e081e3122c2668065218d00d6224807b215a016c111803501e209e413e8e0f1bf606441b4819684cb0b9438f41ff81f206bc3c341979bbe065c0a691eb1be1065e1788dfb1bbe062408680ed1c1e012407c808b18564592078c03501f242b4224807b07ca3b0c07892028327493443740f1806a03e476190ad00f6064c7a992a501e205b60a88fb681e3011c0de80f9112203b407c822300b60bc40458295248a1edc91b869724a24a7c03c84c90902147201ad0ad0446016c224807b01e2030c06e80f5006a09e413e8e0f1bf6390c702816d06d2377a0b6c1bd03121d04178808b0f3a0a5418e81f90f2a48a43fd403581e203d4856844900f600d40b68d851b0e37ec800921d01ba030c062822305e20f940a991db0e9e1d54905925d23921e6c1329233052a0a6420486eb05720af41a683c30fba49343e9886f06fe169c0cb81bf03fd05b607880f5006a42b403d8193037a0374111805b02da4a9427e816d254a011c06e886104d6489c0c3836910063dec6c98d95051601c403c80310902121c83992b920f1489e15a91f7808e02c27f9c8530ced09ae401836920fd05b60618ff302da054c0a890e11df105b60de80dd0446016c178808b02da47dc15a922704d607ec27b8501256109ae06e805b05e2022c3ca826b09f21fea913c049030e02c201ac0351f9d21860de80ed0446016c178808b052a21848fb87b7246e17f4928929f00f21324233848108fa44ba7f9c2011e9903c6856822300b60bc40458449011e01ec7f9827904fa383c6fd8e43009206440de80f11b1e48ec9549164a44b08b412c4ff3a15a112403d83e51d863fcc901cdfb2406487678792a51ec2054440184fea407088c1788153005a476c401874f0ea23f74905925d23ea01241329233052a0a6437582b505720d3405483c3030e1f7409487d302160dfa7f9cec3215a01ec0c98ff3001a011c024926502da054c0a88ef89fe706f4076822300b63fcc952920309fb05447d984fd24330da47bd44fd85e2022c15b802f052a49143db923724a24a7c27e8074a407088c02d8369100606f4076907f112247de178808b052a49143db923724a24a7c27e80789fe73fcc0a9815123d63be27f9c1bd01da088c178808b011e22947f9916591220a527f9c05b0f6e48dc928929f23b610c20b6c80302da06247964f5384023d42761d0ad089201ec01a8dfb1f9e075420d82131002061c78790e1005a3d840a7810b0ec536fe90d876e9b1b1fec901448b899e122c0f190cc8917132426880db062e43420c9c191215a01ec0c9848b01e603e472180ed037a088c02d82f1011648a46df448b80f642b40c881931b1a03b40de822300b60bc40458dbf1d86390c9528df1021e45a4264822300b60bc404582b710c2) (ReplayFast.packedGroup 6 0x3e7c1de8d950532061c3db9251256e01c47bd802b235d11ae448906c80f70be471191fb06f243d4087846b20da2244768807b06d23cf2235c2f923f60de4111808b00b600bc95b874f2436482c3fd8733027e48cc264842908d617f461a9114a35f49ec73a518988c2124e15a82df234241b2230c047015900de8568035092600dc6fd80fd08c23d8405e8ff68f571a34394446181fa0c243d580fd00be0c2417c82230116016c230833f068e0ad433282950f6e48dc910929f09924624900900303c6439c7e78f0f235e0dd443d520189ba133c80386a7200146be7878fcf01b6101c04783d51d1606c436b81952333190c469518981fa017c18481d523111eae0df8fcf083a3fdc3d591870f2e029c19f518981b6002c8c350e781fa1daa230c4191fed00de17c8223006e030c07e80f7020204146e88e051c86062c0de8461219b37c471792a5071a377c1d8810d22d911860de830905f2088c045805b021e45b41d88461080e0dd43e3919924521da2230c4191c5d00de01b8461185737c48f58e2e88c338bc087830905f2088c045805b083211846e88d8f1c0a062c6154d8f883207546b9d2d10eed118620c810f06120be4111808b00b611847028d73185730ac39a4d7388321184702808f038a0be4111808b00b643340c482b505c6377c14a8047246e4a7c6c78e4310ab07fc38f4461838a0c2417c82230116016c3bb818708c21e9e873929e8e6b35cc19f446183aa023c18484c901b60af60048786806f0c242308097231200dc0ef80bd057a21540d88735037a40a239ac2f90516017c111808b00b641ac02190290e6a1e540fc8409067e0ad43d3829511a648dc06d84c9253d1cd6045925d0ff60a5426482b501b60d0c00e88d304b219742db42bda31a02f6932800d230900de8c482f90446016c8bb8037231a0a2c39a81e31f3241ac05e902905f2022c15e4735a312016c11182f922ee00dc8c6805f0e6a467e00591848e6b45dc18482f90446022c02d80db09921fec94f8795246e0a6414a83b1056a1cd419f920f1ee146462e885f2a31b062c8144037812e0c2404584190ed60cfc3e482b5052a1ee491b92a90f364a7c3b08249014207ec019803709ee3d048ee8f4ca313025c3cbc41d06124b7c435446185f2088c3cb84610efa3a7c0de88550f923984086916d07623b241c6c1df061210641c68406a3071974772c67d0c81118617c822300b645dc2248e751d92043c184808b08320cfc15a82950f6e48843e383750ed61f248b6846107623684772473585f2022c02d80db099248bc91087c706ea460c81442bda2121cd426784d90579460e06d9201080d11863dc9213021e11840b45177837a07147b847978f2e051c7649187001a49928b4c2f90446022c02d922f247649549549190a2cb072488447978f2e061c3bb914ba5c239d23bbc1d5083a0c2417c8223038a043c8b683b1080e0dd43bb87c68f2f075418487ab1f320be4111805b038a1e5c76447778eee439e19f92371ae70ad414a479780be022c047923101b60ad42649260892742b417c82230116016c01a849301fa03dc08081051bf638d47028dd1224e390c1de818b0f2e0a640fd923709ee4a7a249c493200935c602d887b0072042c1004783883e3fda249d0ad05f2088c045805b006a124c3c1912721ce452c6b88d731c6a38141de87eb111e1e5c14c811105860b140fd87b9246e15dc909929f10de46bc0b5514b85f20a2c8a591a320d9452e17c828b04460fc4955914b10aa468c796514ba3463dea873c09705f2088c0c587c91c0a40c41de82990f6e488423f88551ee11e0e17c822310061e0c71a83bd038e0fc495582991bbe37c43dc922b0fd23cd61ba83f29c930c2c19f478385f20a2c3c1822307e2468c3bc8f2c9007025c17c8223030e063c2c48e35245a0ef414c87b70f7248843f4847f1d8646346f845898b121de479e458985f2088c1de82990f6e1ee491087e908fe16248c7841f1d863cea2c4c7791df1124e85682f90446022c02d803509263cd489388031c6a374470283bd2556023c3cb82991be207ec3dc923700c2168c909929f02d613242a585891c8a07848cf80db1c7e0c2c26d8e48900742b4111880321cd3cd624990ad05f2088c01a914b1c6a37441de87eb25560a640868df10f72377c0e987e903523cd28a5c493215a088c97090e79da21fac955810d1cea215473050c7a1ea088c833c7eb021a3cea249c035215a061c24990671ba238140c4832f1bbd419e17c82230efa439c7684493892642b417c82230116016c8338e351ba20ef40e3808f05321edc91b9221253e11fc2648df100c24b9a833d0ad05f2088c045805b00be4b8476883bd038e0a643db923724424a7c23f84c91cea074c06d83d31159388e0e381c51f3d124e0c390ad006a0c2c86384931c6a37441de90cd05c60f4c7114493a24e0c2c17c82230116016c833914b1da23ba43e483bd00820a6491b929f09b63b74249807ea0cf0c2c17c822300b6452c8338ee2a297061c8655127838e06f481850e78f920ef442a82991cea1edc868d22108fd43360c392310152381402381891bbd431e01a90c701aa084a865c03f0f0d431e198841f1d9248c4717506781163b4477483bd038e134492f501d8d521c7a7a9c41d24b53cd61098ec38812107c83383752456)) (q (ReplayFast.packedGroup 6 0x214605c80b701ba1edc4288295056a0d1434b86a7251d36f671781d5083a065c6b98df0828f213440b855080f300dc01a814700f236f48738dd101c238126dec03511231df4723473786ea1eca161c3d3137901e60a38035215a00dc05b80dd058601e42c4c7791c5d01e605b80dd21ce107c71a8dd111220ef407281d31c86086c1e9917d00f227ea161c127012e06a42c487371c5d051e8568223006e02dc06e8035028e30cc161877d1b67365408687eb1da203848184d959e46038473042c3a15a00d401b80dd016e051c16190c6900743d411187a2858742b41118035006e037405b81471866107c40192e10586074c8a64c339c6a0e946ef4803816e2244970911f04464aac23542c381ba020c20f8223016e0b0c39b8213042e0fc407280d5223613de2888346828f051c3e4877d09e9051e0c388030e6e13dc76481471c5d13de11184f711211cde11182bf11224b8476887371ce922461118e351be21cde1de847f24de0a622d8d145053113de7649231056a0a543db90f521a23e6227acddf03123812195c37923f90b0e2c48dde82c31a1c39440bb883e074c8ab407b86a20daa01bc037219d01e6330865d069100de8568035006e01ec802830905f2088c03c81bb037a07240e2816104f60b0c05d906b205244247648101083a0cfc15a82e103221c7c0c385b1043102ee03c81bd038a058413d82c3039202ec18482f90446106419591771d3e4124233838d03220ec415a872705320d0482687bd0d2e3fca195c41900f206f40e2816104f60b0c0dd830902020cfc15a90e104460be473a8d950322063c77c42c3858630ca0b0c079039206f417c82230116016c27a832b1d3e412401580710e9e482c92e9233053217f40b087330e4e10a482686070eb64102195c4f5065601e40dd830905f2107471144f5865601e461981bd03760c2417c92b70e9e472420e9028865701e40e281bd03760c2417c841923921d3c95b8071005600b416187371ce90b0e20c830924fa3dec0cb900e80f30be4111805b065601e413d910b07ca0c6444880c3020a3b743d48db30056062c27a819100e60b0c162874f0eaa49743cd829903f207ec38684f70aee36f48ba4edd88320c24045923b245e4aa4910829907620e3420383750f8e3eda27ac891020a030c20c83090f5236cc0c584f51dba41cc0868fb322da0ec41c65073821e45b41d8840723de0dd490d887a9dbb41fc1b48f4c9b6704140808f468f531ea4771489188320c2419f82b51dce06440c388910316412a448c41924b501e61958edd00f11d8e3a784cf0ff501e611182f900f20a54448829907ca1c341dc92090eaa1e6c18c8ec920521d8c162818b03f615dc6d991749dbb0cac448830905f210740ea8e23a3921d3c904489184460be403c8295056a0a641d8830908320e3419f80c32392101c3a7837500e247f40158e7486570c2471188910eaa1e6c195827b09f6102420c906b20524a5493d432b85f222443a7822324ba0a5415a8edd205241cc1958f3aa0e703dc2304f3580c2077c06d4edd91221d3c17c822324ba0a5415a80f70612106419f489181ee0c2495b84fb083222448354e2386120be420e81d51c461d3c8e48ed984f613ea711c41d06124adc27d4c339b2641aa27dd27d210101ee8028037215a00d403d80f70202041488f912705f2088c045805b077a0a643db87b9246e01e492892130f364a7c13d84671116000408680731866388c1b4902909f6441a711d00f09f641fa619cf2309f63d32233ced90f9101ee01a807b0376071c0e4912721ea447420f85b5043501ee88f8035215a00dc03d827b08ce0be4111808b00b60ef414c87b70f7248dc92892130f364a7c2648c331c463b64445800100e612048408369205207ec28085a30a36441a76cced906d246347644ed99d56062c8074e238f92222c000810d00e63c8c24081fb0a02168c28d8f4c986742b417c8223077a0a643db922108fe1ee43f48035006e01ec13d8467186636546dacf352455365613d8f7b06d23e62619c46b03a61e8c20f914d057d1e8e8d78ec8857f074c15f446d9d560fc4796446b9cea0fc477c446788d60be411183bd05321edc3dc9221242611fc7db846708da222c0868f51008e1e8c840449383c2052a236c18724f6403c0c4832f1e59119e2338187111604340d48f5088cf074c93d906b057f107c109407b80f6071c88f407ba15a00dc17c822300f601e414c83bd223d01e617c808b00b61edc91b925124aa4a7c038807924661324018802b0902119c2fe8ed91b6a3b7203dc035215a00dc03d907321ea41cc17c849308da40c46ca813306320cac79e89bf18660be411191a1256e0afc3a7920b24ba38a491982990dd60efc1bf8477a3961042195c10d005a0624195446d80c20be4111808b00b649a479e810d005a01c43a7920b0ff61ccc91984c9085211b423b91149b2b102471190791b2a3b443b190309b2b0be411183bd1b2a0a643e487b724a201c401592431d9141e620482f920e640c48d691891e7941ce17c82230116016c1de8d950532061c3db923724f6494492a929f256e01c403c9233099200c424084670bfa41cc6da90789c47102420f8e2321ea088c97d83751d9248ac8d7c3f11e75388e20f889121ea0be411183bd053241ac3db9251256d01ee17c822300f6) (q (ReplayFast.packedGroup 6 0x3a2c0ca828a817b468c17c822300b602f422487c908fd02f68d180fd00be022c43991850f92002c014839307e20c2420c80bd067e45dc15a8295246e4aa494f876108620924050814d1ce904ae03c82f9044600d4080812b03921de46fd87770fca0be4111805b011606ec0ea81d303ae38d46f88e45087f0ef41c2c10f06f2224c3c441c98202088c0e48dfb070a061c619841d08c50e161c28e2e83930be48d1843f1fba07240c3828b25c23a2a0e4c1c91fed10fe8d182f90446119c0c3843e89ef1bdc394443f82024b843cb843e88cf040423381c98202107c10982170106035427b412b806a040403c82f90446016c09587791bf6390c0e487770fcb084c0c381a91ba20a2c9494777883a38d427dc3bd0fca3b0a23fcec9051641aa095c03500f204ac717803500f204ac7fb803500f204ac080847f0892200c20e926288ff0404233c4491ea6200a095c2f908ce37ec8d192e102563f7474581870515119e20f80b902020be4111805b0116119c0e482130436061c619830923d637c40e285b51c8a11b626787a6839306ec0ea81d71c6a072472244678202468c97087970256061c21fc39307e33b44145906c87271fac236810d05163982095c10125c2468c20f821301aa21aa05cc2231c8640047a6810125c21e5c77183f1223501e601b80351fc601e470d80570256405c073815302a242547978f8502264a949539099215602e426484cf09b242a485184910f66466c1c4c38907260cae21f843d0db502e680b81bd016e001411080b920b2061c93d8466825701e470d8037006a04ac07580df21523ac41958f2f073749a402382e310a90cae080814f212a3e1420f82c383a64922095d095006a00dc03c8e1b02563cbc08080571fc6107c1618eb1065642a41c2818707364264231c1d524910e6e17d828b0fcd0e1620f8bfc865701e470d8035006e3f8c02b812b1e5e0b0c758841f02020cac18481d50436084c2c081870e3e0e1482c82e1067d0e16184828b05fa42bc352918086570b0c758841f020242643f381c705f6088414580b7030e133c10981d721550b0e20f810124d206a40ad82e305be45ec1098217213245f482c90ab037642a411081c9899e02da095c10100ae3f8c086814f212a3e1420f81d3057e086c0c385bf0b6a42a485581c9099e02e487090988173022c17d920680f300d48738078816f022c17d83bd24bd01e601a80372346416411080fd1fc63cbc0868079202e05340c490951f0a1fac05e909880f300d48d190591e5e3f8c11080fd25c23ac41f88797213101de0958890806f433c01b90048073011c0958854806f00dc01c80df1dce00dc01c80e701ba42b401a8077016e01e405c904a816f09ec195926905be420203cc077006e00e407580e7215a02dc01a807920620ef41614079844649a40d482b505c60a543db922124aa38a41ba922b00f202cc97990f48167107c8be821680f3446c23f8fb280ef00dc01c80e7215a00d403c807704f602cc195cd93201d02ce184841d09f501de073904b01d602d405b80dd01663cec883830903aa023c43880b7083a47243a7802d00ee12040868223016a037419581870eee45b47cc83b12202101c242839b072e214487c432b83aa107406e85bf043102ce20e830903aa47243a7808f032e02cc016807706560e140c38462870b0c240ea808f10e21204086841d04461ddc8b68fad076212142038fa5071e0e14428c04b08f310e422b44638612075420e8219068e1a9c354850f0c8223bc06d432b832e075420e8d731f6502ce0ea841d1ae63be203cc037007203ac07390ad044602cc05a80b700b600d403c90311e46411c1de810d005a0a648b687b7030e494492a873b24f610a4807827b00ee48cc24084630bfa11e48204079807242b41118037016a02dc06e803500f209ec19590f51e7641ac1de810d24f6061c8b6432b865604344288d9320d9214611183bd05321edc910847f0fd6061c93d82bf1ef50cae6c98f2c80f300dc01c80eb016602dc06e90ad006a01e41958f3b021a00b487a822300b60ef414c87b724a2495439d8077246610a424084630bfa11e4880432b81ba02dc0758079083e0cac0e9821b22fa0b8c35483488287088c1de814305320dd48a2432b81ba02dc075807901660cac086802d10a2447a448c1ad0e3d2146111805b077a0a643db92512442495439d807708fe48cc214848108c617f47d6847989c211e2195cf3d06563be203cc22322363d341de810d05321fac3db8187244211fc7d982bf220d00e6802803701ba42b401a8079007222448738dd101c2381471792a51b1e37c20adc1d502b504ae17180ac817306a47a9403981ba00e405c922d1ba203847028777185502e605c812b0ce91ef63de80e101de3b8a3dece9f01ca411a33acec901c240a2095c0b901ba10740ea812b229a463a095c1d5083a037496887771f3102e61848223017202dc06e8419017a1e5c1a3833f0f9236540d88697056a199408682950f6e1ef43b9922110a6214409580e101de39d477187c70d4e098c33a8ee882573a7c019812a90a33b94531403981ba1df46ef8dbd09ea38bc06e80b7016a02cc6de8e0501de390c086822322da0ec4184805b083247ac93e8df11c1e35c401c8375080e035c0f18e4510a2488439d813f085214dc71f84912335) (ReplayFast.packedGroup 6 0x414111805b08c602dc264838502a23ed426e84d91f723eb4353858e870b0ef417c822300b6022c7b88385209105ae03b9127006a00dc03c80bd039e0fb40b581e108c611ac0a881e11f6d0a2e2ef91e682d70e4c271912705f2088c23183bd05321ee490987e908d616cc1f781eb02d6152c2d041cf85f2088c02d808b039e0c2420580c30376077c0f1828b02a23e643b0843e85170c24045828b205210fe91d84190b79102e0e783ed0816103c18482f90446016c0459177209605447d98f990ec23ed420c923b0ff645a4954880700de0a5444482b50d2e0d02205c3ed0726073c18482f90446016c0459177081648ec9548821052a0ad427d81511f3210643938341087e3ee227dc22305f2022c02d923b25520a5415a8821061240a420c87270682413421fc6970ced102e7a381510e4e10fa0e7c3ed05f2088c02d808b224e073c06a80c30816044c0f0847f223640c488e84cf0b4a48ec3fd91f12552201c14a82b5098b131439b8e28898b01bc1a186970a1111fe39b90c288db11b426784d9225d11b689c84cd2261102e893846302da11aa0e7c40f039d0fc6329869c858b0ef43bd41cfa24e0be4111805b0116118c1de80b7039e1d84087815106f21e244499048839f088c17c8463077a0a643dc9213224e016c05b84c90b0a073c204846b02a207ac2058fb31afe35f421f87eb02d6133418581111f5a1c841f880f71cea223c16284c522dd0fc603280db003e023c61a8e750fae0fc2235c22305f20ef414c87b90fd211ac7b84463a06205447cf41cf85f2088c0e743ed9ea2054c825438da4ca0e3408e83d48517411c2679048839f0ef49678298832306447b881531df106460a781511e4501de05e807905f200dc01a807703223c3c1f690010f06073c08080d501ae07540e981d71ff23d84801828b240213642df852109223ff21f6c1911e1e0be43c183ed1ff207540e743ed8f060be41f681cf839e3fda1f6c10101aa075c80184cf0516074c7b0428b85f2088c02d808b03961e9a0e7c1010426061c0d483691d160a2c7ee41918202053c7fb8f61083e074c10d85a30b7e16d48009003032243847fc4191899e361c6c282f90446016c04581cf24761da49548821103e0a6414a83bb056a02ec72490068177073c33c86070c0218142c885930a4e483429d4077806a040405e8079006e01dc1f680bb08c600d401b8079017a01dc05d819107d90fc644782b50689064608082f9044611fc06a81bb03a6075c1f885bf042e061c0d48ed1255a06421f8c22300b602dc1f88fb509ba3ee4353834687e3088c17c83bd00b6022c08783790f12224c89e40bb85f2088c20e80ba87db00d401b8079017a01dc08082f904460fb420e81d5042606a40d583f108da103c7cc44f58bc21b6a236c101083a075410d8213030e0c240e2810f22da3b2438f83b1032216d420382b50dee0d14352872887e301dc080841d03aa084c0d4818706120be4111805b01164a9427a81c50f4e075420e83090202084c03b81a9030e0be4111833f0f520ad40c843ed82020fb41f8846d0376074c0eb84fb21e911b6109818721ea088c3f58109021e05147cc43f182020be4111805b01160fc406a81bb03a6075c27d911b08da44722ded2a90e6913ee17c822300b60ef405b82990f721fa43b0846b86f20fca1f8c10105f2084c0c381a908d60da41f8446b82020be4111805b077a071c05b87eb0532043c3dc87e908d60c2c19f82b503223b9a27ace7505164862235c2f91b6a10fe7d984d11f710fb617c82230177107c27d90f480ef040403b843f08ce074c05d841d0426086c2de846a817710fc23381d3017601dc08082f90446016c87a83bd038e02dc14c84c90f72484c05583ed09ea1e8a055c22301561e8a21fc0770202107c231841f087e11fa2e6c08f036d10fe11181bb03a6075c21f810d029e3e7c3f585bf030e085a21fc2f90446016c0458f3d1df210fc7a7447f820249221f6c10101aa492203bc10100ee0fb420e81d50426086c2c0846b836e119c184808f1e6a13242cc916506123b648b4446781763e621f6c077044643d43d1822305f201dc87a83bd05321ee490981c70176040405583ed01aa074c3bb930124f50fb603b90f50156088c0808213030e419a055c22305f20ef414c87b90fd2071c20483ed06ea4bc479d81d30296043400680aa8177053c79d40778202107c03b81d50426086c2c081b70202107c03b81d504360c2410985811b4501de08082f90446016c03b84671e7a053c05d8f9e88cf107c08083bd053248dc23380bb08d5119e045814f02563d340c385cd042d01de20f810100ee003401480490096119c88d8f3d20da444c0a7827b09123e7c03a81d302961d3c1ba920b1c51119e17c8223077a071c3bb829901aa1edc3dc821324aa484c0c3847f02ce4c04086814304f63cb203bc41f0202119c93e87771e7a053c7cf8077057d1dde17c822300b60ef40e380b7053213243db87b924aa484c23f84f503a6075c3b0cfb3099e3ed227ac08f0426036c030930088ff053c1bc8f2d04f638a2233c10101aa01dc109412b821e053c3f58f3c817b04ac05e8e4688631a9c1a1439382264a9a124ce05037a377c27a814d219a30ca05ec035017a03f40e4c49d010502f601a803700f2439c17c80bd23463f3c7878fdd0efa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c34f4dbd82be25d26c3c6e7069a361a6dac09501263b924cac0370c860964483c6d706e1241648389950caa2412483c6490c9e241a6d9c5c70bcd368e20887f310f21c0a619c08f012230ae6158c329b2b1b9c6c34c2b98563c740c78e989b271f6c3e84c3398663f226c7c2e10685361e1bf86fd0e9622026c2c01b0192052a6bfc19503123a326b9c6dd0dfa21dc6b8c835105e1b0c2f34c339e1206547424c2b8312062c72d4bfd861a08bc13848ef968e113459a48938c9e0a34448c86f249a0f02447c235046e1b6a413c815104e16aa444c22704e12216082851e90f7040420f833e90e712dc2618ed090e3076c1e5817c90d7075406d48558202075c06d485189de11f2410c30505a6207e11482aa9007008c09847eb8ca2163a3f4c5c722c51f9e2f587e5a2c21bf23eec3df082517a62e385e88ee301443b847bd8eee036c04883d48f7312e425b8e5c8f531b743d3d15307be49d23d1c3df064245d23d0c69d0f2f1d1c43e4383895a19121bdc37b0d820e0a3c6c2bb014249fc94547898c2609da3c1c309080d1df6184833e8ef720b4443477781260c3c06d4769862609ba3b0c12123b11cde02c921e8e6b4afc945467784464a2a33ac051004d18162ec86018df21b6a2dec1d90236052a2dbc1db07960c3c203434985c603dc0564341869203141a045b1952e0f84626458f8b8a179a2c4c7ed1065152e08a817c8a430eac1d044ff8cba1c7a22fc6630d65115622a801108bd13ee43684cf8e8e1a82264c6d70bf1073e32581ce898b05e40a0447f84a60dc2237c35306e111ae1f0882e88cf21b4423862c88c71b542fa85f300a210dc22b443f85460f52218c5d10c7910761078422881715fc1f9c1790acd0fbe43b86fc87db17542e98026877720f443743a58afa1c7a1cdc33325950e4e344868701b6081c28b85c0871f1a2406d420da4f2104a103c20d040e036a1c6c33908490e26926878c870b0a8c31f42c58e361aec37e42c38ba217d215fc2a305330d4c1e7424986721aba123c31103e308a415641cf811a022c0b541a98dfa21e442541978e4a0f420c8c7dd10f21bf20b5c5c70c59056e27586948287023426b87fa8257023c07a80da81cb10cc246919a817b012c3c340bb877a0fca05cc1d702064b5205bc03300b20384059887b24361d62059c195014102ae2eb863c80fb16040dc40799d3e130c81c407786161a9c272869480db158424c406983960de409e4039822a07440ce817c806f197c2db403582fa060409185648053433c01b803500f201dc06e802900da039c075806901be01f48238e9f20520be4111805b00723f3c0c88f2301560e3481840ab821a022c1de87eb0532061c3db927b0f421cec8078247056a02a4006804b02d6488c81c407d80fa02cc7fb80b301560e6c76440ab8166119c76481d3016e43d40559248816f023c0e98309083a3cd410d850f1b7e0d12059c41f016e3a2c0598f0f029e0b0c7b040b7883e0be411180b7016602e473a92a524563b441ba83bd0b6102e608785bf0436085c0ea81870fd63b42059d26903520b8c05940b784460b0c2df821b042e07540c3812b1df20e947cf407d9dc6441c20f807d1f66053c7a6926903520b8c97f407da0020be40cb8143223500a603b803500fa00a46fd8fcf00be03844398e8a805301f403b8079006e00d405b802921ce391a014c2f90446016c1248029093a037403f803f0ce900a68ee91a300be037404588730f9236540d891851b660434014830908320cfc1a382b50d4e1aa414a86410bf61edc5718aaf0e76112c0f89038816f01f403b80350f7a02ec3be80ef1c8501f603e80b70b1101f605b8ff7016e01dc06e8079006a02e42df807d083a075410d407d9c5e01f401f8802817301dc05b8385016e112471740b780ee02d403c82f9044600d480280b7017248ac95290e706ea0b1471a40b9806a107c03b80dd00f2088c05b81d3057e086c0c3858123d630cc97081b6816f02dc03b80dd00f2088c01a80b90ef2391a05cc41f0b7e086c10b81d5030e072461940b780ee00d405b81e701de1ef43be8e42816f01dc01a80bb016e01dc03c80350b1202d406e90e7083e37c472180e51ba2056c05e40b780ee00d405d807700f200d405b8e2f08920e1205bc0b901ca02d406e841f039e02dc06a81d5017a468c970886a817b0be41118e35077a0de43bd40b78172039405e810d083e02d406e82f9044602dc109821b0612061c2c085b522da0ec4203838f0e520e243cb8dd08713107c38f86a505c60d121c2d10701ca3b220e7d14b1be102f66ef92e11cc102ee702877d0f7902de06e82230172039420f8213030e30cc9708e61074a3b4203bc07905f2088c02d808b006e00d405e8077016e3f3c0a981511fee3c3c7b08113254a4a9c7fc9003038202ec800840f01aa05ac7fe84d9247647c49548295056a1cdc08282f9110a10c4803416b89221ecc1c4826a81773fdc0a98f0f02a23d849528ff90382044c95390031b0e361417c822300b6022c26785a524761fec3b491f125522084403881f05320a541dd82b50176401c185816b018613120b5c11302960dd4714827b09fd02de03b80bd006e0fb405b846f02d505b60ef814482d705b482540b7806a00dc03c80bd00ee05ac88f81cf07da02dc0f28113224e11fa05bc40f224e) (ReplayFast.packedGroup 6 0x64404d8d85075a25a476c80cb003a09bc15a80bf0016024c0488259013a021447588cf122a23448c288e312e6057c71f40858126025438e8641056a00740058259019609bc04780850122064c45e88db113623c44688245047e22a447188e502be39fc7ae8fe11fd2026409b813509521cec7f7830109ae48ba468c09301223f5c753841b1da1064e049824120c502760c8809b1b0a0eb44b48ed9032623a415a801d00160964065826f07b6024c048890504823f5c82f90550832106c753809d117e1a0c13188d0920b2454373834d1dc523a615a801d00160964065826f017e024c048856d0482233c48a918511c625cc0af8de31fc1238e06480bf0afa3a6410a8df08adb024c8314193856a00740058259019609bc1ed870d019202fc04988bd11b623ac1a6865903260f041e283e502be3b44472857d042a23a20c9c56f0dba064a0c8c09b1b0a0eb44b4801d056a0254047800b01260a340c88419117600dc12c856d077a3b54160906e8adb0ad400e800b04b2032c137808f012215b446d891504823f7a2b6c4a5058238bc7ed44a59cce39f41bc8e848947023c0488e2918650646146809b075a25a476c801d07b60ad404a800b0126128c21283e5094a3aa472d8259006e2464373834d03220f0a252ced909461094146871d056a02540498091094a22ec01b86410c8636d4393868b0daa15b44bb88cd8dce1b8c48b48bb8ade0f6c38686dd12321b9c267c65b0dfd129604a800b0126007412c80371b7a15f42a144a3851a1c7415a80c9017e023c20d84a3077a12944ba8369132a36f42be821489471c7415a8ea91cb60da44ca8960813736141d689691db20f6c38682b5012a002c049801d0136107c20d9187099e169c1468ea90946396a2d3c0cb003a09bc04980911eba3f847f28fe71bf20de445d44cf8016461c20d841f1db2032c00e826f0126133c2d388cd11c62354709827f210d235613d82791c3d2336065801d04de024c82a905d1da2382c45dc27d11b5169e267871f0016107c00e82b5011e024c12c86630b4e027c75d4899811e024c75a818f1e65169e04988bd11aa0c7c85d44cf8836107c1ed870d056a0254047800b0126007414683bd094a25d4251c259006e246446986e70945129616082b71d7d128e38f8647077f15ec778409b9b0a0eb44b48ed907b60ad436e80950016024c00e891113020efc04d823b04b20da401b8df1117e234c8a8834d0c9e21dc3e087db05960f0418c83e50849026e4c083bf056a22ec749809b120a26241ed870d012622fc45e88cd11aa1b9c18f86fd1de2406c43e85a7099d0276049905d1d4e22f418f88d481373a4c4c088bb077e032c00e826f012a023c04280930e3e198c4b68ec311d2417475390611d4a41548068f7705e622fc44c88bd0946129404d809d037e043c12e92049d2726041df80cb003a09bc15a80bf012610641a1871f0cc63b0c4748ed11d4e22fa474c08f0126090445e88e9115207b404f8e929d87233c4c4ce991be122ee15a80cb017e26221dfc2b5019602fc14683bd077e22ec761898989fe0d0c4c44ec3856a0a341de83bf117625b24c4c98909fe3b943738ec3117d3b9604a8093006e25de32d8eef12ee25ca4c4c095012602442b585690daa1914393842492db02540488dbd0ad61b6474c8370917702540058093003a096401b88bb1232365409c896c93030ad405f80950016024c00e80911dd20a344c48ea91cb609641b48037230a22ec469898103da3d6477e814f1bed262615a80cb017e023c005801d01220d0c38f865d0cc6234c47882591dca2622774c0cb056a02fc04a808f0126024473f8f5d1fd23ba47eb82c71fca0d0c80e84b91fd53ba604980911f860da46f88f03029a2282754c08f01220b0415b8e8092eb3aa415d906492230eb44b48ed907b61c3438f86471d3224444ba8df10aea0a3477489191df31b9c778c6dd0dfd3ba615a80cb017e02540058093003a00dc32e825906863ba24bac647117e1b9c7774911875a25a476c8e991222395c4648975051a37c2488c3ad12d23b6438f8647056a032c05f80950016024c00e80370cba09641a18e57122225cc37389769caf025404885950ad137c60498df11cae062c0c78f169caf37c404780931cae06247494ea7811e024c752818b201925de0478eef119225dc472809f063e09047534eef87b61c3436e85730dfd3ba604780930122057c04f8e5b1d020adc73f4ee5813e090473d4ee383220f026decdbd11a53b6604780911db23b762c0820f0369265604a800b012600744ca4ed99db2196c1ed870d0dba243c93a91509db315dc4ad4ed1a0be3ddc1bc90549d93129c2a84ec382be2442728ceef1ca2062c7784e9f8dda471a74cc01b001604c2746c28d094e43047c58379211139762e3828d094e18b272dc08f0126024473d8fd705763f62724c08f01220da40db4e47811e024c04882e705da107c722c71d036938fe6fc827b1fc138d6293915a9c5f3f541bc8f5a9bc70de46f1827b1eb538a671483791dde3d640ca8e669c53023c0488fc11e02065473e4e2389e621b43a3869a9c37198438f4e0f8cca0baa702c64f051a0f1431487df908e1f7a42fc85f10d937ee43688390bc937c60478093012239fc7e181951e05377e12982ec87770eec31448938e1a0f6c4494dbf90da)) (q (ReplayFast.packedGroup 6 0x39442a44dc58032002433184589b871bd46f34dc19b8637646e0818b1bad370e6e18dc5031e37da6e1c1950312370a72bc65d095d394e02f8de09ca33944457894b027238b44864e51819e38fc060821b132201847b94e4980c2017c6fa48c18cc617ca09bc659118104d609b81352409391e243848921ed38fe1d687c89c5f199c38f4e2d8de60eac4c64e1980ca018c02f8e1920ae09fc847432da5660cb2714c91312fa098c4734deb829a37aa710ce2102a2054c77b4e219e36053c7b54e0f82a240b26fec2791c5537e60a881531df537c61bc90349bcf019403186830c3d378e6da8e4a9bbf017c7254dbd87ca47126dac0c101a6146a3c5c78b1c0d30ce2bf871e932b018c03083fd06b20e9a4c8c8af12ae07d4497498f80ca018402f8f971c5a054481344c98cce094c264836a931b018c03083510745262613d8e4a930f019403189818b9e18721cec06300c20fdc1ce4977a396104a4bac2b312e70d641e8478d83b20512133c30104cd13f602284fc8f17409413e90188ebf035c063821a877b10d425642938dee1caa0b3c56123b10016119826e80070ef415d800302ce0004002878c80071e2c90992a90ebe0a4c00180a08f1b0bc43c6496d88861b6a4b1c04f08b9254e0fa894f841a1c0a495c1b500fa04548ec492789d618d422184ae923715cc68c49198dca343248bc20711d1244643688470c4d20664238818921705141d3490582b20f0a47ec06304e2007406d48f790ee20d42f248f58aea1c2c1a6815f237923ce34188f18dea1ca2471c65711c523b602091e091d7171c2f248e98b021702472c6f707ee1cb2471c44d0bc9237638e8461836a11840d948db8b9e17ca46ac66d0b96189a469c45108a6009a468c04b0161233e09c8f9c918f021446387070dde231a466c83b0f620a02463c0cb003a09bc01484d7010a231c48d88f31192263a463c02909ae021404a808f0126233c46388cd006e198432188eb05d60bb432085c30ca20c6411d866b0d3a21742f348cd91da033406588f10d2a19b488848c7919a00a426b8085019a032c04a8093118e42fc88586fd10ee20d44688695131a189488848d1812a023c04980370cc2190c4c382ed0b86194411d85e6918f032c00e826f0052135c04280cd012a024c46488c70d2a00dc46886511229231e065801d04de2324463911091a3231c04a808f012600dc330891505d60bb418c823b0d3a1fac42ec83710b9231e04a80930cd619b44638918919f032c00e826f010a264448e88f51193098c84b48c78cc21902014c0291241231634186aa8dff1b742bc86fe8faf1bd43eb48998bea1b5c1b54029805222644b448c1848217aa45ec64d1cb922ee34a8728916722cc73b84b71ce522ce25c84bb1f4d22a63788706885f10bc902489b803a09ba44cc0850f931bbc38345a78a0a2232267c77b0b5500a648784cf12b623f40428899005223140478091013e3a0c0af8e5712a509161ed824484ef19746da4029810a23f42678899012a024c4ad857d00520a3413b889b119109de1a686dd051a193c2b783db0e1a224c38d83e50f8a1f22014c8fd099e021444c895b0afa15bc38e88c5069a0f6c386808f012200a46de85a680531b9c36e80cb012a023c049801d0122190c2e185d704ee00a432d809f22d63a0c2a789529137129c85e4899832221ee37d854290e7198c38f44cf91fa243c36e80950122133c2b785711166254c8a885690ad621d44a785850a4a202c8d844cf8dce0f6c36e870d099d1f26210809f06320b322d3c09f1d0515b641788770e050efe2eb868b0c8908fe33583e50e55064e78d8f0703163962042cd85075a25a4042823f032623f2122c70d1de1064e4878245077e032c00e826f083e106418c84a903261b9c38686dd0ada191c33085a707ba15ec37f45a78dce1c3404a808f0122233c46986fd0b8e21dc43e88350e8e179435084bf098621cc77883b5094915b63738095011e024c176823b06d21bf443b88350946233c32885e71b66170c8cc44a9811e024c3338dde894737c461983bd09450efe26b8962848b023c04982eb05ce191c38e86610cce08ec38686dd1c92091435e86e7122a22fc2f383dd0af6464a122c70d0dfa21dc41a83bf1b66091446743bf8e1a234c122c3dd077d08fe1d6896912161b9c1f7808511ee08fc6c283ad12d2242c0c988c10dce032c0478093003a024441a826f11ba1bf443e87af0e8e091411d84a905d60c6420c841f050230cc25183791ca206240c78e6889af023c04983391c1d12a632386610cce24a46d98926848b064c4608095011e024c17382ed0632106420f83390c8e19846f884a3125624a43e486250d3908fe04288f71d32064e7238369011e024c04881b1036e107c38e82ea810b02144904191811e024476e409d8afa395a04dcf130316394a042c3ad12d2361476c809b0322021404e88bd131222f4005841f0836461c2d3815f11c6239204ec095012600dc065801d04de032405f808f013a0da40c9823f083e106c10a85a70afa22ec122809f1132372c13e8eae848b025404988bf1d1a232211fc0931be222fc45088c702723bcc6f381531ecd02762b680cb003a09bc15a8093013a064c84580cb011e024c13d88d51bce372c20c887b1c4237f41bc818b117d064e05f919e813b024c0488fec810b) (q (ReplayFast.packedGroup 6 0xac4414ed78afe3b5a44bc1dd112d17a632585e88f1b046c3c648d58c9223523c4c3150f110b0e33182c28863197c218416783ba059a036c1dd00d907fe02381fe8f0b18dc3c24753861a1d4a1f9ceb51dbe02b2158c4b1095e009422083f305613b7e0078011055a03642574edd8e3a1ca439786d10796159a76cc6c70aad3b5e0bc85689da31c74761c1791d7f159c36c83d49d6b031406382ad004a12ba757c4ed01c93aa628285a89d4f1b4c1e74ea58632109274ec20f11d13a4e38386190c2e0c4c1c584ed01ca17dc744c22704dd39de1fb82929cb3090432c858e9c930c1c13a47ad84821964141858f106a1eb2723c22704e5390e2e8865f0be938e635087970e0537ce36c83a29bdb107c22c4de386a60f426ecc0f9015d371627583110c721a522d8c5b107b20f745524625a216444431290be9b6b194c32686571ac9363e5dd86551a6512262438488985b1be42e78616932b03f41a3485d90ba1a720b3c12302cd261e07990ca92df08a412c493383ba152a47bc57523a522d62ed8026914b18e42574765845e1d9227bc4f7080d146e19f8665068d1166080821304360cfc1a382c98b02394a15ec2a305d1099e04191e1018e00448cd41ab8dc6171447b86fc827f181c1334001800206ac15e84811cee04fa0d5c001057a12040d582c9090a16e4030871f132a3eaa164c0011c9106ae24082bd000204fe7448061059212142438fa680e316bc38f4001857a01c42428487035644ac2408db50902034c060851b000201c40a782bd090a06ac08584810b4616cc81f80e708b204fa038c2bd000222d40a681ab0902017c03884f3114922d60d582bd116a120402f8de2916b06ac15e805f00e222d42d985371c99229602f8e4b1b6a381a44fc6f5130d1cd610787348ef71dec2d648978ac605fa09fc1bf021604fc910879903f6065476d44598b4606fc07380c10012116409f92210f3207ec0c38786827f04fc89648958a621b6a438c5ad0ec720b43fb445981a603044ca8df70a3504fe0e68537027d0af603291050902000444a82bd1b6a1164438814f112e227c20d8e590b6a053c032806300aa429c89a90eb226e0bcc07591db039a1d8a44fc87100ca018c853913521d6446417980eb04fa25ba438c06500c23ec23a7c32107be105a22cc74f083e12040328db508b2122689284892269116606880c1003200246e283450cce11623a7c41f0e6b1f6472c42bd857a019482242bd8e6a140444a8489057a00040a980e7005a12043a7810b037e30b23a7c06500c2006400484571f451cd644f8065226919de452871e857b227c44a800102a6039c06780c100ca018c03080150012061c0ca8189057a42947d78edf1ffe06fc054817d056a0ec433b927b05aa41ec86492b7043e0be439a4677802a033c0be83b100c201947d78063214a43a449991db04fa4b143a7911724ba21c433b90c8857b00040c38895091206540328481057a3a2476b493380ca005417982ff05f2437c43890b6913f120406980c10a36227c24085b91265227e44a800102a6049c03e889f00ca00046c781951dc1363e0c382bd81820af2038ce3d0906392a000c00100ca017c720800100c2017c0388df49267034c06089330a390b26030805f1bda120c6f94071859214dc4a5400180ca018c00090a71b1e01c46ec8df78b721c7a6ecc0d300e20304240851a80e3363c6ec8489000201948818f4906d241ec13d8070914b16042a4407180c201947d788a502a2410c38f85bb00e1363e6ec84890002120403280611f6244d46da904502a203440608065114a09f413d90eb20fa1aa46c74db58b7e36d26ecc001035601948924dd790fa1c0a000c487090a0b2426c81ab0902034c060806300c201548958fab2142146c28e81cd0a6e16fc2dc903f02a2225c000901d21c91cde030805f038607346f24215842a1db20cfc19f0f0d164e1469146842b208c2c941ab89023a22038c0cf018206ac10a400181d209f417987fb0e6e1d3c0008070932b034c0608dc50a3925be0e592c492670024729877491ff25bc499832111fd0b266eb805f059226542d98e4c932b0b244ca84811bb2120c02f8e891c79377e25c8e389bb30b246ef4dd39ba6390a4b9c17912e5374e25d8dd2932b0b2444ac05f00ca390230fc6f713290b266eb861f112a37642428489088e019416485b3226d0b26032806300c200540048df7226642947d785b50262410c1b4818701ce05440df82c920f537666eb8e930b66120403280190012376422b8e4721f5376630f8dd7112a3a4c2d985b51d3a3764073848100ca018c0308015001204c41b481871d123a9c2438fa3213a3a948384ea781ce018c0308fa7213e41d4752c1bf05913a7624080650032002422b9037090e40ea749c481225a3a2600c800908ad0b2616492b69bb3120400c800908ae01940308e89090e448c7d185b51bb13a2674491291f4e16d40a8903a9d1316cc2df8fa902a240f2729c6650e3d378e71e84831bc5187e30f848101a6030472984871eaa3d5c2d9851a9d0b1d0c43a4e77890236d244ac5a31ca2168c44a4e738b8e192c2f34e5d8b9e17d26fecdfd1c39396e2e285e48c3f01947a5461b8c3e1b3c30d4e59819e030410d4df7a206121487d4de79bce3f340c78e9c9bcf06540c48e889bb3054481b4dd78902) (ReplayFast.packedGroup 6 0x44f689185a8a27345d48a5915ea1db1c2c6c783411a662eec5a58a27195236b68a6850503ea3f9c6c491391b5936fe19083df1b7d408687b90211c7e34dc71f84a70a0a41b468750318dea1caa810d13d20622efc5cd90c1094e274c1a08afb03ea0c9481090ed2273040c10d80d70a3d40c689e90f7206228ac3858d8f2182280c1a0914d094e14141ef8dab1b7f36fc8ba8dbd8cd636f2818d13d0e1643dc8188cad0642129c2828cad1b1e2d3c1a091391fcd40c66c790f721820d048a6870b094e14146d5906d2062327a8a6c321063e2cb28a5c3e505120a62877c4a721dd43b6253850521d944f63858d8f21ee34dc5de8cab229e43042538a2906822d340fa831d250e36ac94047978f2e1a826dfc32107be36fa5adcbcf16b628d47f38cb8a27336ac89c8dac9fcf0f7c0fa8fe70e350d7e1a990c9224a4294331835f118244f42fa514589d212c289ec175252d44e626f84b0a26f141418f8e38a267469c1b54feb9a3632845d986dd07be3faa898c3df09f544be190885ea25b0eac8e751299026154a893c1f5099d4496097825706e1118e4398663034a118c1b886db0ba645ca891c82d10c5447e1f28ee2a23b149c2c391b09fd7335c51085011fd5446e253915b0aaa1b1c2c286270cd63f82485c3210d39114e22985f690b30ff448547ed8fda216288bc2270c3941ee1fa907aa22b13a42574fe98cd61ca21afc663219a3fa41af836111a51ede343850d0d550886110873b0f6e4a2a889c22920f93fe62e785f69e77172c79d874305123fe2888c6631cb9442e2c28728a213198c2fd4f978b0a3e5a881c65b0c9a2eea880c1b3036e03d405650f9801e009422b4d498e161c246a450f78aee15cc68850cda19a469c2fa46018b9e180287ac57719b143a6326865b17a542962ea85d32149438638587091a2d3a1674291d4a1bf1b9c3718c1aa1a30c7c16550cd8dae175481650cb863a1042837c0210a6241ba864c091003a40b2863c5710915430e2f8871ea0b31bbc1fa9073238a13c42d080c920b1122e3da85870915430625884e909d63f8285fc5cb0cda18a285bc05f00ca0304069851f093d42be84383d103aa06ca855c30501ee0d0a854c09101260f4a852d09f004e428e0ba902ca06f415c0ba9057206e05c40a250a1818e168284fc35f06c2009a2e6c0910b9942762ea823897f71bf437386e517f5426610d81b4a0f70f4c1e880930da641ea84ac0d9018e0d0a7d3cfa720e542261fa8422945f129c5175087836606dc07a821aa1031c2c3848d56858b2204162507f864a301283ec305055941660ee9058a0f70fd48dd83d320f30c44395503786b20ff437b9037074d41d61e787850db541ce1fa872ca0e321bc409915a8b4f15dc2d3506f86be175436d506d8b0e122c8a14d8f8c9a363a835c5050a0233d240bc8170c9e19245f34be58c9a196c5f250678c9e19245c1506182b2456a7f4c5f31fd217ea82fc61d0c324176277919aa0b303540f191ba92171bcc1ac83cf07a21d940b881751215415e1ac83fd07a141561ac83fd079d4136335869c902f35b432a8be4901f205c40791b0a093203c40b4bd7a09219543288bd6a093359432c8be2a08319640d5503d8a4e15426a5c6f90bb61b6a56fd03d1a9615d456f503d8ae215e456a503990f2475281bc765079d40c61ef8feaa05b0f541e8830f0559409e33188daa03715ec2bb8adea02f0c748ba500f8ae63452806cd1d176a39645a250078cc61aaa802c5271761092633282488e8b1d1437e47e58c961f9447550038cb220ba7ecc26f0c413c767ec84b0903b3c7440e500182b20a241ea4fff8482458a7fec3df110d3fe61a583d49dbb14443584ed18e3a3b4415884eb1db93fce3f688749fdf171437191629fdb4a743594feb83ea1dea7f4c6d7234d3f9e3fc92869fc707ac9434fe18dde1ca27efc04901613b0e2bf8ec292db11044b64fd981b2031c7ec4fdd8a221aaa167c09f059d3f6e32b865b17ad3f6619f8fac8f871f0c1674fd78af615dc5604fd580921e1a7e7c57b15953f362bd8aa49f8707bc85c4fb986320ba27dac27908213ec607c87869f5f0f943974fad89be13ac3574fa98a5e05ec2b34fa78da646927d1c4df095d3e7e1fe86f70e593cee3268f3a9f3310ec27384ae9d4f3a9c3964f9782b215527c5c7090b8e192c7c2d1930bcd244638485c70c9624427bdc6f10c413dc60f781eb14713c0e7818aaa9ed707bc4d947e18fc20f127b3c30505651d8e3b184169ebb19442b64f5b804247627a9d29b0df905ae325816a9e9f20f442c4f4989e61a6a35bc4eb06223d22233c4670d6e1ae43168ed99032155a233c86f08ce204c76c4f4b8dea18827a4c2b3004a12d20d4c6e3035223527a3c3a103b2046c0bf4f2f8b9e3cba6fdc5c50ca237ea79ec84910b61a6a79dc5cb08cd3cd608283469e5f1bc430b4f2d84c60e02791d18b0db53c763fc84109e37461424f4f1799021fac63e4f0f909a212c316420d841a454a233c70908cd3c1e3248d689e0707b45054ef786221ac2779c00111853bbe36f8ede9dd30c443564ee58922186a771c6ef0e593b860f78cd29dbf1c2432585c708cd24ae6b686511acd0bd62c0892a80070bd400148a589d62292702c3db1c0902ee17d80ba891313cc24448f787ba23da15ec661057902ce01980b29107)))) (q (q (ReplayFast.packedGroup 6 0x20648ad50a582b241c2851c62710321552838c7090ae641c245ac5d91169352e6a58026a0df05e41e8506d8dce3ffe2e3864b1ffd41666eb85e69fd316147f447e98c961fa2824c7c10fe140861908744a0031a0c47986ad0f4a1aaa6ebc8391bad3ff628286a09fd719a438f4db38e0645846d940b98172150a402c3af232d17a640285e89fb704e42804b5984c63e1a280cb590aa5055641d87b1228102e628080b902aa3472280c5010172348242ec64b064a21746d94e93907620d43fc885b082236f434e45018a0241647494f8b8042428a7a7cee3179a1682749c50101720d4c87b864b1a223d3c3ee450182f214047c581790c9602e45da8ca31fb60d4c3f883d50f820a245a282411d253f6e5da8ca31bc60f942088f91863a2d127c5c0b91e9f2ed41ef8ca29dbf17144344eb59e9e35f2749c31d059536b637983ab0e0d209e2b8882722851dee282877a9b5708ec1b54bd797ae1924327864b17b135f62e386289af31c248c988ea9aab1f1441d43b187be0c848a483b108211eb613187ac9a9303ec0dc4d43864a40925f1c32517c532de2e586eb0cda2f76131860a979b47142788ee296b3412429c4a3389d2168225ac4eb12da12d24acc8190c4d255e0128530904b0ffc8e283110531203e0bc90ae8fbb1b7c253870b10de3b7c8008958817302e42a047778dbe0f7c4338f8b106e090447788ea8d7317145ee43f38c9a3f6a05cc8590dde05541a983f30f920eb405c90c1103a05642de90f721c2440c3ee8777101e1ae4693480f894e2564412880f07be21bc36f8d7d11f7306451281391a0d203e4e98bb103ea161c2d5477797f2280c64f82b18a4e203a05cc353219205540bc857f1bc640b41ea840107fe003c00b8025046e1d94158845d0b3a1c9c05c87770c321ac407e848b093d203e2c3880f0f69201640988328fdf1acc8d1849e89170cac61a43f386a621643348db50e3e15bc2bf88fb02b205d40b881a502960db41b883ad12ae0a641f290e10fba201425389590fde20941f98a1f1452141424543f3946613cc28283f3229e4742519d06d0b5a07d464f49918dbe3e2a4acc813107a446a4abc3cb0452471418882ac91f719a438f857f06a61bbc40ed02d234e0f54012888f23160dc2402cd2719521ae65dd8a270d722d2a3eecd13176632845a18a210d731b7c7f3450186a60eb4899437b804a41ba1afc31500090556280835306be05e48d383711446049c1ea82891bc60f946908bb50c9e15fc82b907b10e6305c6518d051a4604e41ef832108221fc43f987c10efe1f4c16682cb06f6025c0da81e7168a09ec0aa450186a60d7c0bc91a7232e415c83d83af06be15fc4398d8f02f241ec82b8353234e0dc46f19197254a0f541878765051240b400b83e5224a4324377834105621614393895501720fcc35c85010e1234ca05cc775017206d235cc34107e614045de8a291a5e307c6868b4d0272098c2bb8d791fcd140628089d316f22ec457d850502720c947c8450187be453420887f10fee1f0441682cd012e06d40f385770b550fce1a08cab17362fe45018c9f0a0a453409c8f90856315fc2b482b107e63ad406b9098898f161429c44678e12193c7fe44638dba15b21d8c7470fe90d7e1d8887306a625640b881a506e2093c263835f1a420ec41a9895902e221cc0d28371049e131c1af90e91a92056487b8957176a34446518b4508c6129c1ef831d1a4a119c36e828922ea0f9414c44c787ea0a645ac82ac86bf0d4c1d8887312b206941b8823b21ee0d7c8708d17220632a45dd8b4b13220f7c18e8d350dba44e21afc3b121ee1c248818991098e25441af8fea898f1c244c884c711f628ca263c7091322440c1a9895902b2131c1a9892f12b205641af8c970a02122c64f44c7894e1c241ef846705120a641f284c70dba1ae45a7915b063a2072263c3df105e21bc44391750fe2204c40282bb0fba15542d284c69323440c1a9887312b2068423180c101a2238445788fb132224bc19f831d1b123f9a231c6ef08c528ce1af853e88c70d4c4ac817521920d7c23149598cc643324aac5cf1d2521c633585851fc10ec61a98bcd146634845198d4910e2363c87b83b1176a25544ac8d2319462d1436e83df105e216c3f883211de24a1c27d869d22ea1b9c0e084d101de19c49574a3386a628cc5e6d07b07ea05c414c8b59055a00941148371033a10941a180c722a12d6606c831121d928ce43886dd1b1e43dc5198d3321c22eec65483210a0a44c2519ca3310e2363c87b850516b22e6c57d8b5b864a38e25acd14d16b244dc5964b598a0a1c2436e913094671c2443886dd1b1e43dc5ad870910e21b746c790f7229e129c437881322863432438c871146638fc6924a3390e234946908d111a920d4c89290c91b1e43dc37790c10682348c4ab8bb5194642948a684a707be1b6c6d591750a4a0f948b885851dc521c687b8d431b5a355c5e68d551c7e14145198b59196e07d443892869b5b350c1a98d8f21ee36b483d83f51c7e2d740b8829917a2356418f8505204210941828343055a031c0129151a1da1a5437a906ea1db1684397502183ce06742d683711056093c3a382ad0d3e0c44336872b0dea354a6d6c7091a86363c87b83411a322ecc5a18a211b5a32826a1d0f7204243b483d8e3f02b235b4282848b1a85) (q (ReplayFast.packedGroup 6 0x1b9c37e88750f9e21dc41a86510fce179411e824304f21b242e48135070114ce44f83f187e2261403180611c5a244c71488b70a663e1a1f8c98312fa0ddc33586e30dfa21f43a385ff126a0c941f845ff86ee25f437186fd10fa210c335921f1c52182c43a87cf12261b241c088b7122614ce09c896a86ef488c91380630dba48a44be86e30dfa21dc43a87cf1cee244c71490b506ee0df41a6892507ea426a1bbc9830cda25fc9138e771226034c06783e50e5643b439786cf12d60ddc330871f0ab218f21bbc98301a20304032806300c20d0c480831f211e3e046cb85ff0a660ddc43450b59cee38a403190b4870b19841c2522980c6019430d522780c6019430d8983126a0c9406080d1068e43cc4be52239ca22612879c06500c643cc8758607212548861ec8410a43f0ea41ce51ad8ca21c0c19287a0a007184c852446d8b0a11b276bc65d23591dde32587769da315fc7684d7d8c9635f235bc6390d6d23ae32588ea8167038405949558afe3b5a126c667049904d602c81348f9b01643e642978de2255209fc607052e04fa6b8c6df20050cde36f8d7086630cdc19880daa43b15cc43351db8afa476a90cc04f08f1484e02791a90261483e1f29270a41b1bbc39483171dc501fe020807ea4171bd4349872a8f2f1e5c37e5209864a45d203bc0770e5d481e47986830fae1e943565203a0021f5a900c35706d947f610891f0a3f715ec417438f8d0e0e3a8f9c42110ab0c2c42a51f187f60fe406d51ef87f21cac185926ca3bb084421251db8b2a17028e9c64d0ca635b2022c04523c14266048808f213147461f3841081e703cc05651c98ae63282001c0e30005471e0a9814d1bd1184630886daa37b083c03e424d8baa09342fa51bb83a247621aec35d23b146c60ea81b0a33f0bb417783330565453612b914c9c4306e40da812d233d38061a886049bd70a341654ddd9c4238046f58ddca35f12f431351ad8cf618fa8d0d1770d61467e0488026a333024404983d4a31f198c2fa4f5b9eb60aaa84cc0bf019242628c6c1e307a1462605f80cb067d3b5e0bb8ed6a30f0c14157517781b245da8c0c30505553f6e1ab8fda8e73035439c5177818e0cfa8b6c35306d945a61ed8ef0a2cb076c8ec5163968a098c68f44d586720bba236c4d508d9458622084ac82db0e8c0b6839ea1970f7c865488b862609c205dc10d11164a8c05d4f978afe14bc0bb8f97222a15aa7cbc57f1f2e159c25781772329457e8578d1aa2af05cc2b3514da2e6438c8a651518df20d6c36d514fa1c61b6a8a6c12d06d944e60168072a26720f431451318746047e08f86da8d03190c34082aaa25317d436b85d30baa0dc488dc12d004d438e1aa8357004d0d6e1ad90e2a1d3012c3ba50e386ba009a866d0e31c6e09f484d50c99bea14dc72050a5862a09c283dc37306e20d441d7506187ce0f6410650379c66437413e9096a03b05bc0d84fff84a60bba08bc11702321b6a7f5cf8d06f242327edd1d903613e5e2bf85649193239c48988c912f93e2e10380db014a0bd276bc52f0acd3afe3298ef09aab174433082a30c7e35540bc857f1d7e1c9c1e94d558ba21984151863f0c8613ac256843504a617e264cc40b1dae2fde29684ae906735544194a0199322fdc09c8a0091c7171c47148f9800223e2768c1790ad517a62f4915a9c6b1a8c39447818a1e145c3de47778b8e189a233c3f5079d0cd61a984671fb602e40c8820f0b0205c41fa83cf084a0cd480e82ad1d3a005c3c0446786a63f6c23387768f4f0ff43eb44679c6a02e42c0871f0c8e40dc76886df21c2119c5dd8f8b0f4e3072233c5810e3e191c7f58f970ae6119a7cbcb79094e454c43b8815109205ac14483d5200a4182233c6df07be1e9c233886710da206c43c8847094e47540b58c1b051223cc7cb83d49fd72ecc60a86e71ffe2d0a71ad0371da232846548bf90dce0fbc2538815109205ac14483d5193e056471a4fdb817216047f54f8b8ae6345a7aec3af06d53cee36f8f5c8eef0d4c3bb4d558a4e1d0a5e1d12910dd2e066aa82d093bb02e442cc5810e3d1dde768877710b2240e2b98d1a90b305c47688f8b10b2052c2b980b90a7a115442c890292bb47cc3f54171880205c41e849039a06305466b8a21089a04e47d5481d87fe1a243954777817243242c08777041e41ec1fa842502e20f3c18282ad002e1c7c33486a5236e1f762cc872e8eef0fcc76887770dde1f748578bbf1da21bbc84086f50dc21b7c69a8cad1a620f7c253907110de056479d47dd8dde346a3bbc7770fba2efc3bb87dd1a6a1ddc3ee83f31da21b7c8578cad07be429440e47dd8172160438f86690a7a2164768881d0b7a05c40ac90c90fba40144ae890317022f0c1c986ed13ba16147ed495d88aa216476890c116f22ec45d5844d094e274c09c8fa48fbb3b4440e817102b243243ee895d0a4e342a4aec0b90b021c7c33488591a16257460e83930dda16147ed8a268fbb0fcc8668527193e0f7c3ee50cd8172160438f86691da220740b8815910b20fcc86486df219a16141c9892f07be41c2866c5531036119c5fc8c9f0dda140409c8a028eef3b4468d8ed1176602e429e8ed121c23b4468b8ed119420fcc3bb43938b020e4c39450af8a4e343a474c1e711d141e61ff9079079d3b4605c85810b2a3b5c768871e9033) (ReplayFast.packedGroup 6 0x454c8e19146812b0a3404a808f0126024404f8eb91cfe129c0af892890c3023c04988609e572464778495987520fdc1d040138026023c00f801b00160074098857f1c411f36253864d12b2154217dc2fb0f993c4e16082bb1e553bfe066801f0d061aac288919a92231b7c4884e958da61b5c30b4e8f9bd60a3489987be8f4719543d14e5583d6387e78c8e95031e3f1204dc09b1dfd38367478fbf031e3c4a6f3c08f012206c406480bf043616042e6442f89a610ba6e6c18f1d21372e6f38e549b8f372c7068dc7056e3732706c2bb05823832705c0cb019200a42034141812602440a04dcb9b96382c1638e1ea1371bd42eb909aa3f71c2432691faa47b0b5418483d503b6036a91dcc5d0aea2a5a91cc093012a00da91bc2a3057a48ce17680f70f0d48c638486491de148b636e885e908b141452044d789ae00a2295c74b1089001e2958006a457192c6bc50a38a2a1aca76cd0a3094e18ac3638ed8a14719342538573214548a633085d70c7d489e15182a904b12f763758bdca3e7197433e91f30d55488e331900723e73c543565089865a39243564bcd875a2f3283ac1d703a23e9a5e6c3f5179a3b8c84491c4879b0f340369074a11347cc84452218bae1a2c31f4fb987b20f9c8a3841105123ee290fc325240f0f9c8e3c70d07b245d2118c31323ca09bc118836aa35f09047395131873e44c41d18405028946b608b8026a31b08ec8cb4deb87b637aa11fc23f0821447e36d8621072b08cc1ca50f3853e0f52876c66b0d3542d61ee8ef0a1371a2c30b439586260e541374dd78482375c739508f8d1639da82dc35506d53f4e33382531cb93f2e33385f4852f471414b8fe09f8f0f648e848558d06198c90386aa89e313c442a4fad8d163f827c0c4f109d202aa7afc1dd23193cf637a868b0c3107e613181f89bfb3c846fe8e109e433c8413e827b20d13c8682d827f212537be02b805900ba37ba78acfe10f4a4712786c6e50b0e46aa079c57d0b0205fa01fc03f01e53bee02487749daf0b5c1a04ec98a4e3b2244bc66105460f4c1e786d70242225c3214e2d8bae3b5a714cefb1c5238b2785c1150232159a780c67b01553bee0ca8e2c9cfb06540c48e7c9deb1a54278872c9d370c441594e878dd6098c13044e189c211f23a6d14707ce1d32741d1f10e59397e72f818f03123a6a72fce87032a3f2a72ace831cbd38c67188e549d533c2c0c58f1e9d073c840c58f0c9c633c040c58f149c5b3a5c0c48e829c53063c7e34e19832a063c7e9489b9136036a707c27d1d6501ce01780729bb7223c1554d7d89d20ef2280c5270ae614026b9c88f0ead2b660e08f5e954f00ac0394a8b8186035c28e4985869a0f0a4c1c1dd02f907860f081488c3f187c8e38dda92ff022c0448e7e827b06fc942813c839303fc0e4497d8cc221624bdcad9136207d4556430d9516297c1318ad8845f08bc186826e92e33a24021896b818a46124a3c1d30365139e07d821a8877139c21d8c34926b24d40fa81ef135524d650281ed154d137626e84d10b51182e32f860a924b016402d83809227199417449018afa16542b3432d862a09d203ac0e9065a01d2462c51111891af632886df1ae61af435d8f8491cf13a425648d98bae186233fcfad0cfe18f2465c4ab0ac923261d491ce916f0f74417489f875201ea069c5c71072211c06985e68adb1b742bd83e10ad9227679e8626901f20bc26787f10b0a447c20947e78cae359a3b3c1d102f91cde02b87668d9308cc13946a38126023c17388d8855f0abc15582370c79187e0a981511de9182e2e8863e8c1319f435646038cfa18fa2ffc6a31e3517962c285aa8b93175c1c241978da61b440bc8197081514ce7cd8e0f1c61087e2bf880e827f136c10f813e88e315dc75443ef88e2001a0fcc34d06f9039e07381f924a601ca193c48522550c8e0a7814d1c0d015602a88e68637018477d405580aa488a130c34d07ce0df210ac64b106a21242c780d39afa08ec14482e880ab0c9c4be86e307de0c9c4be831b01820024424805501a6199419c83f10cd619f44bf85cb0c9a18a43138289094e0ba4175897104ca15fc3c340d380aa0c6c41a832712fa034c0608063003200244808e5912f6198c056921f1c523acc04f88cb0e3e15fc4b884ad215a129c4bf867d0861015618d8849064e25f436e80d1018201940318009126a015419f890107be0c7405690f3212643ac6d8865b1d8e19ac33e8603105e46bc4bf4055864e25f437186fd11021fe443e8843126a0c6c44e806500c6018402f80550a6619ac33e897f0b96182c3048e2904c2187c37b892507b20d441d383e50e4e1044209832304fa079c72687372192136410a453386361994193897d0dc61bec37e88810ff224d403186ad063214cc1d788c88a67187c149892507ca48821f8c66506721ab21bbc1391f0d0c9e6e1831b93060344060806107e2244c18d898512d61f241d688b7126a0d1c09c83251f250c6e1f889130002251c4c1853312f619441bb866b00ca017c37386fd10fa1d1c34e869b09e6127c22388b70fce0c6c19343f1930614cc4bd83f106ee19ac03180611c5a0d4437c898507460ea48d68934864f0c6411d82791c310c6e4c183770cd6194437386fd10fa1d1c34d869d10ee21241f8889d099a0c6c345897f096e1dda18dc31b064e))) (q (ReplayFast.packedGroup 6 0x194c43752ef8dee165439651718b0a45c2976c2a10471472e8e58412a5cf1b7c32888b6a5c70f9c23b8e86a5c34b5c6c98e86a4571b7c91540ab8d1602aa931c64d1a6544de2e58bdc9e1344dc1774f0583aa123a77ecf091e0a103477e4df384e22ff418382e684ab17cc1f682550bf50c4e93183131be53f0e2bc8fc2a5bb049445a52db868e0b9a96bc3e713094b5679392c986463dca8dcd147237205f295cca390c9628f27b5cd1d0c963482623cc3d0c96311a521ca43148a192c5264cc183b6123a521c6510c92290a56dcf6b19822b6c0f58a3c9dc328fc50881ef1369357e6af8ee115e1249e49385649ef31b4c36c8f78823b04747a650ab8d160e0a71dce3b0ad50486090818292171954485486b8bae4ae2081c10310d5379e1d68de692b31bdc4ac4deb8c9e37aa764c5731d912f360a08bcc8cff197433f4f5b80423d6a19ac5e30669370e6e187d68007071c00142d585aa42aa8e6c2d92399495602192e4a33f041492a4f3d811e4b22553c5d71e79037e06f8aa692270ce448946038cba180a26ac66509a9464624e807e83a306740e84f018cbe46424bfc65d1e010766043897e830b07640c2513781f202f275fc6e31d7d1a0632e8680a00319948cf42c58dba0b127cbc6f10c313d6e0068f968177071c05d4dc39b864002519c655226d067e07a819e8ac7158c5194e718796030c06291651eb60454738524f83ba04540d2924e9be71b446f952d3862609d27b5cf6b03da07d45574f6b9ed6283a2d6c5770b594b463a39084a59f0f9c96550a38db21b4483985612349082e105842683f31bac0fc4701867a198c85145238a461c020b0c59d02c142163299084a59b09b411c52cb869a3a7a7a3c6f720ae0d641fe8f46978715d40af8bc28f431e8437e52c58b8a2f72961c3e30caa219a435c4e510d548261f09208a57f0f6477852bd84c6429a95dc5951fc1434632a90d0a5731a2c05586450cc21d4a95bc6f702d94ad636f8cda9eef150c28885449cdf094c83d445b809e116a735cf771cd639ba959c10104354ac613192ad82720e02955c3a1254e3b8a924c3a107460c4c924501586d61b4c3834e17a02a3e0c0a88e1691ef0eac03d438982be0f740f583e711ee0e244c252a9864a4372952c4a71032189a951c4230e59472e8e5837ca5430f9439852458cbe491294fc70d069a21a2591d28716454a768db8424952b113467046cd8b8a1ba436644f18dea166434887288847108c21084f10e5529ae54a8a6d07b229aa54ac3df07b62a5294dc3e307ba2e6271dc17d030607742b24ddf9bbe38ea7c4c8b31f493dde04b8e6b1eee0b1c7c452978656466a94ac00f004204c2949c3131b414a3e097812d116922de38688b6a02719f473b500b8dea1cb2247c48f0e593a468058e910582404a26fc4df095903ae17f827b01d5485e0268049036d10be046842e80af015c13e82f3242d086605f80c9043114ae0fc852b17b91f7e31487df0781352e1a88e011a954a3608a817ea5173a8c25d903e9f63011c7d85289a08e12ec75041d1822a07440bf5285865611ea078c0f10e0d4a06297852d22e549fe2cb8f4291bb199446e527d8042003412c5279808647825c0cb810bcd42ce33082a305d94216282869a81e703cc38f498984ae11ba2d2c989202242142d290829313262493c827b2032169485952799c0e16947264989931242c275dc12f1d7549d633e872a841b0f9c0f5820ca4df1bf41929288920f241c2fb44538b9e114a934c12f06e1418e0f584130ff215ec38d4d038dca340a4a7c1eb129d3aee128846e904f161c41342b7a0c63b1c75682b71d7528ce0ee8a32a4cf07748ec435d86b20d72931c6d10db20e82930c0d504e11476332851ca4bf0d5c096847e8f870f8c32d809f0af61f0a85fc649217d497633385f8a4b705d41ea82d90361496632f82a911a64642923c00d025a4402834c6d70d9e0e7a747c6550cda172c747486b862e21aa076c0ed248d418e83190bb058241a2831c2c70576418a8d8c1db2361495618586a70689494e2e08542a49f156c0bf467586c619d239bc3050e6d478e11791e305d949261198270a48f0bdc91752458ba217e2921c66105dd455e0829156a483138c2d985a08c2b183c30a86da8c231834308523f8e4618dc36d51f38e521b3c31e51578616499a3a6c3d90e993de644782b28e6f0b4c1a140eb81d61cda61ac4ef18693d360ef814a823f047408f4dc580be03f406d4675887219d208dc11b254d157618884eb0c72371425784b1004a157472982ac9ce302940dc4c758e1231d2714c04d0261064e71481929cd739ac16082b71ce139ae73582bb1ef13d0e2bf91569cc732847648c9e98eb1c2c3868c748f731ee47a14e619cc23d3425d8e629cc3130c25b8e6085f7022c17d51c38b32058246cc05108b919ee378867b11b1383e1ea81db079d37567638e0f1ba92cc60e48dfc938b2cc44e24df19ee637c480c4b31966207d40f68a5896632cc40f58a5e938b27144df81ef13393cc679c8de104fa3cc28a3c12102f901fe07f807e8ec7396459a45ab83ea1d8c2d55133875a325a838c487090638f27e2c0fd01053efe2ac8d7c9ca3197413b867d23e63f8435585b31ca13bfe32690709d73198c2e786830dea3bfc30b4e7f8dba45d23bdc5770ef516b628285ac9253) (q (ReplayFast.packedGroup 6 0xc446ed4613861e3de2244c48920e23902307c1e123d23b8a306c1232201157e65b84db8fda1a72260c66d09821a6a113c5d5044e17d204dc4db013506260c4818f03163c920c4ce6503123a8226dce0d032a062473d44bba09e3bac05b8f5489731f146f5449b9f7a414477680b71ead0d6e780922685f70c9459a42019972330c2c38cb08397021c0468e8a82871b6c02cc55f09d24582001c043044e126c001877912e24614062888906ce0da424a91a30df20d6c09983a103964b9406e80c7017e49cc224849d090208042d1860f09b60bec33586170bb212bc25d805921ae130c75e405989a20bdc4b5880700b2050c0df84b92051050e0a187fb01123fda25dd10721f612ec76544b99d2e12e481544db8df2017c2eb92fd0732136c8d642fb86b604cc00182270936010c8c280c511120da44b886f904021de41b384950742072c9728449018e02fc939805f05f618341cc91ad07fa136e7c5880285f7185c2ec84af221a43fc25d8ece8403010c0018971230a031444483690df21c1c2a141cb8df202fc24e88db1ffa1c74393870724a5000e113800300860bea001c003119225c2001c4db044e0d8c90a92df0086017c00190a905320f4411783ab230a112406181cb040110366b28d3b1d92353a100c22f0df21caa0e5c6f90c1a18441cc849900fa150a03cd28b2095000e4b884db0756080465680430df20d6c26d9215044e126c8d1840d06c6297436d805f230a02fc1cc80c3018e1ffc96f84490756000c2a1807d01ba0dd4100823b0c2601e492a87531e02409c0e587c3a13e133618e832517cd072e8408e01159630ac6e58e1f099a07ac0e58d9d0f85380653f8e5513c101e626d921506b64b7c24d91a300060ad403c4a5d89b64b7c1ad813308920eac00184f30086461405f854300fa030c1b1805f1cea476c0c044418dbe34aa206c4db242a089c37c90030e5508060218a5d25ca0ad4220800309b6089c24d8363242a4b7c1ad813300be468c4b8918508920dd437c80bf018e380473a83990db601e68b080791cca3cfc10084b91e6d08062068f2680f301e476a8ea3081a05347608e81007606241004079816e12e403c4e0180be010c11384db242a0d8c4b89185017e030c37c87ff0c1a1caa3ffc3990ffd184e37c81090216043c45a8efd0c26185a52ec49b11b61c7426d92df044e094c01f81b9204e191c780844106c6010c11d825b00be25c48c28601017e0e4463a8a5d18aa24647788d038af62b2252ecc750ada29ac52e857308c5297652e8d0324dd30b6192832114a5110611d825b00ce1c0c43e87af05062cb209ec42b0881000e26d849b0086468c4b883ab0006409c972866524ee150a001c043230a03fc06e80c3017e136c24d8971075611248d18363242a4b7c1ad805f092a150c46486f906ea089c2d1807d185a183430883990932378c09e903b1e4a3a8481990231fa2063c001901f0d6e4a2209ecf55021604f46bf814d136a26744db89a50caa2d6a616c6f906ea185c61688b525ca042415a904f1eaa04f60a680b7027a3b4c2068ec48fff39c48ec44db86da0d444b844b59ee63e842068f928883017426d87fe87331b6c1c8c52f0a5a009a1c3cc4b19a60f9c64a435b86b625c41cc8391208a0db21adc9711b5a25c41ad838700864614062888901fe031c05f84490936017c25a88b3044e1be47c484411c013e2601384af0246175c36d46138c22048c2a1807d02f912d64b8835b070e010c8c280c511121be407f80bf0892126c113805f1f12184c3088fa5004e14b425a4fa58936010c8c280ff018a22247c4861312e20d6c1c3836908921be491784b49cf33eac7dd84c31cf112d684d84b511653e2602f8043230a02fc062888912e20d6c1c383691cea1be49744e758daa4b72738c0230246453a459c8b31f123e9473a435b86b6183e4b8835112e2010c8c280c511121be405f805f0742183c45a811506d9183e021918512e2031444486f9018602fc96f82270db60db409191ad026214b40d28e7120aa47621adc9710086461406288890df2112496f835b0c1a0d441b68117026246fc2a1435b86b625c40219185018a222437c849b239e183c2ec86169f4b130c7d9460f92e2010c8c280c511121be407f80c7017e112411391ad0bae3eec45984af1f4a130c73a435b92e2010c8c280c511121be405f822700be183c239835b235a0db2071c14d01c5427e5b98b0906422cca4b5c4d10d32142217dc96b04e1072e0e582faa08b044c939814487230e444b84ffd8df230b42e7832b23593f2682990450c0e40627b6c6531ff93d662b985cb0cda1f32726c4ab213d2b6606b84ac85f3145c357429584460be414a45df9c561a6472542a1a19239320e3c6610bbe0a8431f41c5838e07140df81cb1f91071e56c81bd038e3db256ccad91eb14bf61519308a5f705ec917c52f0249451e0ed83c9228d130626091b3896e189a0e6c1c3039a3dca02dc05900b63e1a8d6c05f008246b2789c57b15691f1e36886cf0ace1c7431f442387c62e22178c09f1cf10aee7898e64821b434c77582bb21e1038e01980e3057604340c791b28403042c10087c68117022c178922e84ab23941fb83a9084509363338255049a234a5c0c3df0cb20c741208b80a5f31b4c36b8618a5ef195c32d8bdaa5e7149c0af92a4a5e3) (ReplayFast.packedGroup 6 0x1a2c678868f0cd60344676845919360c6c18180c303ae07741e982a3054e2eb41a281710642362c0f78ab887a70f4c18d430381a23d3a153c70b06360d64268413b8e161c24679867d19ea19ac77188af19ed0346385870919e604ec3778cf701a206ae335867d115e33d2068c13b0da61c2c3848cf3063603441ff82a7079d0346000870b0e1233cc18d813b0d9e0e145d6845919361bbc67b86f718121bd46788ce50da6168c4a18941128a1c4435d870f0e2619e423e867f0e5e166c06d80dd0d860c8426d88af0dfa1e5c18183e90ce621dc44087fb0f821fe43ca84170e8a197c1e78cef010206ac35e82411b7603446cd47458e1e1c4c31e863f077a12b41448023059a052c04f84c31af604e40fd46c3800219e438589450cfe1cbc2cd80db02761bd43848cf306361b3c1c28bad19e21bdc6048cf50cba216430182f91572020407b8b3904c6027c6bb467f800219e4385870919e60c6c09d86cf070a2eb422c8c9b0dde33dc4a286bb0e260f9420084db01b633d428b865d0e8a1aba33cc70b0e1233cc18d813b0d9e0e145d6845919361bbc67b80c70b321cbc1f284db19ea0cfc33f44db8d761c4c810413b8e161c24679831b09b604ec2cc87aa89b70ffc180c68f0e5504ee38588f919ee0c0409d44d198122ce423bc70f0d860c9426d8bdc86031c2c3848cf30d1633c43e483ab18122ce419688c282770004385847719ea23e467b89451fc247142cd80db01ba1c2c18d83fd18120f9467284591936226438584591936250c4a087090d8a1aec387871308221fcc3fa87d30e8e0dfc1be869d0d4204ec18084d10eda2ce442982630cf111de000870b08b2326c3848cf3128a0c6c36286bb0e2619f432e927524062ce41f283fd080233c460480db04c60be41be831908ed23e6000870b08b2326c3848cf3128a0c6c35d871311f233d433e865d24ea0f9420080db05f21d1618c874491f31c2c22c8c9b0e1233cc18d86bb0e261bf444087f9115e19ac394872b07ca1044470c321175a198415183850c82236e2ee88e6915f1aec385845919361c3c3d08899864a2ce222cc00106361c2435d870f0e160fd48548459113216542cd859919e622bc67b88db0e5649d4335868f19ea036c3d082111d49236e22c88990b2a1c2c18d86d30dee1bd42338c0919e2020459c88c384c6366a457c001179a0c6a44cc00106362f342a3473580022f322aec65d0c11116618d870b08b20fac66b445986360fd4771854687d741cc36883f520161cbc7538fa70afa15742b2439da246421218dc70d18b10a7e0008ec308160a7c1c842a18d1623c2101d1bb037107060e087a10f2e0c0c26880ef255d07f62ca8a1683e31c2c8b74153800204bc88d413f820a4b1a08fc11f028900566ef8dce8003000400a83ad0f920052068c42b027d033e12986671131005600a88e08183129c0d440b58b0a23c2032c4b709863b9a031c4711fd2421202fc1391165005600a854280ab0d3412f83eb06f9005600a805500bd0186329846280bf00041ce8015802a243202ac3a90001005e10180b503f9005645780150b0a259c373915310ea202c46d4015802a252c09c800100ca018c030805f1f0e0a8413e827b1f263df420f83691ee6054c18d4015915e0184467894a8013160c38f40018012017c06080d111c2000419f806303e237f41b48f31115e054c3c54009802a2384000806300be0304068833f1bfa005c00482591292033c032924b0b76430c24f401580be030406888e100020cfc03181f11bfa0da479888af125e23e418e898e800322bc068800111c2033c22c801500aa1cd4793806100be4b2239ac36903e10156031805f00334044703827b2031005649788af03ea01540f587350cca019402f8019002a002442c81311de6144429e849f1cde1172000c7350cca22bc4708001125e018c02f894924ee1acc8be878b03d621644614735915e23840f880d1019e0304031805f068e37f447f83691e6225240a9878b0e6a084a0a9c06100be05340a98df4832b1e2c0ca8dd4929322bc470892f019e0304031805f00aa086c0fa878a91ff018c02f88e101a203041a38dfd115e07c449786470cce19841b48f3111fe262c192898e91ff23840f8806300be034406083471bfa0da411d8001125e297419289491326171c47f90591331297602f80d111c203041a380631e6222bc4c7c06100be38ac0a78f9291ff0064004853d11fd2636336890a811b02340448f608a9b02b40d840078a9a001a4b8c6e30c9219b43d0496b8e1648724a8c58708e1248e333885891ff117485b47ed87ca19ac81841f183e222ba3a4c3d925ad14ce32b8ef083e31f240f887490fda14cc4c78061129614dc7ce453380c2017c8a9887510161b9c299854311b7252c2ca813912a2149c29c47ff86a641ba3a4c7c912cd07c63e48967019e030410987ff033a049c10d858103ce24bc06887ed0dce1c7c37e88db10fe22041a9919707a20f543a487f907ca0b6c0f88157082a197409c88fe91b71b9c37e887f0e92055c09c906112451fb63f6890c8fff033c060821b22da473c1b685b50da6123a3f6c6f713191be60bc82a9087e393476842a98db20e4415483d48d371b7c6fd461d87b60f7453f4489a3e24a8a193c4891c960c9c89a435f8dae1b4c36c861d06be3a52188c63d0c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206c1538cdd11e616142a886bf1de10c5e335891083e3336c32b857318b2020495a80d119c6325c1ec871b0fc60a9c66e88f312fe1f5c716858509420f9414481f10d960f02153c0d107b240e44334255a2fe0aa488f420b8002197433e86ab0aba09dc8f9863d0f4a1b3c93a416585521b6a0b1c00125460fec24483310415020666b8cdb02c64ad4040825502c90a3e4268585069a2394603416599c2129c2b980d125e22444409866b02ca3f8212ac16318b217243e440818102337a0d0c0010dee09520b1c0811b6a4ad40688cd718b2337c66d8ce30ae6129c0d08cdd0dea058c4378911102619ac39481658b0a40f466a41638002034495a8db519ae24f466f8ce11276336c67184a70342337437a8163192e24fc12a8c07069a1b9c0b281a78a4e33520b2c5c7094e1ff44048847103605ac1dc915a82c7129c2b983d925e235e4777891110264934225844f05220a3c335866f034e058c77f85550d96161495083c282c7058c0b29204834f141c19484fa834306a4670418580021bd447884f10e5a19ac18b8f49122d02060c2867319b602040c281a119ba338466b8573054e31640ac92b501a20f6426892f11c3649345d592d7070a44bc60386cb0cd60a4c1f283c283431bbc7d685d702ce07743b086da830b0edc040818508aa0a9c62c8cd719c2336c6718cdd0ae60e541ec83dd09b62ad42c081a5034e068428c8cd90a0a44ac7dd8f551dd6413c227810b029a03840df91f8872b1b8c304408181021b541ca82a908161a2c4358f9688170e5462c840b0ce6134666e8ce10ade4ad459a86070f91102e1ca80810552134470d840a870b15cc1c28dbf096e19e2205c40b238a1d5c31ac02112ad0e561ca83b7a1362a9c8bf886a872b020495a82a718b2335c66d8ce319ba0e5426d82a9076d0e5637185730c11066e04f819a85531b448b080590f550206154871d010218d42eb80ab22fe0e5231ac081055215bc95a8c5919c2337459a87c92266181e2e480d125e21f3c74383ab180d17261ec913281030aa438e80810dea175c34580ab0e56153e8bf911e81030aa42b792b501a20a9c62c8cdb19c6337437185c9192e153c8bf8ef119ba33841ee8ab50b02146466c8505201244d41dc83b521a6448431c83f7227e020430390b08a9f338c3718cd70ade034477883b78b8a1b8c67080d107ba2ad42c0851919b2141489d90090a9e0edc74245c98dc615bc06892be85530aa431a85c88cf344bc43881f0872b1bbc36d868b1ef60e548e24635a56a335c70d8bab0e3e18bc8e283e50c6a19ce71f8c968c6b15cc67080d10f4518260688ef08b930aa48bf909b19ae0a9c068857318b2338c66e86e31de2136e1ed871f0cc22eaa154c2a909a3386c66b82a7077e4ad42b98cdb18b22eac1ed8cdd01a221b441c876288b30f6c75f438587b21a6a154c2a9070a4714205c6310e3d0e161548e1b19ae0e141e9c6f50d161caa1c2c573054e034462c8ce319ba2eac1a2c3db0dc63bc218dc3dd1d7d0aa6187871f0cc2376c3778544854f194c32b8cf881e715fc0008179068a102c09782a881a31c2466f82a71ca20e1415386ef01a20c6c1a980f320de0f441e791c5112e0f321c2c2a701e63b8a153c2a70e12337a153c2a70a7d0df600083911196009a1a2c46f06a605e490b843f22010c0e2be85950daa1b3c2b2863503550a9e068857d0b2a0c6c27f871f01e60a6414bc6310e5d0a2e36d81fd80020a2a0e0c52d0ac903ce18d840107fa11640798a0102923602079c0f306360ff422c86fb075e36e2079c1c106360ffc1fe845901e61b3c37a86ef0e4609d467e8c111a022cfc1c28263064a0d046cb40f383820c6c1fe83e50d8a1aec38980f31822340459f832508221fcc3e9837d04b6098c5538cfc81e7070418d845903fa2cf4079868b052e172467c8341175e2a5418e84551b5103ce59e831b07fa303c0e0835308020f9436286bb0e2633ec131837d23961f4c50e87f303ea432c0798bae83fb03440e0831b07fa0f9436286bb0e260a9c4f289c1064a10443f987f50fa61d1c1be8f6d04c607f41508a18854f034418d83fd07ca1c3c38982a7064a10443f987f50fa61d1c18183451816413495d434587ca034436286bb06fa3a7c1318ce719d216547d643038e260f9419284110fea1d1c7b640f381a20c6c330843f02f603cc66c42a78002034418d814106a60a9c18c832115f20af421f8251049605ec8f38398854f0c6c1fe8b0f07ca1b1438984110fe61f4c74f8b36853f1a2c2e441c186360ff41f284590e121b143898c9d181a33fc6758b3b064a10443f987d31d3e286a0d5c5950e5104ee75d829e81a31c2c3848cf3035633d432e813b01a233b422c8c9b0e221aec38787130c121aac728831909e633dc16291ab0ff216147d7841083571c2c22c8c9b027606ac7f081c10e161c2467988e106350706385813b035647141f2869701a233b422c8c9b0e1e1c4c20887f50e8e41ac35041ab8e1633dc35d86fd11021fe438584591936250c4a0870d0e1e1c4c0d58cf116720c9420884171b6207041ba82631c92366a0d5c69702761c2c22c8c9b0e1233cc18d85c9175a0c841a08db082771c2c22c8c9b0e1233cc18d866b0d1619f46788cf5035633dc09d83fd09a106ae3858709035633ca09dc13b0e161c24679867d19ea) (ReplayFast.packedGroup 6 0x12dc2618dd087ef0fdc70587cc9123166c413c6950e5d1f768b291d90f4f166c3964203840606da22ec68d08b919fe201920a8ce70f9c0fa8977259515c62b88f0c8a2f123c8d8872c88d7047c1d3445d90a6081c06d80f900f90fae21c845c87333bec03e40d181ae1a52040c08101a21cd42a2433d8b3604ec8ee838e85f34a541b8413b867a04ea0b2c17f251a49f4237413b8d960e3c3ee40f38b2a0faa068cc9702760e6466d80f301024ad466c80d121ea195c0b28ab507c2145a0b2c657166a034450981f51fce2eac33281651866337c66b84a7104e335209dc39919b603cc09d8080815f03dc057413b82762ad437791c3103a325c49f85c9166a036c32b846b19be171c3398bab1ca615f466b867f094e0be46034673813e2e0217cc6ef238624fc332839b1b860be466e866b0ce511ae33e84ff0b5e3f821ccc549010203cc66d8ce3256a325c1cc887701a204ec32b8ab51e2611aa1ccd15323aa301c3d38cdc800300041cc439180020e42443c0011ce90936000824c82070004081487180024a8a431c00124b12156000928090a7000448b484d800222d2425c001251d20e60008d4a9037000494e4675800219d2408c00124792036000915087db00041f64809800221523fec0011e291f7e00092228fab000444d433180020cc23e6c00123e11ef600091fc871f00041c747ab800244a23d2c0011c411e56000914c872700041c947818002438a3b1c0010f011d160008f8a8e230004469470f80021ef21cdc001073504ae000812a840f000410346f980024baa365c001236d1b0e000917281b7000406d46c180024562013c001004d1afe00091548d7b19946e1467f87563d1a33cc83f17b919ce5ee86270a1f212441f413b8b020b2427f833481e7325c0798ce119b6336450981f5166a141432883250d42218c41685ac81e7336c64b92b501e6284c55a8ce10ca215ec1f080d1105e1fc42a88b3481e7325c2a2808119b6335442c8ce10ca224fc95a80d1104a04ec5d5866907be0c840798cd70ae6149c44391750a1e206c1f285851bc605642a9413b927e2cd419286730b2a04ea339c97d19be17245098cd510b2335c86084a70ce604b40a28521180e04e47db452186a61bbc1fe85208ce7284c66a912d08de301c0a482e102723e3a31cd16d08de0b6c82a83ae8c1307bc3a74607864a3db22e4c35308023d7c7714551864a148e1f081eb082d05960008ebb02820d4c3778661054610fc37c817503fa059432140f382821654079450f800203447f0866b0d1a388c48b44db87c2418a205c3af22d905762c3852281030204287840b010205742a28541257619f426d451783de203a287c57d0a81136e37781610b2a1cb447984d103b605f429791b889a316544808bf70ad1122632b8fc288170574040854518b24ad466d840b0afe394c5d586590912034464b84d121ea1c6c3e284ff19be2cd4120831d1bd5102e205854089a300042bf86ef02c2165404e83ef0e5a0e4c90681db24fe245c2b4852d1f4512e6187927489130f6c38f86651755102e000857f0b2a027474e871f0d52145c28791f124d90fbe33e859503560c0c98386d10dee180c2db890085f71714374895c844b0a343ef415d8a820bec22a85450dde316404092b501a2165404e92bb0e5a23948f483e507f624f449d8cdb19aa284c603840b156a0eb40ae4035806a15a20aec3dd0dda0d3409c85951f363e5474f844b089e1f443ea874b0fb620442448985078214ec94f86cd02ba089426c83ee88170eb40008e9d22ae48d217dcce10a8a1bbc04082fb21ea165404e920d1e26102c6d6848e8817000406b8a8b122d0bee66d865118b2020495a80d10816165417d440b99b619442a28c5901024ad406884b905f7102c417885b192e336417d8f6c89733b8c1f28fe10cd61944068857d0816325c66a8a1325e21f3c417885b2596301c25c890b175512e61d5871f0cc201ec59a8cdf04762172244c5250d962414480440b87b2325a1f8c5c7253d02d633580b48787000437a84f11d050e560f391da870b13cc474432984c6472a18bc2290c050ace36986d706aa49d43ab8602855f0acc74d830f0e550a9e1a5836a83e307c473941478b323a72040c1471c7e0202147c3ad0e0d07c625c883a834f08ec47b4133861e0abc1548d728103051c04092b519ae316466d8c970ae6195c0998cdf034e0f648b884a707b215cc18b8fe08267316464b83d90dde034433e81f124ea3f8466e83e503c60954144830f17fa101c09986cb112104ce33e8fe10b0a1bbc93a83e5051e0d2c36083ab074604cc66a8539101a20d46d5858e851f0f64068889084ab460c46d860283e31f5c34186f50bae09544bf414781024ad462c81f119b60a3c37a868311e61f5c73b83f9054e335c47985850d0639dc068857319be338c60384a70b8e0d3437381a7028d0a9e32e85d712fe3e048bf82a709590a3e66b8cdb256a0ca466f8ce319ba1b8c1478e77180e0d340d385c7094e195c068884d0ffa212c41c862d117a163c1448bab0476244a147ccdf0b8e129c33587771096069c2b980d1051e1f32194c657034e404c603834d19c633742e290df0cfa4ad406887fd1072163c59a83f104822eaa153c0251fb107c666b8c5901024ad4068857319b6195c0f88cdf19c6325c25383d9110e)) (q (ReplayFast.packedGroup 6 0x2276324889c9d17193495248638126218a1b0c36124b51b3636f86cc9d0b198491b4c478ae63b623cac79519c130ee62386510c9230ea741c3e520612b5e55589af03ea2b5a5ffca8303da2ffa740d0fd220a120c887479d809e1e72211ce8107ba108a740ca9707b629c273ec7cb24021eca73dc3df07b22732731ce7b1cc62e6a73dc3df07b22e22738ce7107c20f644d14e77934a0f8c4e74e7595060f8c5bb4be997d20f745414e71934a0f744f94e6387b6313267cc3df07b22e525d2cb9b07c62a92557ccf9174a0f8c5574cf987be0f8453d44c78b02326438c87171c9a131c1ec893119f216140c244c78e2e131c5f54e5598ca0f646544e4d98ce0f6465548e38dfa21dc41a88e29c7743842314e3198ea43dc2314e2b9b9a118a65cc6d919722402714c43912c5388e63a84629c43276c4a78a769c3f30542ba8a869c1b149c94f423f91021fe443e8747064208fc485492189ca127a263cc5b18ba27d449085270272131c0c24e0197362e245d892cf13a50f3637a82991bc6402c1e6872a8e1f10041ff870e9bf7342c09c8a269bbf10047af900a9ba716548ed8dd19e0a1cb26e6c70d0e1231926dfc3690e223fe26ddcb0b07b62bca58ec9bd16162c7c88e8b1c97ef2fdc52b83e315e936e65a1911d168136ce1078581237a04540da460d8e3a1b6c08b860c80071b0400148d395920f84655453987ca234c29c4dab9b562a6c1f18b909b570f6c1ee8a769b5336a454d83e118a12a866d58aa107b629f26d5c3dd07c62e5a6d4c3d907ba2aaa64cc4f10dea165464c84d102e6123a6cec6f50001366e12782f888c3030c2304d978aee2d126b2c6f51ac9362e01187b29b03165427888f10d26214a21ec025087a1afa6bdc023095d2bb65488aed14fa2ac42c98aa09af3095c2294d7786be11cc3c04d7180da1b6a64bc57b192d35963498618928715ec4a14d4b8af62b1a680c57b14c101de03b842499ff142c28987cd0786166c90586c089c7138c2728728984b1b943738c2480eb0bcc03a4cfd8db21b4c00292f899f7172c70248dd81860fec10288dd03ba1094352872e92fb25f443b4cf99cc632a267bce311cfa37347e04cf58e1a1c245934cf38ae6344a678c6cb0d6133be86f8ef099db30646938bb70b26329219ec727067933ae36b835506ae316638888c0981715dc68e4a9d8af62b124b3c96718b22aaa53cca9d14f20f745c94a9d87c60f6c54e4a53981629641ef8a52955b33ac53c83df155933ae1f083e3174533a61b092fa99cf31ac7648c7299cb15dc60b4ce186d60dcc097878099bf054c1b84cdd82a61e041b645978b2e0f7c1ec8b748b2f2fa41ed8b76841308242cb468586121ac2213c36b06da49f4714423187f2143435884190d9608c434242f986aa0be2210d1170d7d040e48984210d66040c2134cdb88ea168266bc3f90a1a1ac266ac57b150d331e2bd8aaa90330d3440c49278afa249a0c7c18f05d1249e367892695a715ec2b98ad2997316548a3872c993b03e47ea4c9b9742331c1468c50992f15cc5684c5987c62e82629c7dd02e616542474c1197060f6c5f94c0f8e1a1c246484c0d8ae63052605c3e307c22bda604c34d0fc1301e2be8e3a97ef0f741ed8a52979b0a344944baf909a18623bacb390eea06e24c5c98b08bd2eb638687091729056e2ca81ab0afa0e440ad856486bb1e341ae83a6924f1b542ca892703552e1e3ba8e448eb730d43ad872897030bb417480f7065d2cfe30580370d1a12b2482c6f707fa41545fe8904967b045c09843318662477259dc65324c52ce6024804d03712cde2e789810866417a11cc38b04712ae637b88db15721caa57cc70d0e12314a55cc315074d2ad6201868905252a56526864f13bd29ae2bb8d1e94bb15dc6914a1d8d82127a50bc57b14b528063338ffe92e71b3c36b86d52492044c0a280d503be25ca4ccc0c501b2147a001c0030bed264e44b85c0931f172c97945978b2e17024c5cf090bf507962d785bb03c926160b7850c92ff0ab41828ef692fb440c4174977986a1aaa4bacc35093d25ce2ea827120d11e9e4bd81eb03de28ea0c7cfd505d502ee0c780ba86b31bdc82a876506b1101637b84050f4d259e1ef83e114ed25762cf872c92af0e6c359492f94d624bc1ee83e3170d252e012801104b125263bc849e88c308142bf817308c1251671d81150ad5250e2b98abe92830f848fd40038006127a286c50d0a2a036a30ac4730a62185249fc963093d14be296852f095e1d9c2b4493d8022200a49dc78d1bc5146e35580c70a3524be1f08a6a922f1c742dc86aa92271c7435646858d0a11d430d48e5822a060a1ebc70d11c90d661ac83fd1f3e0e9c2cd878d028a0f5c0108974921b194c4b5490586b20f443c683a691ff0ff44b948f982ee48ba41cc39110710e8e08983a291d3045409840d38c96034a472c3db1ae11f8614687e08a43270409c8b3682373e7c1fe85210236378a099c67d0cba04cc93a422587ce0892470c5a1091d11961c6867d260e11941244819851a3c3a12ac15f0a4e09523f0c4a70a4e057c3f0855684ab206445e41338266095246dcef50e55234e2c2900a9197057c8ad48c383d61d3a45ad18d1b6522be37a884d0db5226e2e08a8b091d1cc637a868b0e612266766910f098643f244bc0c701ae084a00ac0151ba6) (q (ReplayFast.packedGroup 6 0x105e07381d3082e21ec2c08b4d06821bec1d787ab21ba3e7418e81391789105e0e9800701ce1b9c37e88810ff221dc3ed86fb075e199c12991971f72319a0e9c00701ce1b9c37e887d10861bec1d783b30682105c2638cb70df6233c2a28d7903a643747ce831f02722e72467ccaf126e2e8c09c8795063e362c7c644c7800e1bec1d788df0f2a008c37d83af0f66233c59744178df60ebc49c879500461bec1d78cb10f66233a1d9c87b1246001a153c24f1eb9001e07383b3000e289437386fd11021fe465282a7168e0c942918ac2854f1b9c37e88770dba2504572400781ce1b9c37e8877106a1bec1d78e730476001c5019197098d001e37386fd10ee20d4739823b0c960ecc43d80e711021fe437d83af12ce465c00388e32462285c1928b5b082e104427981e707ce476c91d40078dce1bf443b88351ce608ec8cb864b0e12315477c82a7000d259e37386fd10ee20d4739823b07661bec1d7875511c624c67e6923091c7465c2d8475581ce32aa310c56d136910b6532820d16510ece21683b30c4231841a683e711f63652310c42d0df60ebc8b688fb0f963e72216c3b301ce1b9c37e8877106a1bec739823b100a10b4263ca290dce1bf444087f913860c947e389f4885b0ecc07386210c961b9c37e8877106a39cc11d86fb075e20141b5834b085a2d6c4758709098e12fc77c44c781ce0ecc31086e70dfa21f44218877106a39cc11d86fb075e20141b5834b085a32dc43d83d901ce1b9c37e8875101621f43a38877102a131c631442d8c961c243aa80078dce1bf443b883511d61b7438485c710d210b4739803d1092073c43a87cf000e319a310c6e70dfa21dc41a8e7304761bec1d7836b069620145a686e70c420cfc91846218dce1bf443b883511d61b7438485c710d210b4739803d1092073c43a87cf1636001e967800687670ecc65244458b2a06121d9c6e70dfa21dc325887b0b02039c43e88430e121b745968cab196e0ecc4178ca7193247221d9c6e70dfa21dc41a8e7304761bec1d7880506d60d2c596887d108632ac65b83550dae1b4c36c907b0dce1bf443b88750f9e20d447584471092238c0408931189a329c0a98473088a12843bb816b0cd60ecc8eb8620928f0bb47b382ee8f37141468e478f8a0a317a3aace4d08c50cfe1ec8b1a81cf1bec073854483f724bc0cdcd9b06a6465c8b68a772059039e37d83af03361e3c4b386630dce1bf443b86dd0902039c55585a30a2249dc7f68739231245dc4a391c1067e371481780dd01ee38cc0df8ecd02a2037c3aa879b128207ea555c6fb075e085c8178aab03d607bc5114aab955607d44d44aab8e1229d41ef864f1df22a6e2b7887281cf1bec1d7819b09021e3c4b386631536144493b8fed0e7246248bb833f128e47046e280f7205e38cc76681bf02a200ac073809f139d2a6e0cd86fb075e1e3c4b386e70e122a9454d8e77139e193c37f4a9b8df60ebc10b902f03da328a53bc25711d1259e1298eb88f531934231478f8336198c76044db87b20f7c57a4485869a4ac21e2c9bd179a26e20cdc6e70df60ebc70086fd10ee22043ed87f90f52136c676819b078a12143c78a9b179a29da3c7c20d03d62c8c5c843c592ce2aac6288c9b069a0f041e283e502b2057c65a89010b2a4bd20cdc9670dce1bf444087f910ee1e3c3848353232e45b48d3804d024e19340ac896f05320f940cd8ef91c42432c680419b92ce2aac5d08cc7033533b670087a919d9136e3d486fb1c021c241d78ca509b636a4729856f0c9a3be226dc6dd232e45b41288131022a378c1f284da9da70f844a744db8e122894561864d09b501d613e80749d9f479411782989d9715f47294ced8df60ebc10b8ad7205d1ea63738e010dfa21dc3ed87091d963b143d48ced18c11ea637d880506a627748d3864702f233cc3d48bb69d9738046524ec58cca3b0642c887a9c031b9c38486fb075e192c7008ec11d8a1fa411d9197125e3be450b82410ada29c2762cec11c021b9c37e8877106a39cc37d83af0476465c37386fd10ee20d4739892f1d8a1b748fd4ec594da090452c4ec19c021b9c37d83af0dfa21dc41a8e7304763ae683d836b232e0d5480080470f0e3a8e33280c506763de41744e018dce1bec75c87e904762014751915310ea1f3c43b87db0dce1fa4700859304822c6a75cc6e70dfa3a8c43b88351ce62cb4752c24117353a8e37d86e70dfa21dc41a8e7304763d7483d880506aa40040d78e529d4315e42314e97983e42fc60d4e958aee348273ec64f0c922e9a148c4a7194104462378f7906e1001e8a988750f9e21dc3ed86e70dba0d343a4892905224a7c4928111000d1bfe37f8a08890b276c2c989f680ff01fc2428e329b0325ac68b45f58952199c2fa86d70a9932f61f083df14e1251e73e8f9c8f5705242de87cb128d153689287aa83a705242de87cb0186074c2a64cb987c20f645404add87c20f7c5344ab1956207d456e4ad795ae3dc47818cbc978702746c042098afa0822339c3d90ce50fde1fa83f692b30f6497046138da632e2295c6511cb510de21b918a88833ae4404442f86a225620e5c0231eb5022604481ca878f1b742204397878e184a08ec39702390eee3868bc281d71c241dd402f805e03aa074c6eb0a55017602e842e80af03a402b420d87b20832408c08f1021) (ReplayFast.packedGroup 6 0x47ac49d48a38d16182a43dc3ad202920363dd87690849200e0278b3c8d531aa46fb47ed809e23a23d5c66d0d391ea60a0835300011e763348df687530b046e4402b805a00ac73240858752050404244218daa1b44210477793962d5402f8b188eab13c48cd473d8bbe393a37fc74110a23f8237dce3f0a891b1e09c8b548d4304e461f46779a1e04e46104671a3d219260f0872c8c5b2c4409c8b408c4331841468bb68c0b0a345df45eb878e2b2c6958c691842346c2e386ed215e23d22b6d13d0d4103a62e5866d01d108761b5836d009a08722a8c1ed0e1a0f743bd453b9492310409c8d3e8a0f30745a582631a59140e65484f99c7e34d222dc04f1006116a264ca6307ba2c9a263c1391f0512f61318e1689530eb445444518af615cc5394443880a1bdc2be84430b2a06ac01a84eb095e1344011817c88870ff497744298dee06aa20bcae502be353a1f4c605109a20321d9c6e30dca32ba1cbccb917d10e5656e8e7485ef1c2423141c38a0a194c84285ad08e21a8426e82f703861cf219ac093011e0bb217ec57b0ae62aa2166c2631d65097e1f38fb504c1091e2e78d9c84433a9c123872e82d7073c3bb816b05fa0882106c6d31d360e5c39541fb83960e4476881970002110c013418595922354562413d87aa383c94640ef8952094c92f847f0dae0d54388925c81cf02e462f406b87c20f7c4cf4007800e30740038a270dce1bf444087f9000e1bec1d7806b01de2abc073818507ca0f9c09e819b03f504f609e8a9f1fc62e520fdc6fb075e465c8b6829903d301344b741859da61044531831d14f503be035800701ce03bc632820d158d04f6593820d14c503be073806b000e1bec1d7919722da094409881151bc60f947698ac680d71b9c37e88810ff2001c073806b030a07ec077813d177503be67c86e70dfa22043fc8b2703d20f9c077895316c107ee37d83af00d6061407386e70dfa22043fc800701720d4c8cb8ecf234e03bc2de834117760f7c5a581fb063a3faa0fdd0cb17c610420f4cb0516de2c9c19091d0830b001c37386fd11021fe4073806b1a4e2d2c5dd8335027b432c1f38c6480d7039c37386fd11021fe443b87db000e1bec1d7806b0cce094c8cb8fb918c901ae00380e71d8a01ac6da8b4b0dce1bf443c86dd030a34cc1928b5b12d63d4c27983951a2d01ae0038ec51a4e001c37386fd10ee2d2c38b80e711021fe443a880b10fa1ebc41a86fb075e257c4b08e551a66465c8b6832516b608ec125815303d245043d08281050e141c27c85030bd6179c214825d04be01ac3638135027a14ec68541858dba34844b581f512a6345c83083e50ffe3192077c66310b1039e6548007800e279c00380ef0766039c56e870311021fe41669067030a0fa418e852303f50fa6534855117050b36073870311021fe443b88490f82001c07783b315ba1c2437d83af08a20fa420b864f063a118c29188bf03362a041468809059a2a3c2e584bd0c59105e00380ef0766105c07344518e0622043fc83e9082e0c746eb85231519105e56e870310ee1b748fd8a6887d32b741f443b381de001c37d83af082e2c441d98341098e4aa45c143b38c9a1c241d98b791bae306220bc0ef000e1bec1d78b0d16ee105c601834110f5105e5868b770c9e1c246eb8c010767198c4ee85971536118a0c2c70311021fe443e8747162e2bcc190890b131a10443358e83162903be37d83af01de0ecc0c243e98e0621dc36e91fb14a9061637d83af000e03bc0c283e90e1233543d443e98e2e0f8465c88b5151907ee38188810ff221f43a38a91064a25c434e84110fda2a3a0c2c0ef000e1bec1d786dd15061c0c43b8835030a465c5f491fa830b08ec1298e73180103be37d83af01de199c25484c90f2a114433b40ef81ce1c0c43e874710ee20540038b1103f630ec07783e9187a24541928b5b12e213cc61c8bc3030a30a42c28ec918450fa63818877106a1c2437d83af0b8e4164475823b232e1b7460f8beb16b60f6425f882e81df1bec1d780ee83f71bec1d7866510b21934077cc190e12171c82c823b232e339423183d917d5039e5fc80078e12039c077800707d207ec20b86490ada192437386fd11021fe443e8747185a26744cf89710d3a432c3f689b0882f2a5431041fb8dce1bf443e8747108621e438486dd134a26fc5088e7d139e39dc65b831f25861bfc506869d0aea1bd433581ab140d001e07780e70df60ebc20b800707d20d0432487090ada30b486e4007882e03bc00386e70df60ebc1f481fb126119be2da88f0885b07b45cf441781de001c07386e70dfa22043fc88770fb61bec1d783e90eaa066c57681eb041a10b49438b9687d303bc00386fb078b0ebc1d9c2531cde1e7426441d383d62ac2077c00701ce1bec1d781d3082e0ecc3d583412552061c37386fd11021fe443e8747114e0f1445189b901720f7c3a78321121645242d1841101de19c433783e91b19233e42c85428767105c0e980e70df60ebc4df83b30682273c43dc31f21b91eae3338ec0882f074c00380e70df60ebc50889c9082e0d044ef84c7863a437220bca110dce1bf444087f910ee1f6c3338253232e3ee44fe41d381ce1bec1d781d3082e0ecc1a092a9098d07a61f481e90829131e43d81d3082e0ecc07383410b021bec1d787ab21ba3e74190813915f9)))) (q (q (ReplayFast.packedGroup 6 0x190c31e868f103d25e62be85951645242637b8939074102564cb88d7125a242404a8978886b2cfc21a8036964730e444d48ad924e027400048ab9156228425188ac8e9f4a545e64387964642e43a78386973f07842474a819cbe3aa473249559c8617d405c47e39842343c63486731a491d9e2ca819d185a3742301ca731842346c6878d311a5631a430190af069a1f8c3664603984234d45df859318d114be2ca89550db21b4c5cf43cb87961c8c32243ef87de082c7bb91da841716542be88970a5e13442b28d7b0ecd06361058133031a1b3c30142fd95022ea45598c051966315c17e8cbb1812334261cc5b51ba105260f58c3881a3052439780d501a11a863508d3c98732a4c56792cf154520f66b68c4b1a8a2f9c5788ad31ab2302464a44c1898232b234dce530cca06bc17744c1920642041e38d3518d2171c1ec882f10de1a6c42d883d098234c2616c6d112012c5e2cd84068d371a6c58b4a978e1a1c24649449389262a5a60dd16723da1caa600c40711b52fee64183e7186d2fa61f083d915452e7e629890092d71e8c4b590b895b335746a88d3d148e0ac461f430185561d5c18047858eae1e1439541dda2ca47640ee872e8e9f1c6c85c87f90e9e2e641f38b8495332ea45cc89e1170a29fc1c48bd093b7276c3974a97a4ca1cb2324d1eb0c912a2e0c081db03ba1cb24edc757061e101c0128ad892e727fc1f389f092d72e7c4f044a5813e129221fc35308de10fc0d190b292533a1402390b292333684394490f8c3e3c646ff814f1ed1239e6c78462894b057c25244df89be1702461c721167e1d5c155868f0e5d22ee15d8f28912b10e444a43118db21b4c18884350c2612b46be80d7091d1c8639088e70c791aee08c857d13b51a067bb849e8c471bdc95b91b52261182637286e31a1115ee2f08f22897f197433e84bf02661abc36791810c0513de2d09306897f04cc26f8680888b239c256872f01ae13da1c2c5a1117508fe0fa897282b702740ad41698e0624bc36e898d128621e4433870b0e1a29a4627823f1719043e0878168858b1a2c37a82a125261caa14ac70d0e1629a45c68c4f1532182463841bd8e161c3462e418d8cba19f42ae86ab2302009426f40398a9600e454591da826719f4099872882d3318447d8c19194a0d341f38d94821f2634731810f031a1c3416287f9037a319c3868c4d0d761bf443e87470e1a1c2c0b48b88837b319c4618c4c831b3cec795410f831a043c5f586e718ce1bf443e88810e8e1fe46268b890ae605a68a4874f18ba16541c2410f931a001c08791c917f216541508bfb10fa21d43a387cf1956327c5018b9b194e4b2c82083e5097e43b4397410f800e188c08789190dfa21d43e78c1f1a1a4b3c514410f830e1c0c43b887d10ea21e43ed87470f9e043c4878c0d16f211148a48c1b097e4102087c6dd12d61b9c830834d12520f9c3a482611b2a40840de810f02d24a0c14a418d9f9a340c66a870310ee1f6c0c6857b152d0636373906107ce1d24810818d14e1230e4fa8a9711862e225f1c5c5253d2b967788ae50e16281a5ecccb5198a33243858ebe86fb16542be8a9506f90a5e14b83ce95cb3f347788aa517f22e6c64f8139013e35d253ac6f50bae3c8a4b9c1eb14e925c64b8897295032a045728ba8846f04f411b8bcda05a2e949464ae595022b925d2c0d5055a383a5d1c3d9105e1c6c3f887e31f712e867858130973f07ac53f4b9da2ea471c1f08aa2802b1ee400a814f11652d6e0a88fa094f739ac0a78dc694a30c843a6493194f62942191c93106463782591cb5b16452e4642884e10d55276e78591151289264e4c9847c92e325c432889da970f0cac8ca848a96c32d841014b778b7e2e1a5b0c0ad018647625adc3db07be315a29dc53b17720a346314b2397320f645d44b17a45635aa302cd350c0a31a258ac6530cae35a2576c2ed035e1c7a310c6df0c412b961f08a7e95bb34942828d36955f38dc890848722312aae91982e8955311346954a9f9a3615d45654a9b82be2b2a310cd9f0c42349a340c6cf0d012a562be8fa8951f32f45d24a838dbe2892540c3e307be2aca53dcc4b0272351253cc6530cae291253bc6df1f0901ae0358e768d031974340863c936b16f492b83d0828f1f343608146906739cc3f58d6a84ab293c4db8a31146e27fc523825513c11c4e5658c69177e346c33b809f02be399a19bc98d078e250c19b8a691a5e343460f8d2918ce34642e2858f069a20ca19bc6fd136a21dc389870b0e1a0cdc6394a738e161c3463c4a698e161c3463b4a559ada26446b44a499596346c63492f31a1d26d637e8ef110ee20d44da4885910a127a4dacdab0fd629e24cec6df1a51263632986570cb62f624b9c9df12e3195432c8a4492cf43c4858827921052586670824b04a233724afc66d19f5254e4fa81ed152d187630e929b15452506096812f06ca0fb436d493b8dae3f2a49cd2a70e590c1e1838004926f05447c3409b81363702498cdf925a906560ca8f309247392c2618e3c8f7339843dc8f40922b40fc71e81511f55242e2e7897291eb17dc48385d50ba6054a475d1eb0249238e2d98e3486470c8c6fa46c793961b1c58c40778f9a01da04dc09b04f633da46fcdf506f2387245fd05d0d6122d693d926a8adb14142b642c19eea3dfc1608e6c914f) (ReplayFast.packedGroup 6 0x5241468a7d1545052675b81492179082e86c8ebd0293129c4af4039a3ee049c0a4809d0b2a249c2be820b00723c2c2e0893d092e1b0c2fb41498682001c54b8be5125e0bf441e84eb15320c9475e8da512be15cc0a442098cbe0e9432f85d100ba00ac1b5804d132e24f459e8b3f0e421adc4ed41bd95b23544645815f15cd017602e854281531b445234099a0223df40a88e10810b357457381ef19950176268802b0f960ebc04286fb037a082428891f711ca24f494a8963097e15ec25986e10e260f1c37e8877106a212402e809901522eec5bc85c71766401494f8b8881530904054405d95f62d1c02e88bd963622f45a1495f813e2b522bac61d192e2f6a2abc263094e027c758433794b615d45a141bd805613441d7833711ca1f2c8fb81bd0aad230e72c8d30866f16542be8f0b066d06f62688943037a263421184628da32b9c6a88c8b0d42257a178c6c716120bc453344d189a2150a2b4c61d12f1152e09c82630581134601583690f960ebc04286fb1186134433188730e02082428888e508be1edc2b2841903c9134649e91f70f96035c2a584d10acf2a4430e84f9112220f2275c61d152513462ca857d0ace13442b486d109d606aa461d295127a174432f9245074a230c401477d9a6e1df45d48ccf18ae2fdc668477da0360d041928acb1b4a1df258cc3251b4d2a4e5498b08852b0a545b94aef87da3162567c007180a333c6698cb719a11df60038a97102e0e1c6af81ef17f64822234c469257913de33e855d0d5645dc39c81050efa13da549cb5d14ce15d45ae8b7114ce2d5458c8c091655088e5398ad5159e2a8c5758a9315de42bc25386e9044529f66478bf518f2324c13184a7013e42440578eb085f729cc65d8ccb16662ea46028ccf1966315c66985270dbe090417d4913a1be250c450c1bd1de11f1e656841b15950c5e5c28be1173229fc18b8bd0852b2dc45b68b091656427c747415d9fae24bc37e88810ff20a5477886530cb605745ea8ba703de29f220dcd1b184234c45a78c69062f057c4ac402b80560db20c9c31f0f4100ae0c9802b075e1bec18b8543041316542be85110b820824108841b071e1cba2acc5590e5118be1d285428acb0e3c3658912862f064c01583af06e20c5c93e8543066f0e9433483370b2a18cc31781ab0e5e1f1c1fd817c866f15f42ca8c07006a1b441fd872c862f064c01583af06e221542a186fb0b2a15f41d289010aca17c432f843b01ae05f40118fa323b64b7c24f41938122002c04780bf019236144638213230a0ebc6ee8193114100ae1b68371066e00ac5be927d03061ecc4a58fdf062e1c4e389825496fb00ac4398583075e1bec3318fdd031a19ac465cbe505ff30b469a402b875e1bec015927d12961ecc2a1823b0a223f7c18b84b311b2437c37e8877106a02a2111c5cb103102a602e8e73013323ec459405d983a37ec459402b875e1bec723823b0e02093c12b8873230a02a42c183af0df61c0433187b70f9a437c93b8fdd031a0c6420f813b067a12c40dd872d0dfa1b3c43b887d11821f043d78711091a04240158a2713ea37ac4e9402b902a0c8c2de802b15f60a0402e900514e22e24465850680bb2df41318bca805700ac52d8a8722822b12015c7c107c633dc6e58c2b1b820bfc015910305a20b2c04c8e19044601747a84337866e150a578cc951ab22bc4498895f82be3d8a281c3c718d230846988d0f05f634aa19bc3710476140c93e81831fbe0cdc3d985578e2628aa19bd0df066d140e1b683af08120dc47ef855701a22a4430e8503107a035c0c088918e2626dc52589ff13e228dc4af89e081af035406b83fb11212a464a18d8f152112162428d1915d3129c6994a91a1be31d42118ef08aaf0db41d78371049e197c38f88210cd61a3c40f8b3f006e008c250896d0f66060c39189431fbe391c2ab8713094b26dc4ff89f1146e12944f04a658cb6194c5f34557a1be30dc37e887710fa21d440a87470f9e155c242c4851451155e34e83190b761092242d0df1a3234342938c670aae057c5328a91090a2ba2410c65f0c16207c4108757018a1cbc8bd8424986f196c3298bbc81a347a40f080d097ef0c7c747439d873a16b25f4cbf719de1c2c3868b1e82bb196c5e28bcf02ba2f5218bc133097e1b3c18b4a4f800e29423dacc370f6a309a1c4cc93183a293c57783891aad2ace5f48ab307ba315a58bc68b24520a84818829d162d310627886f518810b161628aa6988316542be84d11982402a522cc3d148a04e469d4c3b9872314c0d9492b9256192c7834a9b86a6378c94680d71ebe209a52ac677145529466348c21195a2efc69b860514a11f8e65687e3145520ce4198a548af724f494a857a92e730ec6654895912a17e24afc34d02be257a4b5cc691a62343c68d8ce308d22a6c6c1458f878e29cc6958a9f2326163c698407fa20a43f403f8e808973306c25c8918829324bc1c3896b10de25cc3e78148928b483434a47678ece476a301c60319590f2e1ea83cb079d159e4a284af222a035c2a5856695532aa46714979991e2bac6a08d53188a30245f049198cfa246493a40398b2a15f401c85670da225e217dc34d05f530ee64583e7187d2f6e6b38c8b15ce30fc6a88bdb181234f2616cd310b962922034d21b00d12c8e385870d189d190e1548642932f)) (q (ReplayFast.packedGroup 6 0x19347504367a1be0d9c37e4095a1be231c19c82490cd60de4332809517d50e5e030802b010a00d472983790ade33d45a58b1b14b62d1c1ee864b19dd0de619c86650df6094c3808a01017a17ea14ac02b006a021419c866524ee1bea074c5cb02be3a2a04ac6fd10fa210c63280d3226e321201ac54301d2018404a80850056035c27c8c6906f234ac14a85950afa00d42508c211a6234dc1c4c8d50a1e32da1bcc667074a06168e98d311a6e19b417f40e98a86025403080e919aa352c54e83871a0503a61bc8061012a03a486f818505fb0c4460c418580c2025404280e906f20e2406b90df05fa16542be803509420d3437e887710ea21243e7818507ba48c45148d0d256234ba1c4cdb50e1a437c85a8ac686f300ac030809501d2199c1d282fd06f10e1e8a98ff3196d0bf686f8b3b05fa1b7437e887710fa210c1c38cb7116e2b121c3d0df0dfa21d43e78877102a12121bcd0df183a1bf41a6836790ea1f3c12fc5071bf60e02074d0df0dfa21f44218c6518ce2fac65b8c62812b2d3c03080950c9a285c67a8b1b21be42d452d4095942e33d42648b691d7e2dba042c061010a001c61040858056018404a80e9000e2acc1e28c69010a0f9c65640e9800e3b2c3e3409580c2001c04a8a97156600ac1b3901b169e0f141e3892b01d220bc41f885b159e097c6228c4918960c943d5425f800e406c54b8ab304be31a21b3c06100560d9c30985950afa0ebc1b5836d04a22e821b3c0070f8d05765b38b7313961b7c0ae425f8dbe24ac41788670fa21fc441f8837159e097c41940e981d2322a194c2731c8e416a18bc26306f22bac9048cce81d3359c6b48d63187e25cc07442158b8e085433c42498cca1bec12483170a2a0e348bd872e863731cc6448c8701823212042c095078e0d34042870d1a4a2b2c2448cac810b2d9c6b180850652332a18bc1490df5018601586610c5e0182113cc6718be254c2d6406180c200ac330800880c3089c0308c691a560a56610834d22be29cc104ca2b012a34c46878b4f0cee1b34131874b070104761f3920880c3089c01586610e3e15bc86f811d0df6231c0c1829500c20824188c65705fb1c3485a8a8684131bf443b834d0e1a1b740f292e7157e2af41048ac483cb1b746978d1903ca3432030c8c7052a1bec0c186610e3e15bc03042cf95c22b3495889ae80c31c345618d2907ba018214acc6117d6437c14a834b0567317436e86fd10ee1c2c631820918b50a5646386fb0306319c86f86fd038f21f44218877106a2c6c6318c5b0b8a098c3f58bdd047619ac1b881c70f9627d41398376823b0a5438690df044e00ac330871f0ade04741cb85331831047614a802b0cc21c7c2b7811d0e1a437c2d88532823b0a54113802b0cc21c7c2b782b31b52437c37e887711021f6c3fc870d17b204741f387490822105c0af832514c10a56113829518c10ace33e8916852b16c432b8912844f00ac1298e428447098c1bb42198a0a15c2104c5271dbd07962e28e0c8307119433e814987f20fec2868248823b3534568831b1a9d02a66398c6b223a27da04ac095184e1ba462240958dd61bb46a0402b8a8600ac309811d015213ac04a8bbf0aea4bdc30e83c71186088c120883b0f8a0792054c11d0056184c04a82b314e60d5c0c187b31a3602a45788b4f0292062e1208bbe829342bc281411d8056184c04a811d21be0f1c1a58943029231d437e887710ea20d40c58209176640143a185c70d7108261208e591ce634b20c5cdab176e344c5618d0718c21f846934149a1be1bf457d887710922d1c45e8b4a823b437c0158613012a0acc4c689430846228204ac543041218740c5802b0c26025437d802919d620f40a48fdf0da60d8c4389147023a0c5a104c095005200ac37d8613031633ac548418b8056025401483570df60d543888f00829305242a1415d96c62cac2a88a66829300ac1ab80950df60d5401487110dae17e43238e4319d6184c548894309f2187441e85690cda30b204ac02b0db21b4c3648357012a052411d836302ba001c0c588730b0608240a58f4d12b908261b3853f19d6382c48e88d7125a0864251418b800e1df414a415d8292025401583570dae0acc91c865f132e1b0c25587c721be05720a4c02b0dae390c8c78a4e812b00ac3098149000e02545278ceb0a8905261048fdf00560d8c11d83570c26060c159865f0e3e15bc0c5856f044e2fa486f8341125e0522113d0df068224bc0a48038841300ac1ab861303061b4c1138007059e2f9404a84eb05fa33ac8e1820908fa106c4b58222859f00ac52782278dae197c18892448417171c7c241e5977e18141674103849e2bba02ec65f044e09ca01cc6530cb62c1a015c54300560174213402b80ba00ac1b5804d11d204c401c8119120100e601588e500721bec014805d06d6093c45a87cb127a082c2b386630e3e1c0408187b70f9a07943654317912213e2105c5d10cbe20844cb88a5167d062e5a7818b04130c5c5d4418b94e62d3c1a08a65195a0c745658ebd1fe236940c583868293052437e88750f9e08243298ef116322c8a104cba7172e2f7c7438b82829324bc0a4860b0cd6196c778819314d1052637e88770f820a248688a690cb63bc201cc05d0056049c8fb82090072198c1d2800705fa13ac54c8f1d07120c741058e49230e) (q (ReplayFast.packedGroup 6 0x3bc01c42a598fa28cc5c940ef831a2e246338a3318bd033e2e886fb019e497c12980ef248a0d9497687108073063401c90f70dba2c6c38682a516d62d7c5a98b0316ae14142c383db11190a9687b870d15f611645a642438dba00ac42c86470cbe199c33190df04861c648078c0d12360a941c3915310f23602152cc7505ee2c6a121c02b10b2197c63a90df0cc6199c323824305fa0a94188cbb9061f0f6c23142a5854a307460f8b790cda0c7c1ed922c854b1b7418783870b96343468c82a517790c3e8b48bba85fb2164323865f0cce198c1218c6310b2198c32f8c6518ce0e1c5f5424398ea090c17e82fb85f62c0a17ecc7521be1b7417b42fb87b633ba17bcb4b15f62c445a18b410b960a9625385271031090e5938b251652030458f41cf971a28cc63840d1839e001c06887e2844f19343f340d181a2089c47987d70d06166c20383091dba1512113c1cf0056001c06882270592180a113c02b075e03440e780070cc621644b48795004a008c0088aef0a9103460e780070fc6073c0038cad039e001c1138b4f078e240c8e980d1133624b490f891c81a3073c06882270056216433486f5000e0ebc4b085d9087a1b6c1af847308662aa487e42278a8600ac0e780070b0238bc52840d1875e073c00380d114aa3e720f8c6570ca62d920e7c02b039e13fc2c08542839f0b142a183af0056216432f86610682043c17d87c321b906f644782ae831f0fe4905415f92c623641b8411d8cda129c282889c81db19ac1ce40b5894e0e22055cc0f1df1025618f8ba8810b195c6b0403d87b20f8452b402b8056021401e88f30fae1a0c0f18095080e135c12440958cca0314199830f031d00f605a82f7016a07c404a808500563f4c0558a97169e31a469b901b1a6a2c541e38d2b0b8e21b453b922b108e00f411e81cf1a1e3494610834d044e112c417885b0a52259456e873b0b4e1dec84284fb0b1a162c07640ab8dea198434582a50155025605a8c69048600ac04280b503e231a404a8fd3037a0474495811d0dea346c69a8acb094e0c4208ec6f50cc21a2c05582a10e5613a41fd85a0812b00ac04280b503e231a48af8a7315be34dc7e983c7037a19444378cad012a204c56582fd023a057c3da431194e62b7c0af86df10de2444409866b2216155217ecb5d023a30ba0f8c08500560b3c0f8809d0b2a31041e186fb0a260bf20f8c0b503e20bde634824387ba2b2a0f8c02b010a0b3c05a915f1fa60f1c7e78a9723a631a40f88c21069a089e69a85c722d61bb468741f180561bd45458085059e13c42588fd3016a359c5738d5102be129c3388a470d423d8205ac02b010a3f4c0f88db504863f5c05a8c25181e0c4477840b5805602147e981f11b6a090c17b80b517d60f7454340b58dce1bf443e887f0e8e20b411383dd158211c405a9084844f1bf443f882d044d0bde7eb836705ee30721b3c6e71b9a3bc2152c5590e3d07c601581f10109090e042802b054a1bec121809d19fe0bf2121c943010a00ac16784f109621bd45458fd30ce2090c1b3431195920f74633424386f2090c1ee834f072e0c443728a88872f1b7437386fd158e0fc443b434f957a149c55f42439636316c37286fd10ee2fac0b5c6e518ea1b746328c5d0fd21f9412188490b8e0ad42938869123e0d3c253844b02d50de663083dd15a22a345718acd135e129c1a681391b2a0ed47b0436798ea36d423142cf8dea175c330868b054202ac1d2903100b2153a152cb17000d08c62e38e0c83e3175c330868b0c7e08bc55340858056021437d802903e223cc3eb868303c608c204acb6316aa299c04a8b5c852b35e46bb42118dae221a0f8c543005602140f880290df633fc17e82a5042213e401482fd102e0b3c14a88f0859f19ac2ba85c714910a562c285eb1a1d0846015808500521bec67f82fd054a1bd4545867109e207c42e78d79052a0b3c6cd84b101622cf4349900b04de166c4c084a501b608442128dc501ca005217ec59523b608441e142a5805607c437a82a506ce1cac1f282fd066e387c64b845124760d346ca906d1bf50bf621181f105f90d9e0f882a517ae19ac1b3842305f90d9e19b8e1f08a22b4c373819285fb2f5c71142a583e200ac278808500521bec37a85cf1af2363c14a866b0d260b3c8058671167a166c4a180db054a08445508425063237143d083230dca1b9c4f442cf852a1bec2e78cff09e21bd439387bd0b821c746cd85f30ed203944c042a580520a54349866b09e212c46c786fb1af2173c63a86f51836402c3388d9b167a166c13780db0422109418c8dc5064648b451a89fd13be27bc7468a4c852b173c27886f50e5618643de8d9b101907c6042802b0042150a01ac68b0bae00d2010c6f50d161cac15085d700521bec27887bd0b2a00840128473101a3d2a042c02b010a1f5c37a84b91c5a001c70588091a562d3c69a8cad177e090418e81f118d102562c383ba8043175c37a90ab06020a946ed80210a61021601582c5149d01861a08b0916e22cac533909f16ba0a340af8fe4806b11d4274886b1e9500ae0158061010a231c01a866506720de4124866b012a2d3c6958c211a6a08546984095810a231c01580351ca60ce4124866b06f215bc3328061052a0e5c04a90df05fa1c3486f834d0dfa21f443a87cf06ce034c16783dd1a3a) (ReplayFast.packedGroup 6 0x33fc5e140639ac230f45228b58805300a42a140558cbe30ca014c0210056165401480350df500a601580210afe0ebc297802906520db43b385450a2207241a0903700aa427c3638f8c80ab0ebc010802b0a5e0db42a287670a222164003865f021d00e66108d371a6202d469a40218042150a014c5bd248e1eca010c02901a21bec015819100422d3c01c818f09e233fc3a2859b1d3900e6068802b10b219841648581041e035c0a340218052308401580d10df600d42cd85990322008419e86cb1db90086015802901a21bec0c880350b0a2164010866900721bd42e78d79052a1b6c21e80ee8073457c68d8d371a623d6469a4021805600a40688c69069a457c42c8a730cbe00841048d2a806b06441078e9d19fe144c288850b00ee0fdc936872f0d1e0d0a014c0d10df600ac01c8055031e00a426b87d70d060fec0c68cfd0a1a212c358841906d900a601c80d10052015437a86fb006a1c0c43e887f0e8e20b40428063014a305a031c70310fe20b443a880b10fa1d1c43b80a900c63434514911d1a3102a637386dd18be341468882311a41021637d80350e0621fc4168875101621f43a38877102a1bd404280a9015a034c1f28d8700c62912069c6f520161cac2c2866b210a103201ac6f50d160a8439580350f3d02b63738a231a7231ec6a386fd0272149c43a8d87101614e202ac02b01a200a402a803921be1bec46386fd10ee205487b80ad17d6305c60c83d716f2305460981830b0e3b2460e40ada1be1bec46386fd10ea202c3e78877106a21f487b86dd015a04d40b5834d07ae064c3328e5303060ce412f8e7301a608ec33584d5029206b41c6416b98ba316c88e89f4826b2894689911d1a0d02b662f834d038d02960318c1e810b30f40318c3080ab073c014803901a200ac0c390df0dfa21dc20480a500aa305c0568c150432304a02ad0df0dfa21dc43a87cf10fe20b40b5808510fa1d1c421883521ee0d3402a81c7015a1f3c49281c303ba34244a68263258a3fbc29585ad0896113c1c084dd047a07cc09a41c39162070a0eec80b0f9e04e488e838104c634520e3ca231a0a458c956416ba1be05ac61e8c3118520864611416b869a34a40b5879b1a2615c4683416b9a72356c9588a38810b021432b8c18810b0d3404286510159021686f8653010a291479640a5a1be1bf443a880b10ee319c5f580a502d602a4159834b038d02a60548c7a82d70c6c0b58c5a839f00e458890df0dfa21d44058b451b72270a052d0df0dfa21fc4168875101621dc41a80a5039e07745c78951171507765198c7b04823c5a052cb1d164100e601480d10df600ac42c81910072063c67f84f11d3a166c3a280210cd21a0c67840398056034442c8581041e00e405282c90cc2035c5a6814785ea099417184491bfa49b41fc8274814b00ac06880290072029437d819121be160442c820f0dba051c28888dd09fe3a742c2859910360f9437e887710ea20543e780ab0fb620d40ee819316f107761ed81dd183a46bc60c41dd869a07e41bf853b0781051e01580d1005200e40528703015a21da08ec323145102b686f8d2903ca307a052c6fb21be1604633851109fe3a7463286fd0b0a21dc41a88151636339c8d78b8880730344015819110b2083c37d86970072198406b82f5014a0b8c93683f9028d00e601480d10056216432380390e1a02b46068cef07b62de2056c0ad21be1b748a98877106a04740c9cbb717662ee48028be2823b0f6c450900f1cb233ca056d0df15f60f6c4508573168500e65f58697163619a45c486970322437c323820f063e064c3cb866b09e63a740f085990b3600e422480ad23de09d406d80f721263e4c812873d04c605444fc40ad8b321b3c392926d05aa0d2400883828073083c6d981dd1c8900a606886fb005600e437a8fd30b9e35e401480ad076e0a546c78c750db610f4077811d0e0621d4405820504861b9c6088e30848743dc6c791691779081663b8bf3190227f488e8c6e823b034437d80390b9e00ac37a8fd31af200a414a86db087a03bc0c6866b076e12cc2928c1b18ea02b46c7811d040a090c3818e3110fa0f6c3a3908516fd090e87b86db0a4a1b9c8a98ef1032621dc43e881510921d1c8428bd31792456c1dc862a840b08145f78a3316e908163739153032621f49688b8e831b1bd4478872b0c2e078c66d411da1ee31d408e818d0dce36ec718418d8dfa3bc443b83db102a2bfc582915b094e0ee4867411d95ea2c845938b0b163e1b9c28284a71c621e5c15c90ce81df1b6c42c860d0a6100e606886fb0056231c01c925f049903062828d2081572d045a58ec9168500e601c82430056034446390f7018202b46c780ef023a2f7c62183db01550476371811d07b62ef208ecd8f18ea43dc77840ef918e02b406080ef191902b637d870110e6198c67587b70a9a44942b28103015a0814096901c81df1b8c6488c771902129c37e8877102a450c63740c198ea43dc34b8d8f018203bc18886971b1e43dc08e8bbb070e2de208ec6e3048903be17d834515f5030606782a50d2e363c060838701de0c7c5ca40c197da03045f840ef8dc60e1c3cb850518fd033e5938b2516422c7c2e5811c807300ac0688243118e0174067818d007230dc38690f721be03bc1878bbc81df43dc1228bb5176614142b88bb08073))))) (q (q (q (ReplayFast.packedGroup 6 0xd44010890507fa415c3c683a70eca00e62eb8d710e6100863a980170dee0d4401086d5005608a440f875701aa11aa015c017119241ea010c6f70db6223c3c2401780420d4c015846707ea025400b854310b20b5c9364017802e150a01ac81515d2155200bc095004200ac37d80350b320fd4936835308ce017c83e8171028204ec42c866920de0dec37a830505aa0d0c06e91a51b8a16142de822f051202ac01c86fb083a46f41b4820f030e12042048703002e21da039c4c3096e3aaa00bc5a301de37c407980170f32494409b807301be3ab2079c115013103be4248e97183902ae5a7870310ee018e40a80aa80bf008401583f5012a10741a9817124da050409d846705aa46f41b4820f0df60c148d280350df216646e283190b0a2164323906f0b7a0564117865f0c6618c41e9872b0dc2017c4e18a2b0e0621dc4e98a2902ee03ca02fc6e1013203bc02f8b4d00c604541208b8280bf111c0c181770292090402f4183888e1ddc0bbc0650f2d03be0778d370e062d3443b8063106a396c69740ef81de04545bc80f3048221dc3818d2a822b37c408a813791be38da08ac27b126d03ce41a81371a2623ec2808d0681df03bc43b8703169d03be41a8b470a562d2204ac02106a600ac23383f502820254077825105b60b4c212907501e60924343838f0662150a079c71f06a6119c14d82a307ea46940a087d90b064674851817b0ab622bc41340ef812a008401583f508de03bc1c6880109a903be0158021012a11bc07780f30a8503be1a9846705360a8c1fa91a5251a377c54d4095804200ac1a991a5012a03bc2a1802b004203cc1a98467012a05dc88983f5022a06342d79306822b00ac01080f306a6119c04a81772226468c8b6841f06320fd41e691a50b7a08bc39b9095018605940bf84990ba2008c36d84ad0dc210c43358fdf03060c8c17889e113e2292c08a89b6830730dc19187a1145105de010802b07ea1094010802b012a150c1fa83530b7616d438f82970441017e5c28bc700be27820a9ca7f04822b9a04ac02106a600ac23780950a85052652386a11cf102561fa91a501e64a340e880d501863d7c212872f068619f43a7402b80420d4c0a0802b012a3d740bc857f032e0f54115921700020e44768863b03f5025604a8542827b33a40134095804202540c982510056165454a83af026245b2069c3411bf903461e39175195902560108353012a0ebc2134095812a064c1298021075e066a04ac0210326095c127802b02820df42a1407f899a0252015c543005600841a9807f1eba05c40a0858101a20b2427f894b234e060c0978153231606744b7822d079e1c941ff87630b810346010807f10b20d4c7ae80d10cc20b8400380d306d22d3c65692a91a6d034e31c885881a3008403f88590b0200ac1a98f5d028249f44a58669030604bc0a9918b12de07f4115822d079e0f2c0ce872509bd00ae010835300fe3d74129802b10e6198c2c084f713b900ae010835300fe44940158141030604b40a983ed01a21bd421e86da81a3150c010835300fe3d740c1836902e247fc1298341224a00ac767814110b2197c2f88007205a068c09e83cf07fe2d3c0689037099a47848468f8d0d8205dc0698930827b0ab40629185206e2d3a087c3df0596412486540b58876063a03fc02106a6060c09e814903260b641b480b50dea06ac14d810f07a2150c0108401127a0d4c37a8e29028213c403f86c1113101fe040919b00fd06ae33382530b9e045c44a4183881600820a4c0b500420d4c0a4813d030607a40c9c8050041060e01081931009052605a802108de00847678193029208a45538353030640b20c9c0211d9e1bd41a985cf049e1b6c553902d174a12620c8c987193a0c9a0c7cc350c8106361a9887309fe05248d3822903072e940b2417797c2098c5c240398072346a0b5cdaf22e903460038ccf01a2334a0a4c35307aa383c0b2414786822c24533909f013e3b1a09ac327093e020208ac09f059903466688c05071233442538cba816b00841a98141075e465c8b6813d016a034414d82db05a61acc08783d108021d8c2868546821f00841d7916d232e03be02688e881af0f44927872c81a300841d7919706a645b409e8229009a25bc5e686630cfa10c41ad91790d5502d601083af22da1f2c1a9813d0652465c05a825305460b4c6da8007153e42046db90dd1f3a425c3638931062e41fa05ac021075e465c1a9916d027a08a4026896f179a174459e8021075e465c8b68353027a01344b78229179a02d432f834101621f2c19486e106b6218c08a83d107ca1c8c38f84310ade0ef40638897230a40dc0688b4e81a70c7c86b8ebd0986436a068c34101a230dc06b80d314522b247698caa81af0e5403584bd1559034e7788b1915c9034652d8a8f1386253c59640b5809a484c1ad40ad845a13d2054d217220102964a588d912e902162bf8177248d01de347868d01b500ae1aa82a68053092c1288363000100862a18029010a0084015809d00ee2f0c6208cff0df501de010809d0b2a00a4042802b014a1bec1078e9d0a26142c03b40a5805600842bf80291ca6216404281cb0f660ebc29780071eba0b847ce90dd195a34dc19286c6810b00ac0108661186500a601480210056021401080290dea1a2c0d58542810b150c04e8c410a8a) (ReplayFast.packedGroup 6 0x1ec1e3838b015636d40688fd70b6238ac0ae8a97195a34dc38d832509f61fe4422852315950346221903123161842055c5d710d6050c39840778a86005c1a886f7009e017c3a98037004224f4221918b0c22484481840378bae00dc36d405f802e227c02780210dee0d4403b805f01563f5c05d8db501d20f942d88e2b169e2a5c6568d37064a0342074c6f7074e044c49c40bb8cce173c40185f88157005c1a886f70042017c03b889f009e10142218fd3081e0e9c1f280ab1b6a250c63a81491a6e32b41928b4e815736d41e3894318ea05245ce8cac80bf005c02f8077802e227c027802106a22a9c2a186f7252a01dc497893d0886462c300813a80ef0aac3ab80aa809f008400b86f706a2013c02683690262087408c9248809f008494a804f00ee09c46f980c5065d01de00b804f00420d4403b80890a8502ae07483a681134a5437b8443055e15ec3338b8080ef005c02fc89f01e6008449e83510cc21bdc2a184050e3e0e9420785af23160e9c394923f00ee0ba407b82ec809f005c010929501de008400b889f009e02246c7892f127a150c35d805e8113005c37b8021009e04641a88113074e35cc08b91f7113e0d044979295127a174415b8afb01a62cc42a1877923b60222027c02123ee005c44f81310082013c0698147142e02aa027c021127a04c402780bb1b1e005c44f892f0a86110c02fc9431c76017a079c093011e02fc06592da81d3035420740df8892439c17340bba4721b0c92240a5856e37f4351402b803a007c2f04021802e008482a802a812b006c00f853080ff1a0c30c40618cc649da02fc1851a6900ae0158542806f0a8402c83be805700dc015823b002e23241a8805f08fe0b3c221854500c2199446240619b6a250c1e38c7502922acc695820b1a69017e015806124fa252c01b805f002e14c422185950541018601080371146005c46484410dee00ac1ba8fdf08862a2c4a18d8f18ea0d04497809500c234dc656807f1fea3b1c79c90bb017605aa04acd8f18ea24bc07940378a8600ac11d805f0042005c46486f706a200dc04a8251014a110c2a280df238619947bb848b07d61fba06fc94318ea36d40a480de814b1b5433083a50c85025604a8017005600dc93e894b00be110c2984095806e005c202802b012a10a404e85450d1e1b0405292df23b50256015803700be01b693e894b0a6100de00b86f700be1b54202811f0056149401088c906a211fc01b8443012a198c46088731eee1acc35584fd0b760c64335806d07ca24bc19180e91b462f9469a89b7146228dc4ff898f149503a650789a5141a281c07489f2812b008402f802b002e0d4423f86f70daa101408f803708862a2c464834115720f9404a89431b1e31d449780f31a6e32b403f816a806f48e43058f01006e1a3442a83bc82a71b541a89131062609c209dc44302d102d6224819a8113005c37b815280bf005c1a886f70276150c02f801706a21bdc36d85c300422324493802b047608b404485d7016a05c472985af11e505c663a8db512860f1c0a48ab31f0a34aa0a4c5b108c502d62a1867f080a1514497927d04b205dc0a2800b00860f94360816911e61a0c2da86b1063224bc19182551b46280a044c0170dee00ac116823b0a860d4436d892700be170c01088c9032e250c0448ab51ca605c42d781490e5219ac05a822705fd02d630486fd10ee20d405a86570bcd02d663a84630c9a349a044c543002e0d4437b86db124e232402f802b045a065c4a1823b1516064c2a285c3004205240448c751b6a118c2c7408984a2473c37b822d06a21b6c2ee866100da02d404481830337468c1754197802e1bdc497894b0bc2054e25f815282d31bdc1f98c7512862a2c1e381691a5634d40309193235e2efa0a9c943078e26340b48d3714e6163c6568a2b169e20bc03f81530fe2148a0afc43902bd064e00b86f706a210e402f815e827708cc8e7838b0275063e06190a0831b266479a41838892327424f41778dee24e41d341718bba19f4222918282931c5c55990591b5104ee14981378c22429204acc75125e025403040efa14a222c149405f8a86005c1a886f70db61744221801706a21bdc36d85d30c0200ac2f785ed0a8a017c7bb8fdd186a1fba02fc01700560d4437b86db0bda01b420182570ba6174423f8601004223240779185096602fc06386c30d2a017c63a892f026e189469a41379b1e03ce4a1846281df005c1a8802b0dee1b6c2f6806d0bde151412b840503021754300808906d9025619b88e6811347ac6fb8125170e127a036c6f700e21cb202dc2b71371008600b802120ae0ff437b805b00da1cb202dc01706a200841fe86f7239e229c1d389050c221caa010c01706a20dc411486f7055e005c1a8802108fe0dc41148251012602541e383910daa0a7416d82d30476473415a88c90dee0dd42a185450b4610143ec871f1bee0b3c2408a8b023e157415485af04e2022431e849b00b61a3403b81cd09160374083846d00ce13f473c84bb01de03cc5598b150b1d03ce38185b110fa21e43d7828705060bcc3fd876d100e208c284890d0b2103be4a181f10156037e559858e81572c6c5a685b10e1a3cec5a340958126008400b835106e2094437b86db03fa18dc04a83030a85025600b91cf0dee0d4402fc72b151623aa010c0170dee)) (q (ReplayFast.packedGroup 6 0x5ae1b2921882d31bec1d786ef02a630e432490f9235219d40ad834102cb37f40aec3231385056e49d847e82a726241a98478829304941454147a09e414c34c9024802f138423e8851002d050e4a28fe082772a046e58483026706247e881891afe3c42091c9270c26000208ccdb11b5e13ea08bc23b1d1d03a613680e880ef0d4403b91cf022e092c03d407786a201dc08c836f24fa047e0b691df11120e8406a814480ef0d4403d91cf025e04b403b411b8af226a208cd295022f045c44583a302d9045e1d0839f24c2103a089ce6505760b1c799410792da12ca077c70d0e1227ea074c6f30daa1b6489840df88aa0c9a06dc577176903463868ba2819f07b455240c1853e2c5a01bc6f5006d02ee11a820c8157094c2fa40a58236000a04ec5c90005025639a800281272094001407f82ca0602039c4090f4d018e07b8810809f002c02740578e1a1c24636404b8aee13ea01ac67d0c1500ae016805680473a1402590b280431b5c2e985d519bd005e8bb86ae8007150c011801700421bdc1a88859080a19fc278800302820ff482b88ff20aa3e7c0d0820701b61f5c818835d02b20a2476b85850cd61a2c12d861106b2149416e802b00ce00d468d8c471a6900d6381887710fa018c3d7828500e60c9448d80351a3101ce40a91c90aa63282015c5b3020d000e00b86f706a2000c0158251049622b4001802100561604132802309e2005c33f840506a21d1417a801b003e17341b48531256e1844337402b8042000c164802309e2005c33f8405113e03cc103874523b61b042a240038006008c00b802110b2160437b802b00e6252c93e866911e6165429887dd242e4892015c8590b021bdc1a8836b06e204bc01586690fae23cc1c5807f0bb6212c2ec808f0b6a1e92015c67f0dee175c34580370db610a431a82aa8007008c01088590b02005c37b8351224a173c333860d0056093c2f880a506d2024c300867f080a4adc00185448127027412340038b9e025430a80028057008442c865f002e1bdc3338c1b06a2449401185cf0c1a18041b58371259a15146df8ff9013a10da011c01700420d4401183fd20ae41540ba8bfd02ed008e00b80210056008c0498543156a222437b83510b0210141648873129649f405680ab06d2188a055c5810b9a02a404485610725008e2a180ab012600ac00b80210dee0d442c088590cd209441258265004604b41b492b711162422011c5810b9a06dc05d87dd0046048c05640bb924e0002055c5430056093c1298021002e1bdc1a891250b02216420285ed0db618340528369081e054a052c0890b9a0182049c017120a008400b802b00e6150a044c0a9040601245b040738dee0d4442c86610cbe49f4039812f06d201de972816c80e710142c086f70b9a02a43ee859508521a3c22e402b802e2414010801706a20dc437b802b014a01cc729866515da15fc1578635037901ce2a18073012600ac00b889f01e60d441b886f7080a249c21492ef1c521b6c2a284030a5a1b0461a894923b501ce04980a5002e227c6da80730042005c44f802b014a01dc36a809306a20dc437b8e2901e604b420281bd028a037c55c84030e8a1664394854509de248203bc017113e02ac04980a51b6a01ce0398db521ee31d4231870310fa1d1c726808900ee0c9465482910352329a055c01706a21bdc36d80930056227c07980a500420dc4097812d080a047c7148635170e2ae4157840301be28742a240a5804200ac33088ce812700ac2fa8020811338e434e80c10f1e19b41ec8ca680ef033c1ec8b2c80e734ac2608d36805700ac2a1404f8192013a015c021002e0d4437b858100e601dc27f8089013a00ac04a86da811301cc010801706a20dc437b80771c52160455a91c3080a04b41c98207091616548ec81b50a8a1124340407780e6005c202802110b20d441b8812f113e0d0402780770cd1013e04980bf0196033447e804e80ef21641a88371025e04b41b581fd00ee1bdc21492ef00021cfc11c4077880a0d441b8812d028a1bdc09781fd0db621648ec863506020aa4322868f0d1a42941d3872716ee214a039c0170dee008442c865f1836227c3318341080a0d441b8812f025a0dac0a28ab908060e2c84e815b00e625041f684370bed01ce05f804fa30a013a038c093009d01861f68000809f023c0524039a04a406413c90108043005c37b83510042013c48283fd20ae24f43c683a7007203442a1404f8042005c37b8351009e0184026836902622cf410e801b0232242c91286bd2491018600b804f156a00841a8929500c209c490887d680c3150c027806100e21994010804f127a005c37b91c306a210142078061113e0fbc53a84ad074e0f9488891f7127a258c479868307de250c2a28f770b6a3b7418c90e700e609545a78d2b03160262039c3f3125e31d473f8b2d194a3a94841807320ed01c603888f280c3005c44f804f00421bdc1a8840507de470c55a80610af609dc2ae81330676036a030c04f002e1bdc2028021113e0d4420783a707ca0fbc49e918b0db617440448873125e0fbc4a185450b5e018439483190cd6232c63a86dd1b460ecc4be86fc80bf238c193404f8042005c37b8351009e017c0268369167a08742e185d70b9e10bc11d8543088605c202fc017113e013c010893d0dee0d4402f80770176) (q (ReplayFast.packedGroup 6 0x4842bb812307ca47143eb900301a5048e07783f3144e2a0c09189cd13e604c61ef901682472a0c44989d2824326ec4e389bf137a365c4dc83e71125020e1aa8357075a1e048ca80bf0192032c6f38213230a1f542038082821f0014239835e820b464487386b281fb25dc24f40fb818a030c20340e583be2e7a06fc3c90ec1036631a822c8183030406c89ce81ab07540eb8ee2801f035400740d9864a0c744ef40c1863e0c74508408186561d6a03ec7830612003e0618346800b1bec1d7800f000a01f42e780d901c901f600286fb075e030400786f101be49e41b187710a821bc403e808109e20412078c2e10681037e00280c106e20d5c23786fb075e003c37885410b0230ea060c6fb075e003c06080d90b9e037a06cc3630de203c407e84211d12036494b40df81820d8c37d83af001e1bc43b8854101820d8c37d83af001e1bc406f84f1252d037e2a080c106c649e411d86fb075e001400786f108421b6c11685d90bae037c040860f09e20c9c08780fb0b6623c4805813702424664387879d01f2249c128821102b2048c0ca8323069e26bc22689ad0bd226ca090c081064e16e42d986fb1135037e3eb868323ca186a060c005001e0304133835f06e1030637d83af001e00140728455000a11bc06f83570a821b6400786fb075e0d7c1348c0702420d5407286f1026204ec06084f12336004437d846f058a0d0433480b10e3e16bc80587691bfa056a060c00f0df60ebc378800501ca037c098846f06ae150436c835f04d2301c09087b306aa13c406082af23360044555816b05ce1e1c062826f02c905ae17187bb0136056e4778a8114b5026e04d8323135104ee23786fb0fae1a0c479929325f104c623785410df630e2087c8970b7e041694b832681cb1bc44838b3721f209bc18a80d901ca3cba07fc31d021d037e0028370803b47149498fe0800b1bec1d7800f0de20d941b488ed01be15042c0801d045e001436d843d23162f0c95d85950b7e1a0c761889a81f703fc07d40058daa212c0658004803b1bec07e884b003a01c207ec6db087a417a06fc7cb06d20d9437d83af001e03f422d88ed127a150404080df01f604142df8df70de20be449e826b0d7e1b6c2eb88ed1f6219a4173822f1bfa048e47789151385041649e88ed0eaa0c9a07dc6fb0036466c19380fb1bed037e2a0893d08b623b407f80df0b6623ca06fc8bf01bd03fe37d86a9064e466c82e80d90a3503f61b492131ff103ee1a08f35020a061200dc0d92581003e37d83af001e006c6f38369009e007606580bf231221841a3401b8df6003c0a0801d04e6002c8f080bf0192084c065840700361ecc005813101070c8c455400f801e0d8c0b581230df60ebc3828771250a49e42a0818b0101016e02d82b700bf2c0457e8af315ee19cc57a40458d4e1ff200bc96d1f45003e2a0812302d6003c37d83af02b605b442c82c90e0a005c23e885109c2468200bc45500bd003e0b6819108de05dc00b808301fe03ec1338449008a478400680c302fa04ec062800f055603f40c44017802e15020c9c7832389005e0bb816d0df60ebc0b581230e0a1bec22a80170e3e238c19387411325005e38e85b9002e0c9a0bbc16d02d605dc2a0816b0cca394c09184550b722e4419341918a821bec1d7816b02da048c22d893d08f623b4382818b864e16cc71a8df682ef1994224808306760bba0b5c12308aa05ac09186fb075e05dc93c836306d205b43829285064e146403ec8590b7e062c172807c831716fc1cc4101a566035408041778df60ebc0ad8176830b036428e4183845e3924173415b91da1124041815b08de0dc406180fb0afe3f6a0b5c12308aa05aa0b6c123010105ae09186fb075e1c142a0818306d249e41b1928501020c9c6fb83270b7e16cc2798e470c1e1cb47f0920d06460f9427286951e6a19840c8816b02d9060e37d83af0e0a048c0c1846f030a3f140e484490106099c8f080c5018603ec007800d080e05f4040813b11b6490c1558189856e29c20c2c1230df60ebc0bbc5410dfe054c30781768307150437d83af0e0a0d943e588ed252a4a14139817683031b7c5a341778df6020419384f30b6616fc6fb8fe11dc6483427283e51e6a050c6fe866111de24540b64171962604e45a8410182020d1a0b5c19502d62682091c6fb075e054c091416d937226fc1d889c882b711246a4808282a74b4c19691c482471bec1d781531e02056c09185410b6616e47f0887309ca050a0b5c9b108d226aa0b4cb0d02722cba0a9c6fb075e1bbc0b586fb075e056c09186ef0c9215042d985b90b7e054c7f08e2f233e05a42f88df682d33b8c8748e431bfa47b4191805a82b723b493c8045120d048e37d83af0dde192437f815b1e020c9c2a0812306ca0da447a85fb0bee442433386d5124e08dc8fb8341175606f46fe8e6b0a422c3a091c6fb075e1bfc1938f010dde19244838257049e094c1b1812310b2160488085ed000243045098015033e0c8a091c6ef02463f7c860801513ca270450c8a1513a2269c2ab8a1a82b7150437d83af0dde192437f816b02a630e46e990f923521f7433a8e4302b60abc0b4866308be3fb442c92990e72101c0b68b3501362a144d38abb156e152c537416d82da0c8c55789a113460f9c4d2416d9b8204cc2438dca82d31bec1d786ef02d2) (ReplayFast.packedGroup 6 0x47840378e1c80bb04c40018c171c8e458c08f4035809a00d465180af1a461954073805d012a317c38683db0246349477886e3211e347a0b5c329212d017601a8ca300ba0f6c0c1405d815e348c32a8035194601340b5805d10ce1c340c1c09518bd017601a8ca3182e039c36e86df1a4a3474254805d22c636620b5c0351946305c43c91531a4a12a41d691630652047a073c0af1a4619540268d210e12039c0918d2502d63be460b416b806a328c098c95b0341039e15a80e6824700d471f8ca281cf0f8c1ed80e7158102be0018035194601ec37d403582d6027c60b80af18be0f9c026870d0246347436f8035026105ae01a809f182e02bc62f83e70e1a013469286dd026304c45a24123813e305c0578c5f07ce1c341ef804d1f22048c69187a30e9a104435a8289051a1fcc69087d30cbe48848b182608247027c60b80af18be0d341ef895b1ca220243ef8d211a3e19ac2e58122806b1954691864f1a42196468e80af013e3e4460b8c5f0e9a0a2401a40af800602bc691809f182e102415a895b168a0c740b586630dde20747288dc304ea02e48b190931582470480c81eb144505ae68e8659168a090436f831d02d6027c60b83df056a01340c18d1f0e3619645a28241015e348c18e83df056a1fe43d887c505020b2c12d82890cf60a6405c8a2307ca2b040f5841483072d140aa900c82d702bc69187091ca23482057c0af168a1b1404f8c1707be05ac8e283e51a0a49c43f987d31d3e288a0b5c7091a4219ac34584771a3d02be02683df168a1a5c20482b506820c84057816b1b5e06120b5c23b0482390c68e40af809a0f7c32a869708120ad41a0832101722b0451182170a4607ac3f88d89105d027e6d6800280f71bbc4ad8e510f92341403d8d1f0d061af43eb88f323d6078c0b5809f1b5a305a04fcca3176a288c690895b0272034462f80e7103a2b0410b850d03d6027c35880af1cd103469678d930b2501ee2fe86ef144634143e48dad182e19240a9916306ed01de65185e30bfa01345a2818318be1c341ec80d11a4601ec3e78e87182e01dc00140d18bfa034400141838306029460b80030bc610fc7b58d21168a328c2fe80d11a46062633683250abd060e2fe8ac106a6328c00186ef20f223dc13a8c171446085c8b1817783d64062068cca30cca23dc60b916301a20f841ec8ac118be30cc729846f087e34440d78d21094e060c86090ac81a3328c47b8c170dbe1bbc51186570cca01340bb80d118bd05de729804d06a611bc06b83e5028a348438490b922ea07ac18c869b15810516237843f1251047e1d690968237370c0a941179672000c377922481d314f400140db945e28b2010c021231d025e511808583de26a203dc6df0ca221ba02ac6ef1fc23684395404d8006036c08b819b1b2e0c7487b8fd70e32013411d8241181623dc672819d08221fc43ed80550235013606d81170336365c18e90f7056a3f5c38a804d01723a540e58197051a37ac3df924d0236339437980ff07ca0eac1a892aa809b036c08b819b1b2e0c7487b82b51fae15bc38a8719010a42640268ce5033a104407f87f105121f043ed82d1012e13140cb92e30e9229ac0ac8e2d036e06d41a0807b01f6062a03dd06506d24352026c6f307560d4403d91cf009a03a408f411b822e066c06d82b51fae02e474a8593032d045e001811b01b615bc38f83ad1b2e22a4535814510e6197c52e8e9510f60c7c08b4145875a22a45358fd721ee036c15a808508c205146cb817719ca0ca413185770322131c6824163919a396208dc095032d036e08d80db00061bbc0c48ce50ade43dc7eb8e5314ba386c74a8d97075a02544548a6b118e0e240b18961094216740e041898ade000c71781768237000c08d80da81d30eac1a883e901d220e208dd0f7031215bc38a871914ba365c70d8e2f1d2a302c2e3819b064a067c6728e930235067e52e8d9703360c942b78fd71c5e302c70d8e950b8e1bbc38a871906ea426474985e70476067493887f30fea21043a38cb70d3a29ac33580a31fc24714097884b0b3e05e400e8d65080d05e60bc835321e61ea20cecfd707ca0f9c3ff8196833715dc65141978aee317a0c8c5771445062e06a821a831315bc72980da80ef1bcc1d5807681a7034c77041858caa1e8c8a5915c82ef0eac37988a900ed05b65988369064505ae20c8cd682cb27b428289ee82b71b5436b8124822729ec08988ba8047355401192448277000c095813787560012095c7c90005048e32782248237069c2f3410fa1d6390413e90a681cb1c7417682ef060a2652039c97b00e607b465f40d3956207b40e98cc2814f1bbc0f080e51dc5028e00186ef08de0dcc1b883ad0dae0d5c1aa8493021e020c1af80d30c32359434880a70146046c757805306460354095411b88de0dcc00186ef06e20d7c05380a3075a046c247412183ea203a08dc37300061bbc1b883570926035419140a7892a0012051c0a706e21b5c00186ef08de0dcc1d6835506be034c30c86831aca0d5c249810f010600147388aa701de114c29e848d1506288c029811b0242290c0518a03068e203c6fe89c48243288c73882c501de4a644b88dfd137e271440740d38f120072053c0030dde0dc41af846f06e60d5c249810f01060d541a583ad000a114c29e848d1506288c02980a7058a)))) (q (q (ReplayFast.packedGroup 6 0xd541ab80bb1d46251c3d982e90316112418c804506460a3c51389c313ea2a0c32680070b4a280c2c283d9240e27ac96c89e88003000c09583ab000a0024001812b06d200046f3836307561bbc1478e510a7a00dc00b803b0e3a199405c894b015249f40448079091e059c05681170d064acc358401780061bbc29e800102560da414785150316005c38e86650ee9005e01b80030dde04ac0008363186601d436d801700620ad40364017800204ac0018c331ca214541b48de7008a1ab41c7809d18ea0eac08d8dc30dde0a3c29e849106c6005c24e84f3006e015451389c31e62043c0038a030006193454186ef013a27d44e181bb075619c402683d900ca2234771886707ca076c3e99175143e136429b85870a6a02346fa89eb0056098203ac0010256000c6198e510a2a0da46f380450d5a0e3c04e8c75037619ac377828f0756036408d8dc30a7a19c4248849d1bde13cc01b804d0902170c2f0894b056a00c402a8a27138627d454181030c9a3cc408783d900ca3b8c1f2800703ee22348ba886d01d61364423808b0c4e494406d91390a6e37d2003c007147501961ec85850e4e43341f3888d13d9015628a800302560da40008de7008a0eac08d86ef051e14f40c5849d0ce205b459681f5004500c628a800302560da40008de7008a0eac08d86ef051e14f40c5849d0ce2120400486970f16270c5a0890f023e00c409c8b10806337947b2803100e900de001812b07561bbc338800906d200046f386630be61f7c074803b0d1226140ad4009800204ac1b1800307561bbc1478439006e394429e849711b2401c331825308be1a1c61980b90e722382000c12b00061bbc000800880a30144265929080a3410c2699046800301441b18439051e00dc29e849711b2094c12785ef10e61c7435985832312000201bc05108ad002601b8009193a00dc004808f027600ec3328fde806f000c377828f01ae085a004c00302560eac377828f006e024409d853d0012145402a80790a1a0e3c04987df00f649f40be4009806e04ec001800900ca01e60ed859f1dc5019601b8091027600ec332866324fa05f401b8091027600ec33280030dde00240b0853d1ca204ac1d585bd06d20a3c0bd80e9129612bc03c87b91166053404b405980062964529880f14bd00ee001812b06c61bbc6e1803a8013000c377853d1516027400486630cca01fa02ac0030dde2a2c04e817f0932160c0068e5310e6489201bc05502560d8c04e80030dde20741d5814107aa08ac00280031ca214344bf80371ca50156095836300060eac377828f0276016404084910d061f5c342805480b3000c377828f02560eac09d80a706d204540e4804323461fbc78d86b108be199439f80c3244a123c02c812301c629c4032810c81c740fc7d58f451ff6431476d80e321c9048e09980651501045609d849f000604ec728812b06c61bbc00b828f0756029c1b48114823f3dbc701814f1e3d045629e832300f2025e04b8a02820f260c8a38ee28207282c4f18a0f042a2832037c66506661a243564007941227b41318007148228f445c8a392572041c4ec806f031228fa037c2630bfa054c84b85cb0cca01ec335806f17ba085441f86a7109246cc858407b8cca1bbc8e2872900f6040c7294107863a09040b1410381264714377872903c6001401bc71d0a1a1edc4ab4033954e08bc01b402d805a00ca06fc1db01bd03a612b810281af1f2407480d7000503a61d5800281cf0eac06bc53d0009012e282804a80f71c9c0f187830d5900ee04087ee806700cc01d8dce80ef138c28f406fa58a162472d406381d204ea02ec2ad20fa3ba201acf7d04fe3e4a011c0031b5a305c01a91630046000c1d6816a806b000c254802392b600d45da80231a4619946e18d1f00ba347401a8bb500ee08ec037405d806a2ed412980231a4600d45da8665182e39748b19089006a2ed465180ab14462b0410b81768047305c6518035176a017468e825300460f641f08c5f12aa2b02011c035176a199c5a2832500c6094c72e8d1f08224b8c3f98c5f1082008c65b8d2080c700d45da800307ca0f9c62f86ef1c5e094c1a980d706e101765a28ca3064a305c01a8bb50006013436f8651240e317c02e83e50dde1cac33582bf05321a7469082891d69017601a8bb5009a328c60b8b45064a194436f920718be178c34b800300ba003c1a9806304760b4c17082df07aa1bbc049806f0e3e265479a829f1a421c2442e92090cd62b043948c3302ea06948a28a230296057c00a4063809a328c60b8b45064a194436f920718be0d4c34b805d003600d45da85e30006256c03b83711a3e439c4da8a2302021bc404c807b02be018a057ce3716b640d203dc01b001e3cd409f83090229018e01a8bb51a0a04e47d080631cf1017601a8bb5009a328c60b8b45064a194436f920718be000c4ad805d057a3484384920915823aec1a9807706e2347c42586f102f2344408390ee80bb08ec001805d0de21c1c5a28ca3013e01ec6918035176a256c026825304a20da468e80af154e348442e89910cd60f841ec8fe1175e18645608c5f03c205d410840afa3ca02569058e8880f700d45da895b0d79017602e809f00df328c60b8b451c8e458c68f8035176a094c1288d1d00de01ec691832502aa1faa03dc07b000501be5a28a2319b2) (q (ReplayFast.packedGroup 6 0x37540ca802d010e220c0598de91c4e38543ac80b7021610ac12e87328063000c09583ad0276127c01b8369013e1bbc338803102b900de06a924a80630c64095800d0006027c3778671075a00040b68a29064a280a006c0030756485404a8152800f0d8c1b4800307561bbc0dc8517000e06c42bf815f001a05bc0189241026a13b400b4031831e4612015c0030dde001a010c0010006265403e830b238900766fe801b02be2212009c4c31d8d00460bc80a5087a462a005c40901a62b5c42e8ada801303542734007837206c428b857f24cd0016069831f003d000600480070002000c09583ab0dde0a3c073800b042e001447986830fae0be40f087690c3604ec24a801100322b5c00f82410132025a008c0050d06000c09583ab000e1bbc000800b051e0be43eb87690146186c09d8ee50d620c6449e8e991b8623cc2768e570e3a039c0f185a10c321b542b58159024e0f9402689c314a6271400881990f221e4c3bf87f702ae10540b440118012000c377812b03020a3c0738007138a001400580010756028c74c8dc30c8e013472880590e12298a002c0050276000c224800b000e1bbc4688dd90162127c008875a800b000c09583ab000a000c009871f000e000437782f900163944004801d103a0d4c04e814108de40b4286808102be23a4020849e803b191c001812b0756054c377828f000e039c10b800b1ca2000460d8031003a00e415b801f8056008200ec0030dde39440058c1b000e0a3c497812b075619c4073804d001200044e18cf500be27140c08e6b02e2203c0b440178dde2382009c007000604ac07385830e3a002c0018e51000e000409586ef05f2017409d801d075619c43db8153051e039c10b800907e6004c1b88357020e007c3598fed23121ce46e2848f0b0a026c00b401f800604ac1d586ef0ce2002c0738001051e072424b80530106007c0228dfd1386044c02f40138012000c728800b000e1bbc147871d00ba04ec00e812b0756054c073821700020d940098105127a38a407e80451662016a00ec0030dde00240038001103a0d4c04e814108de02042868105127a24fa005c0031ca2001c000812b07561bbc14786651ca60cd403d86870d12002c1cd809d003a0be44a3401d8cca000c00083351b86394400480070dde007402382f9127a178459e401d800e000c72980011ca204ac33283350dde0a3c1d5807b0d12002c22486870736027405380d50236039c0ae80190646025a005c6650d660bbc17481ff0221002600380010cc600244c580030012000433183350fbe1a1c8c785d50bf60b0c003833b073602f404e89468013000c09580010cc617ec27e83ab2222054c8c785d50dae170c377828f000e018c10b82c300ba002418c91890e721f7c022838f0cd603dc00580a70f06123c00e802f00322b6c19189f50042193c1468629109e1f146f5908b04f63892017c21702b9007633185fb1d5e16148c786d700160a3c0318217075624cc43981d9038a3efc031804d0cc617ec27e82172222484c240801d1386009604b80188043267c4e781ef13b100764978217003a00640108025005708fc2168a6c804b0b040a88e1307523822010c07304c62ffc0f585ab0619007610b89c500be01447488099015e413c0178e06801711bc3f683d48013000433185fb000e1acc24b8009242611ba004c00302560eac00086630bf61acc24b911102a613f46fe89c30dde0a3c0038063042e029c9098322800f000400186ef051e001c0048021222246240274009800e0004001812b07561bbc147801d0012002c05f80c9019603348c491850faa01c200ec063000e0004001812b07561bbc14786470e3a197405c801d1836029c01881c9007e13f43588683005600941b887790ed649cc0da80fb091e05640b385850ac61b6c2e18055006e27d41a689e680ab1ac43358037144e27d470289d2806f00dc4598c9f02722fe201dc6df194900de02680370dbe188460c83e718c100de01b82b7175a12d409c8597224e2dfa01bc057006e2dec5c58959178100de7f38022804b001c01f8063000604ac377828f06ca0d5c0128203037205cc273402b800e197403180b90256000c377828f003a00fc38e8647006e1b641b28357002e080c0dc85851e86139a00ec001000e00c400e8dfd00c600ac01bc00100061bbc0af92690cba191c031800702560eac1478137002e16144798ee31fc2020407d85fe803b000c09583ab0dde0a3c0a98683003900c6001812b07561bbc1478739006100ae001812b075600041b280a302a60d5c32e871d0c8e001c377828f004a00ac03c848f0b0a005c6fe80318d4a064a00bc04d138606045968cf5002e008a015c0df24ce3b8a012c1b301aa421a00bc4db224d002600b800302560eac08d80010012009459886b2804b00041b8846f000630cc003812b0dde0a3c02287391fda1d846f692990361005e001812b0756046c6198859000e0004377828f1ca2041405c80091bfa1ce43c18f4e8013000c6198e51000e216405c8c7507e61c7c2b786ef051e270c0c08b2d09b6048401140078002000c3328e53066a30cc00381af15da1a6c022833b0002199419a80030dde3944355838f013a40040de80252315001e00180010cca0cd40108e530ade04ac1d5811b1b8630cc03782c90dde0a3c23783711232) (ReplayFast.packedGroup 6 0x2c0068d43001e006400ac02101262652007c001001e000c0a980a3045e000400186ef00360c1c3dd8f3d252a18d48f184c51c8a059c247400d800a000c09583ad013e000406a84e70202086c6fe80f5045e0b9a005c325004607d40028003025601341d6809f00021bbc1a0800702a6028c1b2902501aa085c01980b9091e161473185aa800f37f40048038800b008c04f812b00060eb40268363000e094c00286ef0ce20da412782571bce00b4006801500161bbc338832303ce035410d818f01da3f8200ac0011386030400b8655002a281c50285870ad9005e4eb89d50b0e194c2b640159386000c1ef8505002a3db42d488650b0a1fe49078ee2802b0f7c32a882b10621d1c3fc869f1b7a49c2006c0030dde027c095867106d2002c000800d03ce0472006c001169a000c377809f025619c41b48363000e093c12b80051bce00b400583ad04a60d04006823b0f1603543af80171e9e02e41f28f01086a0a2400a8a110052277a00ac0010046027c001812b075a1bbc338836906c6003400382530682002c0028b4d0f16035410d80150ebe093c12b8de7005a005c05c8f01086a0a247a783e50476007c65880298cb603fa00fc0030256002c1d68001000e094c1a0800d169a1e2c06a821b0dde027c338836906c6093c12b80051bce00b40c7801f180604e4014402d91f20182014c001000a000c09583ad06c60da404f86ef0ce2123c10f82011f79007e0008023013e000c09583ad0dde19c41b48363001a001c1298341001600145a6878b01aa086c00a804d07be0c742d585850b0e123c10f8d18802b2e0c5d38bc50ce604e45cb821f031e2f3c2c38fbc800b000c09583ad042e002c000800704a60d040068369013e1bbc33880050f1600ba002c25306820da44e280050c3e025a005c00704ae093c095800d06c60da4001809f0dde04ec33883ad000213f424a91851e02260405f80c50186031c600838519d20182003c12b0006027c377813b009a0eb40118001000e019c0e484490012468c24a8043002a002c912896f08422634014802d003e1414086402d805a36440c08030805b350c0168b9a8063000c529880f165900b618f90248053000c095804d075a027c0118001169a034c4ce88571b22203c013cccd1992300c3d68ba68017005400384fd02761254001812b0086072478d80c70186031405f91a3075a0024224800d06c60da404f86ef0ce2013401180010496002c0148391005a36d401380d3133a00c4674884d0d2a236c1f28037007617940a1403b90621fe44698412806f3f2466640318002000c62a8c0f101e32aa016c0030dde4bf470d81490ab6123a013c003025604ec78d80c70186031405f809f0dde19c402683ad0046009c50180cf007600046da80030dde051c34a8211109a05ec2478af90b0a16c42674027800236d40118003025604ec78d80c70186031405f809f0dde19c402683ad004e270c0c089c5028e1a54108884d02f6123c01e8cf50b0a449a013cd4303ea0212005c015000e13f409d8495000604ac02181c91e36031c06180c5017e468c1d6800908920d8c1b4809f0dde19c40118001002e4bf41c28421115e04940ac8027001628a2013c0270a0a431c5a08c9f126a350a013ca2116862afc65081ed1a85005600384fd02761254001812b0086072478d80c3075a00242248369013e1bbc0d881b90e3a15fc06c8f4f04b216dc05a400782560d8c00186ef02be001a005cd19183e0ac4686400782560d8c1b48003013e1bbc09d8671075a008c0008031010211cc01980070496094400580151b6a009c501802d028204f2016ca83009a03bc7388097101d009e001812b075a085c3778369013e19c41914015800604ac1d6800b042e027c377800d06d219c400085830e3e03c40ae8323012e1e2a005c00704a2092c001812b013e0d8c09d86ef00620204019847306d219c402683ad004600046f380271b6a23e4005836118ea05741918a8313ea280c1ec8015105e0f9c42d860713dd005654191c7064a28a2005c12b06c60da4001809f0dde04ec3388007049600c4040847304a2379c013810900663e640c382b5092200341d6800101aa040410d80dd01ea002c00a89c280173cc46ea802d01421d743b981291246053c73c4007800604ac04f836302761bbc0188081006611d41d68001007e002c05c800701aa00dc00b400b806200fc001812b013e0d8c09d86ef010200cc00083ad068212440068369047619c42408217008a0c8c798878b001637540ca80c1005a034c2ef80e100810116001812b075a085c04f86ef0ce2057201fc0030256027c1b1813b0dde0204019800124fa0eb41a08473001a0da411d8671011e01245d788af0cd614c401f821702ba002e10b8bd7009a0c8c3c5800b15060304507806b01a61c2442f403f8256027c1b18033000200de3348c32806300c4001812b075a04ec24f8037013e1bbc338836902b900c6001812b075a000401883410276127c01b809f0dde19c46f7800d06d21204026816d021e3cc43c58a8301823bec6ea8195007e00b407080411bd235bc70a810b037e28a409491f90ede01a43d14041a2721d448fa812902163e4a018c00302560eb404f86ef027619c41b4849f006e00c419189c3056a37bc006848100020634087803f01f201da01fc78b1e62))) (q (ReplayFast.packedGroup 4 0xc940098365003e27d404981450022054c04088db003a112400780e505ce16dc0da401180061bbc005809f0256013400d800901562a0c0008a79075a270c5018325003e27d4009812d025e0d9400280f310960044457401fa40e279a009c00b1386000c09583ad003600240558a03064a000453c8a83000a013404f846f13ce481c4fa40098036002c4e18005000604ac1d6809f00020d0400980a308de0dc40a983571bfa1124004802a8027194c001812b075a002c4e1800101820d0400d8023000a013404f8db11b5e004c4aa89f5003e273c1ed804a802704ac1b2800302560eb400083410016270c06080050036013404f86ef1406057c872801f017200cc0a98dfd166211240098966803f36bc4fa8e7b240e059408c401b8016270c002800302560eb404f80170036003c04b80068037000c09583ad042e002c4e18005013e009400bc00302a6028c94a826f0ed2482a00ac005000604ac1d6809f0892003c173822f000d002e0118505002a002c0028003013e1bbc0958671075a000464f8bf902723eec0e489991e6a00d46fa40158016000c09583ad1659002e0058023000a027c00a846f024e07d42d688290efe18b40ab401583ea16b441887f9067e104c58d83e71621003e00080148017008c0fa8005000604ac1d6809f0002) (q (ReplayFast.packedGroup 3 0x3332003c003013e00440a9800f001600040048b4d000a04ac1d680230682013c6fe80071e4213f40fa88f5004d0046007800b00020024002800302560eb404f80a306ca00cc0088fd312aa2ef460f8cab1a1a34cc0688c66801f00040048b4d000a000c09583ad013e085c00b80d30032003c00340118002000c0958009133a027c00280a306ca00cc0058b4d009a0eb4011801101722f5c6078bbd1fce32aa008c0a3025a04bc1b28003075a000437780f3109622bc21e918b02f2307c6558d0d0ce6319a005c009000228a2004c005000604ac09d804d075a027c00086ef0016270c00d8009001a02ac5418a791406) (ReplayFast.packedGroup 1 0xc6000400186ef0046027c09583ad0ce200140048b4d001600440a98007001a003c0fa80150031003e6588c030446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37197 : (runProg 6 (evenMask 217) (s37197,get4 s37197 0) p37197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [57] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h42 h52 h64 h76 h84 h90 h94 h106 h107 h108 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37197 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7383,(R u1 Z5 1)⟩,⟨Z783,(R Z4826 u76 76),Z783,Z783⟩,⟨(R u127 Z1595 127),Z5437,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2626,(R Z6783 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3864,(R (R Z7555 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z992 u28 28) u52 52),Z4952,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1818,Z5569,Z1818,Z1818⟩,⟨Z2855,Z6921,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z368 71),Z4226,(R Z7748 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5066 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u38 Z2041 38),Z5705,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7055,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z649,Z4660,Z649,Z649⟩,⟨(R Z1365 u28 28),Z5218,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2390 126),(R (R Z6227 u52 52) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3437,Z7216,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7438,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4860 u42 42) u76 76) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5471 u42 42) u106 106),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2665,Z6820,Z2665,Z2665⟩⟩,⟨⟨Z268,(R Z3976 u76 76),(R (R Z7610 u52 52) u116 116),Z268⟩,⟨Z1056,Z4976,Z1056,Z1056⟩,⟨Z1871,(R (R Z5609 u42 42) u106 106),Z1871,Z1871⟩,⟨(R (R Z2904 u52 52) u64 64),Z6941,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4384 u42 42) u106 106),(R (R Z7789 u52 52) u116 116),(R u65 Z430 65)⟩,⟨Z1197,(R Z5108 u84 84),Z1197,Z1197⟩,⟨Z2081,(R (R Z5770 u42 42) u106 106),Z2081,Z2081⟩,⟨(R u127 Z3254 127),Z7075,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R Z4736 u76 76),Z682,Z682⟩,⟨Z1390,Z5241,Z1390,Z1390⟩,⟨(R Z2449 u107 107),Z6469,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3491,(R (R Z7263 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7468,(R u65 Z63 65)⟩,⟨Z877,(R Z4887 u76 76),Z877,Z877⟩,⟨(R u65 Z1703 65),Z5499,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2769 u125 125),(R (R Z6867 u52 52) u116 116),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4068,Z7654,(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5014 u42 42) u106 106),Z1082,Z1082⟩,⟨(R u38 Z1936 38),Z5634,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2941 57),Z6984,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4481,Z519,Z519⟩,⟨(R Z1230 u84 84),(R (R (R (R Z5148 u42 42) u84 84) u106 106) u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R Z5809 u107 107),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4756 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1469,(R Z5280 u107 107),Z1469,Z1469⟩,⟨(R Z2504 u128 128),Z6713,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3528,Z7294,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,Z7506,(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,(R Z4915 u84 84),Z924,Z924⟩,⟨Z1766,(R (R Z5545 u42 42) u106 106),Z1766,Z1766⟩,⟨(R u126 Z2807 126),Z6895,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4150 u42 42) u84 84) u106 106),Z7699,(R u7 Z336 7)⟩,⟨Z1115,Z5042,Z1115,Z1115⟩,⟨(R u71 Z2010 71),(R (R Z5669 u42 42) u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R (R Z7020 u52 52) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z611,(R (R Z4576 u42 42) u106 106),Z611,Z611⟩,⟨(R u121 Z1280 121),(R Z5174 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z5854,Z2334,Z2334⟩,⟨Z3378,Z7182,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),(R Z4782 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1516 62),Z5305,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2556,(R (R Z6746 u52 52) u116 116),Z2556,Z2556⟩,⟨Z3595,Z7320,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R (R Z7390 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z794,(R Z4831 u76 76),Z794,Z794⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨(R Z2634 u52 52),Z6793,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3874,Z7572,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z4957 u107 107),Z1023,Z1023⟩,⟨Z1831,Z5574,Z1831,Z1831⟩,⟨(R u127 Z2860 127),Z6925,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z387,Z4248,(R Z7756 u28 28),Z387⟩,⟨(R u71 Z1163 71),(R Z5071 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R (R (R Z5756 u42 42) u106 106) u107 107),Z2055,Z2055⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7059,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z653,Z4680,Z653,Z653⟩,⟨Z1370,(R (R Z5225 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2403,Z6305,Z2403,Z2403⟩,⟨Z3446,Z7227,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z7447 u28 28),Z35⟩,⟨(R u65 Z843 65),(R (R (R Z4865 u42 42) u76 76) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5482,Z1659,Z1659⟩,⟨Z2741,Z6833,Z2741,Z2741⟩⟩,⟨⟨Z294,(R (R Z3980 u76 76) u84 84),Z7618,Z294⟩,⟨Z1067,Z4983,Z1067,Z1067⟩,⟨Z1888,(R (R Z5613 u42 42) u106 106),Z1888,Z1888⟩,⟨Z2920,Z6950,Z2920,Z2920⟩⟩,⟨⟨(R Z461 u26 26),Z4408,Z7809,(R Z461 u26 26)⟩,⟨Z1202,(R Z5112 u84 84),Z1202,Z1202⟩,⟨(R u57 Z2099 57),(R (R Z5776 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7083,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z689,(R (R (R Z4741 u42 42) u76 76) u106 106),Z689,Z689⟩,⟨(R u90 Z1421 90),Z5245,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6503,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3503,Z7269,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,Z7476,(R u65 Z67 65)⟩,⟨Z887,(R Z4894 u76 76),Z887,Z887⟩,⟨(R u38 Z1713 38),Z5504,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u62 Z2774 62),Z6873,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4092,Z7668,(R u71 Z324 71)⟩,⟨Z1092,(R (R Z5018 u42 42) u106 106),Z1092,Z1092⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6995 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4502,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1234 u84 84),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),Z5819,(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,⟨Z3337,Z7153,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4765 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1485,Z5285,Z1485,Z1485⟩,⟨(R u57 Z2515 57),Z6718,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3546,Z7298,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z152,Z3835,(R (R Z7520 u52 52) u116 116),Z152⟩,⟨Z942,Z4922,Z942,Z942⟩,⟨Z1773,(R (R Z5549 u42 42) u106 106),Z1773,Z1773⟩,⟨(R Z2821 u102 102),Z6902,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4164 u84 84),Z7713,(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),Z5048,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5675 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),Z7026,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R (R Z4584 u42 42) u106 106),Z621,Z621⟩,⟨(R u90 Z1328 90),(R Z5183 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2345 u125 125),Z5860,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,Z7191,Z3386,Z3386⟩⟩,⟨⟨Z764,(R (R Z4804 u76 76) u107 107),Z764,Z764⟩,⟨Z1559,Z5418,Z1559,Z1559⟩,⟨Z2585,Z6753,Z2585,Z2585⟩,⟨Z3610,Z7337,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7409 u52 52) u116 116),(R u65 Z23 65)⟩,⟨Z804,(R Z4835 u76 76),Z804,Z804⟩,⟨(R (R Z1628 u28 28) u64 64),Z5452,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2657,(R (R Z6804 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3878,Z7582,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,Z4963,Z1041,Z1041⟩,⟨(R u108 Z1849 108),Z5581,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u127 Z2868 127),Z6933,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4340,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2073,(R (R Z5761 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u62 Z3182 62),Z7063,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z660,Z4704,Z660,Z660⟩,⟨Z1375,Z5229,Z1375,Z1375⟩,⟨(R Z2425 u63 63),(R (R Z6343 u52 52) u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,Z7243,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7455,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z4874 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1680,Z5488,Z1680,Z1680⟩,⟨Z2749,(R Z6845 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4011 u42 42) u76 76) u106 106),(R (R Z7625 u52 52) u116 116),(R Z298 u102 102)⟩,⟨Z1074,Z4988,Z1074,Z1074⟩,⟨(R Z1921 u102 102),(R Z5622 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6965,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4432 u42 42) u106 106),Z7820,(R (R Z488 u76 76) u106 106)⟩,⟨Z1210,(R Z5120 u84 84),Z1210,Z1210⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5781 u42 42) u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7105 u52 52) u116 116),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4746 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1447,(R (R (R Z5268 u42 42) u106 106) u107 107),Z1447,Z1447⟩,⟨Z2484,(R (R Z6527 u52 52) u116 116),Z2484,Z2484⟩,⟨Z3515,(R (R Z7276 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R (R Z7486 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R u90 Z907 90),(R Z4901 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1741,Z5515,Z1741,Z1741⟩,⟨(R u62 Z2783 62),Z6884,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4104,Z7677,(R u71 Z328 71)⟩,⟨Z1102,Z5030,Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5648,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7003,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R (R Z4558 u42 42) u106 106),Z551,Z551⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5158 u84 84) u107 107),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨Z3352,(R (R Z7161 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4772 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5290,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z6725,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,Z7302,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z162,Z3841,Z7539,Z162⟩,⟨(R Z966 u84 84),(R (R Z4927 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1788,Z5559,Z1788,Z1788⟩,⟨Z2829,Z6906,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z344 7),(R Z4176 u84 84),(R (R Z7725 u52 52) u116 116),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5054,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z5682,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z7038,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z628,Z4622,Z628,Z628⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5188 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z6005,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3413,Z7196,Z3413,Z3413⟩⟩,⟨⟨Z775,(R Z4811 u76 76),Z775,Z775⟩,⟨(R Z1578 u63 63),Z5427,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2605,Z6758,Z2605,Z2605⟩,⟨Z3615,(R Z7343 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7421 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z808,(R Z4844 u76 76),Z808,Z808⟩,⟨Z1637,(R (R Z5467 u42 42) u106 106),Z1637,Z1637⟩,⟨(R Z2661 u116 116),Z6811,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z261,Z3898,Z7599,Z261⟩,⟨Z1049,Z4971,Z1049,Z1049⟩,⟨Z1857,(R Z5589 u107 107),Z1857,Z1857⟩,⟨Z2888,Z6937,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z422 65),Z4356,(R (R Z7780 u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1182,(R Z5100 u84 84),Z1182,Z1182⟩,⟨(R Z2077 u102 102),(R (R Z5765 u42 42) u106 106),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z3193 62),Z7071,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z675,Z4722,Z675,Z675⟩,⟨Z1381,Z5233,Z1381,Z1381⟩,⟨(R u127 Z2435 127),(R (R Z6441 u52 52) u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3471,(R Z7251 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7462,(R u1 Z43 1)⟩,⟨Z859,(R Z4883 u76 76),Z859,Z859⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,Z6857,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z306 7),(R Z4024 u76 76),Z7637,(R u7 Z306 7)⟩,⟨Z1078,Z4994,Z1078,Z1078⟩,⟨(R u38 Z1928 38),Z5629,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2936 57),Z6976,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z503,Z4460,Z7834,Z503⟩,⟨Z1223,(R Z5130 u84 84),Z1223,Z1223⟩,⟨(R Z2212 u44 44),(R Z5796 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3320,(R (R Z7126 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4751 u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1455,(R (R Z5272 u42 42) u106 106),Z1455,Z1455⟩,⟨(R u108 Z2491 108),(R (R (R Z6563 u28 28) u52 52) u116 116),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3522,Z7282,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z913 u84 84),(R Z4908 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1761 u102 102),(R (R Z5522 u42 42) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2790 62),(R Z6891 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4124 u84 84),(R Z7691 u28 28),(R u71 Z332 71)⟩,⟨Z1108,Z5037,Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5665 u42 42) u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7010,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R (R Z4563 u42 42) u106 106),Z599,Z599⟩,⟨(R u121 Z1274 121),(R Z5168 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2323,Z5835,Z2323,Z2323⟩,⟨Z3372,Z7173,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1504 62),Z5300,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,Z7309,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z166,Z3860,Z7546,Z166⟩,⟨Z971,Z4932,Z971,Z971⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨(R Z2851 u63 63),(R (R Z6915 u52 52) u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z364 71),Z4206,(R Z7742 u28 28),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2033 38),Z5695,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u121 Z3059 121),Z7047,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z635,Z4644,Z635,Z635⟩,⟨Z1358,(R (R Z5212 u42 42) u106 106),Z1358,Z1358⟩,⟨(R u62 Z2364 62),Z6181,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3425,Z7204,Z3425,Z3425⟩⟩,⟨⟨Z779,(R Z4821 u76 76),Z779,Z779⟩,⟨(R u127 Z1588 127),(R (R Z5433 u42 42) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2611 u122 122),Z6767,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3619,Z7364,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z7385,(R u1 Z6 1)⟩,⟨Z784,(R (R (R Z4828 u42 42) u76 76) u106 106),Z784,Z784⟩,⟨(R u127 Z1597 127),Z5440,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2629,Z6785,Z2629,Z2629⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3866,(R (R Z7559 u52 52) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z994 u28 28) u52 52),Z4953,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨(R u127 Z2856 127),(R Z6922 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4238,(R Z7749 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z5068 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u38 Z2042 38),(R (R (R Z5753 u42 42) u106 106) u107 107),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7056,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z650,Z4662,Z650,Z650⟩,⟨(R Z1366 u28 28),Z5219,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6265,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3441,(R Z7217 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,Z7439,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4861 u42 42) u76 76) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5475 u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2719,Z6823,Z2719,Z2719⟩⟩,⟨⟨Z285,(R (R Z3977 u76 76) u84 84),Z7612,Z285⟩,⟨Z1058,Z4977,Z1058,Z1058⟩,⟨(R u38 Z1874 38),(R (R Z5610 u42 42) u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2907,(R (R Z6944 u52 52) u116 116),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z431 65),(R Z4386 u107 107),Z7800,(R u65 Z431 65)⟩,⟨Z1199,(R Z5109 u84 84),Z1199,Z1199⟩,⟨(R Z2082 u102 102),(R (R Z5771 u42 42) u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 Z3255 127),Z7076,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z683,(R Z4737 u76 76),Z683,Z683⟩,⟨Z1391,Z5242,Z1391,Z1391⟩,⟨Z2454,Z6471,Z2454,Z2454⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7469,(R u65 Z64 65)⟩,⟨Z880,(R Z4890 u76 76),Z880,Z880⟩,⟨(R u65 Z1704 65),Z5500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2770 u125 125),Z6869,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4074,Z7661,(R u71 Z320 71)⟩,⟨Z1084,(R (R Z5015 u42 42) u106 106),Z1084,Z1084⟩,⟨(R u38 Z1937 38),Z5635,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2942 57),Z6986,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4483,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1231 u84 84),(R (R (R Z5149 u42 42) u84 84) u106 106),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R Z5812 u107 107),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z4758 u42 42) u76 76) u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1470,(R Z5281 u107 107),Z1470,Z1470⟩,⟨Z2507,Z6715,Z2507,Z2507⟩,⟨Z3531,Z7295,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R (R Z7510 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z926,(R Z4917 u84 84),Z926,Z926⟩,⟨Z1768,(R (R Z5546 u42 42) u106 106),Z1768,Z1768⟩,⟨(R u126 Z2809 126),Z6896,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4152 u42 42) u84 84) u106 106),(R (R Z7703 u52 52) u116 116),(R u7 Z337 7)⟩,⟨Z1118,Z5043,Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R (R Z5670 u42 42) u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7022,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z615,(R (R Z4580 u42 42) u106 106),Z615,Z615⟩,⟨(R u90 Z1316 90),(R Z5176 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2336,Z5855,Z2336,Z2336⟩,⟨Z3382,(R (R Z7186 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4800 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 Z1520 62),Z5307,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2560,Z6748,Z2560,Z2560⟩,⟨Z3596,Z7326,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,Z7398,(R u65 Z20 65)⟩,⟨Z798,(R Z4832 u76 76),Z798,Z798⟩,⟨Z1609,Z5447,Z1609,Z1609⟩,⟨(R Z2635 u52 52),Z6794,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R (R Z7576 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1028,Z4959,Z1028,Z1028⟩,⟨Z1845,Z5575,Z1845,Z1845⟩,⟨(R u127 Z2862 127),Z6926,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4316,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5088 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2061,(R (R (R Z5757 u42 42) u106 106) u107 107),Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7060,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z654,Z4682,Z654,Z654⟩,⟨Z1372,(R Z5226 u107 107),Z1372,Z1372⟩,⟨Z2406,Z6307,Z2406,Z2406⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R Z7448 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4866 u42 42) u76 76) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),Z5484,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2743,(R (R Z6837 u52 52) u116 116),Z2743,Z2743⟩⟩,⟨⟨(R Z295 u102 102),(R Z3992 u76 76),Z7620,(R Z295 u102 102)⟩,⟨Z1070,Z4985,Z1070,Z1070⟩,⟨Z1914,(R (R Z5614 u42 42) u106 106),Z1914,Z1914⟩,⟨(R (R Z2925 u116 116) u128 128),Z6953,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4412,(R (R Z7810 u52 52) u116 116),(R Z462 u42 42)⟩,⟨Z1203,(R Z5113 u84 84),Z1203,Z1203⟩,⟨(R Z2105 u42 42),(R (R Z5777 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7084,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z691,(R (R Z4742 u76 76) u107 107),Z691,Z691⟩,⟨(R u90 Z1424 90),(R (R Z5248 u42 42) u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6509,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,(R (R Z7270 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R (R Z7477 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u90 Z895 90),(R Z4896 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u38 Z1718 38),Z5506,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u62 Z2777 62),(R (R Z6876 u52 52) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4094,Z7673,(R u71 Z325 71)⟩,⟨Z1098,(R (R Z5019 u42 42) u106 106),Z1098,Z1098⟩,⟨(R u7 Z1981 7),Z5641,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6996 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4554 u42 42) u106 106) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1235,(R (R (R Z5153 u42 42) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2295,Z5821,Z2295,Z2295⟩,⟨Z3339,(R (R Z7156 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4766 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5287,Z1487,Z1487⟩,⟨(R u57 Z2518 57),Z6719,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,Z7299,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z155,Z3837,(R Z7525 u28 28),Z155⟩,⟨Z943,Z4923,Z943,Z943⟩,⟨Z1776,(R Z5553 u107 107),Z1776,Z1776⟩,⟨Z2825,Z6903,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z341 7),(R Z4168 u84 84),(R (R Z7716 u52 52) u116 116),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),Z5049,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5676 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R Z7029 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z623,(R Z4594 u107 107),Z623,Z623⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5184 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2346 u125 125),Z5864,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z7192 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z770,(R Z4805 u76 76),Z770,Z770⟩,⟨Z1564,(R (R Z5421 u42 42) u106 106),Z1564,Z1564⟩,⟨(R Z2586 u52 52),(R Z6754 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3611,Z7338,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,Z7411,(R u65 Z24 65)⟩,⟨(R Z805 u76 76),(R (R (R Z4839 u42 42) u76 76) u106 106),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5464 u42 42) u106 106) u107 107),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2658,Z6806,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3879,(R (R Z7586 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,Z4964,Z1044,Z1044⟩,⟨Z1851,Z5582,Z1851,Z1851⟩,⟨(R u127 Z2869 127),Z6934,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,Z7770,(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R Z5095 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2074,(R (R Z5762 u42 42) u106 106),Z2074,Z2074⟩,⟨(R u62 Z3183 62),Z7068,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z661,Z4710,Z661,Z661⟩,⟨Z1377,Z5230,Z1377,Z1377⟩,⟨(R Z2426 u63 63),Z6377,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R (R Z7246 u52 52) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7456,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4879 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1689 65),Z5490,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2755,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4012 u42 42) u76 76) u106 106),(R (R Z7630 u52 52) u116 116),(R u7 Z302 7)⟩,⟨Z1075,Z4989,Z1075,Z1075⟩,⟨(R Z1922 u102 102),(R Z5623 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2930 u116 116) u128 128),(R (R Z6969 u52 52) u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R Z4434 u107 107),Z7824,Z493⟩,⟨Z1212,(R Z5125 u84 84),Z1212,Z1212⟩,⟨Z2204,(R (R Z5783 u42 42) u106 106),Z2204,Z2204⟩,⟨Z3317,Z7107,Z3317,Z3317⟩⟩,⟨⟨(R Z701 u94 94),(R Z4747 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1449,(R (R Z5269 u42 42) u106 106),Z1449,Z1449⟩,⟨(R u108 Z2485 108),(R Z6545 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R Z7488 u52 52) u116 116),Z87⟩,⟨(R u90 Z908 90),(R Z4904 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1754,Z5517,Z1754,Z1754⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6887,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4108,(R (R Z7680 u52 52) u116 116),(R u71 Z329 71)⟩,⟨Z1103,Z5033,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5650,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),Z7004,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R (R Z4560 u42 42) u106 106),Z557,Z557⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5160 u84 84) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2318,Z5830,Z2318,Z2318⟩,⟨Z3353,Z7162,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4774 u42 42) u76 76) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5294,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z6726,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z7305 u52 52) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z163,Z3854,Z7540,Z163⟩,⟨(R Z967 u84 84),Z4929,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1794,Z5560,Z1794,Z1794⟩,⟨Z2831,Z6909,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z361 71),(R Z4180 u84 84),(R (R Z7732 u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5058 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5683,Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z629,Z4628,Z629,Z629⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5190 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6007,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3415,(R (R Z7200 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z776,(R Z4813 u76 76),Z776,Z776⟩,⟨(R Z1579 u63 63),Z5428,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6759,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3616,Z7347,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,Z7423,(R u65 Z28 65)⟩,⟨(R Z809 u76 76),(R Z4845 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1638,(R (R Z5468 u42 42) u106 106),Z1638,Z1638⟩,⟨(R Z2662 u116 116),Z6812,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3902 u84 84),(R (R Z7603 u52 52) u116 116),(R u38 Z263 38)⟩,⟨Z1051,Z4973,Z1051,Z1051⟩,⟨(R u108 Z1859 108),Z5590,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6938,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4360,Z7782,(R u65 Z424 65)⟩,⟨Z1189,(R (R (R Z5105 u42 42) u84 84) u106 106),Z1189,Z1189⟩,⟨(R Z2078 u102 102),(R (R Z5766 u42 42) u106 106),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7072 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z677,Z4724,Z677,Z677⟩,⟨Z1386,(R (R Z5237 u42 42) u106 106),Z1386,Z1386⟩,⟨(R u127 Z2437 127),(R (R Z6443 u52 52) u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3472,(R Z7254 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,Z7463,(R u1 Z44 1)⟩,⟨Z864,(R Z4884 u76 76),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z6858,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R Z4036 u76 76),(R (R Z7641 u52 52) u116 116),(R u7 Z315 7)⟩,⟨Z1079,Z4997,Z1079,Z1079⟩,⟨(R u38 Z1931 38),Z5630,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2938 57),(R (R Z6980 u52 52) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z512,(R (R Z4473 u42 42) u106 106),(R (R Z7835 u52 52) u116 116),Z512⟩,⟨Z1224,(R Z5134 u84 84),Z1224,Z1224⟩,⟨(R Z2213 u44 44),(R Z5804 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3321,(R Z7131 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R Z4753 u76 76) u84 84),Z705,Z705⟩,⟨Z1458,(R (R Z5273 u42 42) u106 106),Z1458,Z1458⟩,⟨(R u108 Z2493 108),(R (R Z6647 u52 52) u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3524,(R (R Z7285 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R (R Z7499 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R (R (R Z4911 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨(R Z1762 u106 106),(R (R (R Z5542 u42 42) u106 106) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6892,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4132 u84 84),(R Z7692 u28 28),(R u71 Z333 71)⟩,⟨Z1109,Z5038,Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R (R Z5666 u42 42) u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7014 u52 52) u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z602,(R (R Z4564 u42 42) u106 106),Z602,Z602⟩,⟨(R u121 Z1276 121),(R Z5169 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2325,Z5838,Z2325,Z2325⟩,⟨Z3373,Z7174,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4778 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 Z1509 62),Z5301,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2548 121),Z6737,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,Z7311,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3861,Z7547,(R (R Z188 u76 76) u84 84)⟩,⟨Z973,Z4933,Z973,Z973⟩,⟨(R Z1815 u107 107),Z5566,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2852,Z6918,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4214 u42 42) u106 106),(R Z7743 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,Z5699,Z2035,Z2035⟩,⟨Z3071,(R (R Z7051 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z644,Z4650,Z644,Z644⟩,⟨(R Z1362 u28 28),(R Z5213 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6203,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3427,Z7209,Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4822 u76 76),Z780,Z780⟩,⟨(R u127 Z1589 127),(R Z5434 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6773,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3620,(R (R Z7375 u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7386 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z787,(R (R Z4829 u76 76) u107 107),Z787,Z787⟩,⟨(R u127 Z1598 127),Z5441,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2631,Z6787,Z2631,Z2631⟩⟩,⟨⟨Z194,Z3868,(R (R Z7564 u52 52) u116 116),Z194⟩,⟨(R (R Z995 u28 28) u52 52),Z4954,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1822,Z5572,Z1822,Z1822⟩,⟨Z2857,Z6923,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z370 71),Z4240,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5069 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u38 Z2044 38),(R (R (R Z5754 u42 42) u106 106) u107 107),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u108 Z3107 108),Z7057,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z651,Z4666,Z651,Z651⟩,⟨Z1368,Z5220,Z1368,Z1368⟩,⟨Z2401,Z6269,Z2401,Z2401⟩,⟨Z3443,Z7221,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R (R Z7442 u52 52) u116 116),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),(R (R (R Z4862 u42 42) u76 76) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5478 u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2735,(R (R Z6827 u52 52) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R Z3978 u76 76) u84 84),Z7613,Z287⟩,⟨Z1062,(R (R Z4981 u42 42) u106 106),Z1062,Z1062⟩,⟨(R u38 Z1877 38),(R (R Z5611 u42 42) u106 106),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z2908,Z6947,Z2908,Z2908⟩⟩,⟨⟨Z436,Z4394,(R (R Z7801 u52 52) u116 116),Z436⟩,⟨Z1200,(R Z5110 u84 84),Z1200,Z1200⟩,⟨Z2083,(R (R Z5772 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u127 Z3256 127),Z7077,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z685,(R Z4738 u76 76),Z685,Z685⟩,⟨Z1392,Z5243,Z1392,Z1392⟩,⟨Z2463,(R Z6493 u28 28),Z2463,Z2463⟩,⟨Z3500,Z7266,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R (R Z7472 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z883,(R Z4891 u76 76),Z883,Z883⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R Z2771 u125 125),Z6871,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4084 u42 42) u106 106),(R (R Z7665 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1086,(R (R Z5016 u42 42) u106 106),Z1086,Z1086⟩,⟨(R u38 Z1939 38),Z5638,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2944 57),Z6987,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4484,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1232,(R (R (R Z5150 u42 42) u84 84) u106 106),Z1232,Z1232⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R Z5814 u107 107),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,⟨Z3333,(R (R Z7150 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4761 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1472,(R Z5282 u107 107),Z1472,Z1472⟩,⟨(R u57 Z2509 57),Z6716,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3534,Z7296,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,Z7513,(R u71 (R u65 Z127 65) 71)⟩,⟨Z938,(R Z4918 u84 84),Z938,Z938⟩,⟨Z1770,(R (R Z5547 u42 42) u106 106),Z1770,Z1770⟩,⟨(R u126 Z2813 126),(R (R Z6899 u52 52) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4160 u84 84),(R (R Z7710 u52 52) u116 116),(R u7 Z338 7)⟩,⟨Z1121,Z5044,Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5672 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7024,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z618,(R (R Z4581 u42 42) u106 106),Z618,Z618⟩,⟨(R u90 Z1317 90),(R Z5180 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2342 u125 125),Z5857,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,Z7189,Z3384,Z3384⟩⟩,⟨⟨Z754,(R Z4801 u76 76),Z754,Z754⟩,⟨Z1553,Z5308,Z1553,Z1553⟩,⟨(R Z2581 u52 52),Z6749,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3608,Z7332,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7399,(R u65 Z21 65)⟩,⟨Z799,(R Z4833 u76 76),Z799,Z799⟩,⟨Z1614,Z5450,Z1614,Z1614⟩,⟨Z2652,Z6795,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3876,(R Z7578 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,Z4960,Z1032,Z1032⟩,⟨(R u108 Z1846 108),Z5578,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2865 127),Z6927,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4330 u42 42) u106 106),(R Z7758 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5089 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,(R (R (R Z5758 u42 42) u106 106) u107 107),Z2062,Z2062⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7061,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z656,Z4696,Z656,Z656⟩,⟨Z1373,Z5227,Z1373,Z1373⟩,⟨Z2408,Z6325,Z2408,Z2408⟩,⟨Z3451,(R Z7238 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7450 u28 28),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z4868 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1668 1),Z5485,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2744,(R Z6841 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R Z296 u102 102),(R Z3996 u76 76),(R (R Z7621 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1072,Z4986,Z1072,Z1072⟩,⟨(R Z1919 u102 102),(R (R Z5615 u42 42) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z6957 u52 52) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u90 Z472 90),Z4416,(R (R Z7815 u52 52) u116 116),(R u90 Z472 90)⟩,⟨Z1205,(R (R (R Z5117 u42 42) u84 84) u106 106),Z1205,Z1205⟩,⟨(R u121 Z2126 121),(R (R Z5779 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7089,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z693,(R Z4743 u76 76),Z693,Z693⟩,⟨(R u90 Z1433 90),Z5250,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6513,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3509,Z7272,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,Z7478,(R u65 Z69 65)⟩,⟨Z897,(R Z4898 u76 76),Z897,Z897⟩,⟨(R u38 Z1724 38),(R (R Z5511 u42 42) u106 106),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z6881 u52 52) u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4096,Z7675,(R u71 Z326 71)⟩,⟨Z1100,(R Z5023 u107 107),Z1100,Z1100⟩,⟨(R u7 Z1984 7),Z5644,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2948 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z547,(R (R (R Z4555 u42 42) u106 106) u107 107),Z547,Z547⟩,⟨(R u57 Z1248 57),(R (R (R Z5154 u42 42) u84 84) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2302,Z5823,Z2302,Z2302⟩,⟨Z3341,Z7158,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4770 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1490,Z5288,Z1490,Z1490⟩,⟨(R u57 Z2521 57),Z6720,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z158,Z3839,Z7533,Z158⟩,⟨Z958,Z4924,Z958,Z958⟩,⟨Z1777,(R Z5555 u107 107),Z1777,Z1777⟩,⟨Z2826,Z6904,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z342 7),(R Z4172 u84 84),Z7718,(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),Z5051,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R Z7034 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z625,(R Z4608 u107 107),Z625,Z625⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z5869,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,Z7193,Z3390,Z3390⟩⟩,⟨⟨Z771,(R Z4806 u76 76),Z771,Z771⟩,⟨Z1574,Z5423,Z1574,Z1574⟩,⟨Z2593,Z6756,Z2593,Z2593⟩,⟨Z3613,(R (R Z7341 u52 52) u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨(R Z806 u76 76),(R Z4841 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5465 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2659,Z6807,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R Z7591 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,Z4966,Z1046,Z1046⟩,⟨(R u108 Z1853 108),Z5584,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2874,Z6935,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z418 65),Z4348,Z7776,(R u65 Z418 65)⟩,⟨(R u71 Z1174 71),(R Z5097 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2075,(R (R Z5763 u42 42) u106 106),Z2075,Z2075⟩,⟨(R u62 Z3191 62),Z7069,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z663,Z4712,Z663,Z663⟩,⟨Z1378,Z5231,Z1378,Z1378⟩,⟨(R u127 Z2430 127),Z6379,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3469,(R Z7249 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R (R Z7459 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4880 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1692 65),Z5491,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,Z6850,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4014 u76 76) u107 107),(R (R Z7632 u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1076,(R (R Z4992 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1923,Z5626,Z1923,Z1923⟩,⟨(R u57 Z2933 57),Z6971,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z496,Z4442,(R (R Z7825 u52 52) u116 116),Z496⟩,⟨Z1217,(R (R (R Z5128 u42 42) u84 84) u106 106),Z1217,Z1217⟩,⟨Z2206,(R (R Z5784 u42 42) u106 106),Z2206,Z2206⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨(R Z702 u94 94),(R Z4748 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1450,(R (R Z5270 u42 42) u106 106),Z1450,Z1450⟩,⟨(R u108 Z2487 108),(R Z6547 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3519,Z7280,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z7489,Z88⟩,⟨Z909,(R Z4906 u84 84),Z909,Z909⟩,⟨(R (R Z1759 u102 102) u106 106),Z5518,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u62 Z2787 62),Z6888,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4112,(R Z7688 u28 28),(R u71 Z330 71)⟩,⟨Z1105,Z5034,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R (R Z5663 u42 42) u106 106) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z7007 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z567 u28 28),(R (R Z4561 u42 42) u106 106),(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5163 u84 84) u107 107),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨Z3355,(R (R Z7165 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4775 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5295,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3578,Z7307,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3858,Z7541,Z164⟩,⟨(R Z968 u84 84),Z4930,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1797,Z5562,Z1797,Z1797⟩,⟨Z2848,Z6911,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z362 71),(R Z4184 u84 84),(R Z7735 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R Z5059 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u38 Z2031 38),Z5684,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7042,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z631,Z4636,Z631,Z631⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z6035,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,Z7202,Z3422,Z3422⟩⟩,⟨⟨Z777,(R (R (R Z4816 u42 42) u76 76) u106 106),Z777,Z777⟩,⟨(R u127 Z1583 127),Z5429,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6762 u52 52) u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3617,(R (R Z7351 u52 52) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,Z7428,(R u65 Z29 65)⟩,⟨(R Z810 u76 76),(R Z4846 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1640,(R (R Z5469 u42 42) u106 106),Z1640,Z1640⟩,⟨(R Z2663 u116 116),(R (R Z6816 u52 52) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u38 Z266 38),Z3947,Z7605,(R u38 Z266 38)⟩,⟨Z1053,Z4974,Z1053,Z1053⟩,⟨(R u108 Z1862 108),Z5594,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6939,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4364,Z7784,(R u65 Z427 65)⟩,⟨Z1193,(R (R Z5106 u84 84) u107 107),Z1193,Z1193⟩,⟨(R Z2079 u102 102),(R (R Z5768 u42 42) u106 106),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3207 126),Z7073,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z679,(R (R Z4733 u76 76) u84 84),Z679,Z679⟩,⟨Z1388,(R Z5238 u107 107),Z1388,Z1388⟩,⟨(R u127 Z2441 127),Z6449,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3473,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,Z7465,(R u1 Z45 1)⟩,⟨Z868,(R Z4885 u76 76),Z868,Z868⟩,⟨(R u65 Z1700 65),Z5496,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2766 u125 125),(R (R Z6861 u52 52) u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4052 u84 84),(R Z7646 u28 28),(R u7 Z317 7)⟩,⟨Z1080,(R (R (R Z5012 u42 42) u106 106) u107 107),Z1080,Z1080⟩,⟨(R u38 Z1933 38),Z5632,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2939 57),(R Z6982 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,(R (R Z4475 u42 42) u106 106),(R (R Z7840 u52 52) u116 116),Z514⟩,⟨Z1228,(R Z5135 u84 84),Z1228,Z1228⟩,⟨(R u108 Z2285 108),(R Z5805 u107 107),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4754 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,(R (R Z5274 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2495,Z6653,Z2495,Z2495⟩,⟨Z3525,(R (R Z7290 u52 52) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,Z7501,(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,(R Z4913 u84 84),Z919,Z919⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5543 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u126 Z2800 126),Z6893,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z334,(R Z4136 u84 84),(R (R (R Z7695 u28 28) u52 52) u116 116),Z334⟩,⟨Z1112,Z5039,Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R (R Z5667 u42 42) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7016,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z605,(R (R Z4574 u42 42) u106 106),Z605,Z605⟩,⟨(R u121 Z1277 121),(R Z5170 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,Z5841,Z2330,Z2330⟩,⟨Z3375,Z7176,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4780 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1510 62),Z5303,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2550 121),(R Z6738 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3593,Z7314,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3862,(R (R Z7550 u52 52) u116 116),(R Z189 u76 76)⟩,⟨Z976,Z4934,Z976,Z976⟩,⟨(R Z1816 u107 107),Z5567,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u127 Z2853 127),Z6919,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4216 u42 42) u106 106),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,Z5700,Z2036,Z2036⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7053,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z646,Z4654,Z646,Z646⟩,⟨(R Z1363 u28 28),Z5214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),Z6209,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R (R Z7213 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z781,(R Z4823 u76 76),Z781,Z781⟩,⟨(R u127 Z1592 127),Z5435,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2613,Z6781,Z2613,Z2613⟩,⟨Z3623,Z7377,Z3623,Z3623⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3689,Z7387,(R u1 Z18 1)⟩,⟨Z788,(R Z4830 u76 76),Z788,Z788⟩,⟨Z1600,(R (R Z5444 u42 42) u106 106),Z1600,Z1600⟩,⟨Z2632,(R (R Z6791 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3873,Z7567,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4956 u42 42) u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1825,Z5573,Z1825,Z1825⟩,⟨(R u127 Z2859 127),Z6924,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z386,Z4244,(R Z7754 u28 28),Z386⟩,⟨(R u71 Z1161 71),(R Z5070 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u38 Z2046 38),(R (R (R Z5755 u42 42) u106 106) u107 107),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7058 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z652,Z4676,Z652,Z652⟩,⟨Z1369,Z5222,Z1369,Z1369⟩,⟨Z2402,Z6271,Z2402,Z2402⟩,⟨Z3445,(R (R Z7225 u52 52) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z7446 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4864 u42 42) u76 76) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5479 u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2740,Z6831,Z2740,Z2740⟩⟩,⟨⟨Z290,(R (R Z3979 u76 76) u84 84),(R (R Z7616 u52 52) u116 116),Z290⟩,⟨Z1064,(R Z4982 u107 107),Z1064,Z1064⟩,⟨(R u38 Z1879 38),(R (R Z5612 u42 42) u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2914,Z6948,Z2914,Z2914⟩⟩,⟨⟨Z440,Z4400,(R (R Z7806 u52 52) u116 116),Z440⟩,⟨Z1201,(R Z5111 u84 84),Z1201,Z1201⟩,⟨(R u57 Z2095 57),(R (R Z5775 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3257 127),(R (R Z7080 u52 52) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z687,(R Z4739 u76 76),Z687,Z687⟩,⟨Z1393,Z5244,Z1393,Z1393⟩,⟨Z2469,(R Z6495 u28 28),Z2469,Z2469⟩,⟨Z3501,Z7267,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,Z7474,(R u65 Z66 65)⟩,⟨(R Z885 u26 26),(R Z4892 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1712,Z5503,Z1712,Z1712⟩,⟨Z2772,(R (R Z6872 u52 52) u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u107 107),Z7667,(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5017 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u38 Z1948 38),Z5639,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z2945 57),(R (R Z6990 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4486,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1233 u84 84),(R (R (R Z5151 u42 42) u84 84) u106 106),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5817,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3335,Z7152,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4764 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1484,(R Z5283 u107 107),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z6717,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3545,(R Z7297 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3833,Z7516,Z141⟩,⟨Z940,(R Z4919 u84 84),Z940,Z940⟩,⟨Z1771,(R (R Z5548 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z6901,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4162 u84 84),Z7712,(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5045,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2016 71),(R Z5673 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R (R Z7025 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z620,(R (R Z4582 u42 42) u106 106),Z620,Z620⟩,⟨(R u90 Z1322 90),(R Z5181 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2344 u125 125),Z5858,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,Z7190,Z3385,Z3385⟩⟩,⟨⟨Z758,(R (R (R Z4803 u42 42) u76 76) u106 106),Z758,Z758⟩,⟨Z1554,Z5310,Z1554,Z1554⟩,⟨(R Z2582 u52 52),Z6752,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3609,Z7334,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7405,(R u65 Z22 65)⟩,⟨Z800,(R Z4834 u76 76),Z800,Z800⟩,⟨Z1620,Z5451,Z1620,Z1620⟩,⟨Z2655,Z6800,Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3877,Z7581,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,Z4961,Z1038,Z1038⟩,⟨Z1848,Z5579,Z1848,Z1848⟩,⟨(R u127 Z2866 127),Z6932,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4332 u42 42) u106 106),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),(R Z5090 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,(R (R (R Z5759 u42 42) u106 106) u107 107),Z2064,Z2064⟩,⟨(R u62 Z3181 62),Z7062,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z657,Z4700,Z657,Z657⟩,⟨Z1374,Z5228,Z1374,Z1374⟩,⟨Z2412,Z6327,Z2412,Z2412⟩,⟨Z3452,Z7242,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R (R Z7451 u28 28) u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z4872 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2748,(R Z6842 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4010 u42 42) u76 76) u106 106),Z7622,(R Z297 u102 102)⟩,⟨Z1073,Z4987,Z1073,Z1073⟩,⟨(R Z1920 u102 102),(R Z5620 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2928 u128 128),Z6959,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4430 u42 42) u106 106),Z7818,(R u90 Z483 90)⟩,⟨Z1207,(R (R Z5118 u84 84) u107 107),Z1207,Z1207⟩,⟨(R u121 Z2128 121),(R (R Z5780 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7101,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z696,(R Z4745 u76 76),Z696,Z696⟩,⟨(R (R Z1445 u76 76) u84 84),Z5255,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 Z2481 108),(R (R Z6525 u52 52) u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3512,Z7273,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R (R Z7481 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R u90 Z899 90),(R Z4899 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u38 Z1731 38),Z5513,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u62 Z2781 62),(R (R Z6883 u52 52) u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4100,(R (R Z7676 u52 52) u116 116),(R u71 Z327 71)⟩,⟨Z1101,(R Z5027 u107 107),Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z5645,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7000 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,(R (R (R Z4556 u42 42) u106 106) u107 107),Z548,Z548⟩,⟨(R u57 Z1251 57),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2313,Z5825,Z2313,Z2313⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4771 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5289,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z6723,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,Z7301,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3840,(R (R Z7537 u52 52) u116 116),Z161⟩,⟨(R Z964 u84 84),Z4925,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1779,(R Z5556 u107 107),Z1779,Z1779⟩,⟨Z2828,Z6905,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z343 7),(R Z4174 u84 84),(R (R Z7721 u52 52) u116 116),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5052,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7037,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z626,(R Z4610 u107 107),Z626,Z626⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5187 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2348,Z5987,Z2348,Z2348⟩,⟨Z3412,Z7194,Z3412,Z3412⟩⟩,⟨⟨Z774,(R Z4810 u76 76),Z774,Z774⟩,⟨(R Z1577 u63 63),Z5424,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2596,Z6757,Z2596,Z2596⟩,⟨Z3614,Z7342,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7417,(R u65 Z26 65)⟩,⟨(R Z807 u76 76),(R Z4842 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5466 u42 42) u106 106),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2660 u116 116),(R Z6808 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z247,(R Z3895 u76 76),(R (R (R Z7595 u28 28) u52 52) u116 116),Z247⟩,⟨Z1047,(R (R Z4969 u42 42) u106 106),Z1047,Z1047⟩,⟨(R u108 Z1855 108),(R (R Z5588 u42 42) u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2878,(R Z6936 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),Z4352,Z7777,(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R Z5099 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,(R (R Z5764 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u62 Z3192 62),Z7070,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z665,Z4716,Z665,Z665⟩,⟨Z1379,Z5232,Z1379,Z1379⟩,⟨Z2431,Z6407,Z2431,Z2431⟩,⟨Z3470,(R Z7250 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7461,(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z4881 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z5492,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,(R (R Z6854 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z305 7),(R Z4022 u76 76),Z7636,(R u7 Z305 7)⟩,⟨Z1077,(R Z4993 u107 107),Z1077,Z1077⟩,⟨(R u38 Z1925 38),Z5628,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u57 Z2935 57),(R Z6972 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z499,Z4452,(R (R Z7830 u52 52) u116 116),Z499⟩,⟨Z1222,(R (R Z5129 u84 84) u107 107),Z1222,Z1222⟩,⟨Z2207,(R (R Z5786 u42 42) u106 106),Z2207,Z2207⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),(R Z4749 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1453,(R (R Z5271 u42 42) u106 106),Z1453,Z1453⟩,⟨Z2489,(R (R (R Z6561 u28 28) u52 52) u116 116),Z2489,Z2489⟩,⟨Z3521,(R (R Z7281 u52 52) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,Z7494,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 Z910 90),(R Z4907 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5519,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6889,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4116,(R Z7689 u28 28),(R u71 Z331 71)⟩,⟨Z1106,Z5036,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R Z5664 u42 42) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7009,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4562 u42 42) u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5167 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2320,Z5833,Z2320,Z2320⟩,⟨Z3357,(R (R Z7170 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4776 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1499 u125 125),Z5299,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),Z6732,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3579,Z7308,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3859,(R (R Z7544 u52 52) u116 116),Z165⟩,⟨Z969,Z4931,Z969,Z969⟩,⟨(R Z1813 u107 107),Z5563,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2849 u63 63),Z6912,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4200,(R Z7741 u28 28),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2032 38),Z5685,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7043 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z632,Z4640,Z632,Z632⟩,⟨Z1353,Z5209,Z1353,Z1353⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6051,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3424,Z7203,Z3424,Z3424⟩⟩,⟨⟨Z778,(R Z4820 u76 76),Z778,Z778⟩,⟨(R u127 Z1586 127),Z5431,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6764,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3618,(R Z7356 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3754,Z7429,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R (R (R Z4859 u42 42) u76 76) u106 106) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1649,(R (R Z5470 u42 42) u106 106),Z1649,Z1649⟩,⟨(R Z2664 u116 116),Z6818,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3974 u76 76),Z7607,(R u38 Z267 38)⟩,⟨Z1054,Z4975,Z1054,Z1054⟩,⟨(R Z1867 u116 116),(R (R (R Z5608 u42 42) u106 106) u107 107),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2902 u64 64),Z6940,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4381 u42 42) u106 106),(R (R Z7785 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1195,(R Z5107 u84 84),Z1195,Z1195⟩,⟨(R Z2080 u102 102),(R (R Z5769 u42 42) u106 106),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7074,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z680,(R Z4734 u76 76),Z680,Z680⟩,⟨Z1389,Z5240,Z1389,Z1389⟩,⟨(R u127 Z2443 127),Z6457,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3488,Z7259,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R (R Z7466 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z871,(R Z4886 u76 76),Z871,Z871⟩,⟨(R u65 Z1701 65),Z5497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2767 u125 125),Z6863,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4064,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1081,(R (R Z5013 u42 42) u106 106),Z1081,Z1081⟩,⟨(R u38 Z1935 38),Z5633,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u57 Z2940 57),Z6983,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,(R (R Z4476 u42 42) u106 106),(R (R Z7848 u52 52) u116 116),Z515⟩,⟨(R Z1229 u84 84),(R Z5136 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),(R Z5807 u107 107),(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,⟨Z3325,(R (R Z7143 u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4755 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,(R (R Z5275 u42 42) u106 106),Z1464,Z1464⟩,⟨(R u108 Z2498 108),Z6655,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3527,Z7293,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,Z7503,(R u71 (R u65 Z115 65) 71)⟩,⟨Z922,(R Z4914 u84 84),Z922,Z922⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5544 u42 42) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u126 Z2803 126),Z6894,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4140 u84 84),Z7698,(R u7 Z335 7)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5668 u42 42) u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7017,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,(R (R Z4575 u42 42) u106 106),Z609,Z609⟩,⟨(R u121 Z1279 121),(R Z5173 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z5850,Z2332,Z2332⟩,⟨Z3376,Z7179,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z748 71),(R Z4781 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1515 62),Z5304,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u121 Z2551 121),Z6742,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3594,(R (R Z7318 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3863,Z7552,(R Z190 u84 84)⟩,⟨Z982,Z4935,Z982,Z982⟩,⟨(R Z1817 u107 107),Z5568,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2854,Z6920,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z367 71),(R Z4218 u107 107),(R Z7747 u28 28),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5065 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,Z5702,Z2038,Z2038⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7054,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z647,Z4658,Z647,Z647⟩,⟨(R Z1364 u28 28),Z5215,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),Z6211,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3434,Z7215,Z3434,Z3434⟩⟩,⟨⟨Z782,(R Z4824 u76 76),Z782,Z782⟩,⟨(R u127 Z1594 127),Z5436,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2625,Z6782,Z2625,Z2625⟩,⟨Z3645,Z7378,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37197 ok37197)
