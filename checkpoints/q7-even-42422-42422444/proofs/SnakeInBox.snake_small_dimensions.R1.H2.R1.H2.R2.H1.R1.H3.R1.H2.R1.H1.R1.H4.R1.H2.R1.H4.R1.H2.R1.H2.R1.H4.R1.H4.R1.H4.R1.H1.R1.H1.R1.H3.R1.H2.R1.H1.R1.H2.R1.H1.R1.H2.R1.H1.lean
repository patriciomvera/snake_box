import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39494 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 1071957877122252832) (lf 90117)) (node (lf 6375596055) (lf 119856096591962) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 13422362682) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8265145767599913156766) (lf 16845635616) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 13490135177) (lf 3506553) (lf 122057602613296) (lf 13490135177)) (node (lf 11611185285) (lf 7896107267041817853976) (lf 11611185285) (lf 11611185285)) (node (lf 117111478853765) (lf 8265123239698251857992) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608659657) (lf 2056376) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 11879587985) (lf 98965106671668) (lf 8560226109981379395658) (lf 11879587985)) (node (lf 97318390243469) (lf 14362706006) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769868) (lf 1035945570495938646) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479))) (node (node (lf 7896026205551422750854) (lf 136348770959418) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 7822284278442500816950) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 1130514566540247052) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227913) (lf 828750302432985110) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3293511) (lf 12349374500) (lf 1204359)) (node (lf 35736342700049) (lf 15301959806) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421881) (lf 14630469690) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709890896033) (lf 1130534359360454692) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11611021453) (lf 136348502523915) (lf 1507398) (lf 11611021453)) (node (lf 10847144912193109417990) (lf 981868290106933272) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687899719) (lf 125358688534614) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 16845930564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161207443) (lf 12080734260) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 100067638165556) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 15302656096) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161192) (lf 104462731952136) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715631349909) (lf 12886040640) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925158) (lf 981896881167351862) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060220809366) (lf 1130488178931875862) (lf 122060220809366) (lf 122060220809366)) (node (lf 3162391) (lf 1071957876451164182) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 104464745218086) (lf 4630618117)) (node (lf 15100813457) (lf 954857689203769368) (lf 15100813457) (lf 15100813457)) (node (lf 7121298999747529801888) (lf 13691781184) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 1103512761730449446) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1187975) (lf 963853892469833752) (lf 936853181466984510) (lf 1187975)) (node (lf 12416508041) (lf 98967590256692) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 16644669560) (lf 57729796874249) (lf 57729796874249)) (node (lf 663601) (lf 16845979722) (lf 663601) (lf 663601))) (node (node (lf 14295408787) (lf 981884783385329718) (lf 14295408787) (lf 14295408787)) (node (lf 11879702701) (lf 1026938374864945204) (lf 11879702701) (lf 11879702701)) (node (lf 123709085524113) (lf 1103464381204840456) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056381) (lf 130851011411976) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 117661435486294) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 1026940574022451254) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956382669815962) (lf 1130517865746268182) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277089) (lf 828752501724708890) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3424615) (lf 8560289140584953397286) (lf 73735)) (node (lf 11476983971) (lf 9150404799263056248856) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 15302393920) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 134701986136112) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731789) (lf 13691617415) (lf 8560199085085080240196) (lf 2214731789)) (node (lf 1044936279761125512) (lf 900825490133680192) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12175256455500754599946) (lf 125358553677908) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 1103512766159634536) (lf 2023635) (lf 2023635))) (node (node (lf 30238650343447) (lf 13691347002) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 16845438984) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 82473304375316) (lf 3162371) (lf 3162371))) (node (node (lf 14832279693) (lf 981902375571374166) (lf 14832279693) (lf 14832279693)) (node (lf 12953559213) (lf 12214845494) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 16845586458) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178801) (lf 127553684439066) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 107762877497376) (lf 286727)) (node (lf 12819112095) (lf 1117015861950873696) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 15302492218) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1004422578034032798) (lf 1103473179177041956) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 221195) (lf 3416479) (lf 909831590682116158) (lf 221195)) (node (lf 15369281669) (lf 1008918476918358040) (lf 15369281669) (lf 15369281669)) (node (lf 125907840311429) (lf 1035953272043389000) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257865) (lf 1130511271360757822) (lf 15638257865) (lf 15638257865))) (node (node (lf 1204243) (lf 112162266767412) (lf 127557308317776) (lf 1204243)) (node (lf 846771849111306380) (lf 125359359361120) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 123159932829786) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619768329) (lf 112163072041024) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 1026926280371077174) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1761367) (lf 1103509461450686476) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3539273) (lf 122056797306916) (lf 1335435)) (node (lf 10625612834976808763408) (lf 126452897923174) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691389089) (lf 126459138850874) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 138001058676774) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112711552835717) (lf 810731504870522904) (lf 13557497930) (lf 112711552835717)) (node (lf 15503515811) (lf 1035953268822163480) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 14631403610) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407076245678) (lf 138002265882694) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1220629) (lf 98965375664180) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 1026926280236859444) (lf 16040468655) (lf 16040468655)) (node (lf 1071978771065200842) (lf 1117015861346893920) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 141303956300009) (lf 107761266884616) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 720660063086346376) (lf 105561572507659) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653868811560468630) (lf 7896161326730020814902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951382) (lf 1103473178237517846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 8781505945485701529622) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 107763280150566) (lf 9463472261)) (node (lf 8265006124671624741008) (lf 1116987275789402136) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933327044768) (lf 954868682575216704) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867797004484) (lf 1130507971483648042) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1302667) (lf 125354527219736) (lf 1071961172301365310) (lf 1302667)) (node (lf 11879620745) (lf 963870387358842934) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035269) (lf 1026938377012428884) (lf 128107132035269) (lf 128107132035269)) (node (lf 974899) (lf 1130534361910591562) (lf 974899) (lf 974899))) (node (node (lf 14295441557) (lf 1035927978913873974) (lf 14295441557) (lf 14295441557)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322190992) (lf 1130493675550572552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007229) (lf 90169349013516) (lf 2007229) (lf 2007229))) (node (node (lf 981871590588432522) (lf 126457528508518) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953526425) (lf 981884782781349942) (lf 12953526425) (lf 12953526425)) (node (lf 1810651) (lf 1130534358420930582) (lf 1810651) (lf 1810651)) (node (lf 3309861) (lf 855785094605422618) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122439) (lf 3457393) (lf 1071950177185087530) (lf 1122439)) (node (lf 15235113123) (lf 981868287690752024) (lf 15235113123) (lf 15235113123)) (node (lf 46734143692867) (lf 12885934144) (lf 46734143692867) (lf 46734143692867)) (node (lf 131407277777063) (lf 16443113520) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473609) (lf 117659288002646) (lf 127556503011396) (lf 3288473609)) (node (lf 32438747488291) (lf 1035937877001551944) (lf 32438747488291) (lf 32438747488291)) (node (lf 8043708269824413548682) (lf 1026940576169934934) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056371) (lf 81372987424776) (lf 2056371) (lf 2056371))) (node (node (lf 84023517438318590189256710) (lf 117657073008698) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 112162400321590) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 91269397528596) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853200012) (lf 1035945571368353878) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1548461) (lf 954868679756480570) (lf 1548461) (lf 1548461)) (node (lf 69825364451359) (lf 1130493677161185312) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375413) (lf 828753601639006240) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548899) (lf 3522881) (lf 122056528871456) (lf 548899)) (node (lf 14966579355) (lf 126459139121254) (lf 14966579355) (lf 14966579355)) (node (lf 864796144030826654) (lf 116556688949306) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818464) (lf 1130500274499485732) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1269899) (lf 3441023) (lf 1071961177267748926) (lf 1269899)) (node (lf 125906229436549) (lf 116558433779736) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 126457259802696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 16845881406) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422740499) (lf 981883684142137396) (lf 130857453863016) (lf 3422740499)) (node (lf 3288719399) (lf 1867948) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 15302606938) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 936849886690279432) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685128) (lf 981890277923356679) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105015777091751) (lf 864791192469504054) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1130488178797658132) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 8191120063133374562326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3178833) (lf 8781415882289246978086) (lf 1597603)) (node (lf 10805829785) (lf 1032203) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744801) (lf 126452293746746) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 137999849930790) (lf 6913024067) (lf 6913024067))) (node (node (lf 253969) (lf 83571943882776) (lf 14899675230) (lf 253969)) (node (lf 8486322024707295297670) (lf 9150620972045170425880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1117015866581385312) (lf 57729259987013) (lf 57729259987013)) (node (lf 909417) (lf 2056262) (lf 909417) (lf 909417))) (node (node (lf 46732801155093) (lf 864791193341919286) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 109963242962996) (lf 12819226791) (lf 12819226791)) (node (lf 6510223433) (lf 16644866168) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410315284712) (lf 1044909887320539144) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 828750302635262088) (lf 963880280480464968) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526455) (lf 9150539923744552026166) (lf 12953526455) (lf 12953526455)) (node (lf 1558297154224275482) (lf 138001058545686) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 111060741341206) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3342687) (lf 999890383050162214) (lf 10000375941)) (node (lf 6644080675) (lf 98966247473176) (lf 6644080675) (lf 6644080675)) (node (lf 5033730115) (lf 8265123235300205346880) (lf 5033730115) (lf 5033730115)) (node (lf 1099005867796758692) (lf 1130517867088445482) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1433735) (lf 83571944439832) (lf 122058542137406) (lf 1433735)) (node (lf 15637717129) (lf 105564659515450) (lf 15637717129) (lf 15637717129)) (node (lf 127557309112516) (lf 8265123246295321624660) (lf 127557309112516) (lf 127557309112516)) (node (lf 1666396739890462770) (lf 1130531063778312272) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12147925125) (lf 12214951990) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 1026943872423166004) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 104463000387596) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403094669) (lf 13691314302) (lf 10403094669) (lf 10403094669)) (node (lf 9150449853405433594008) (lf 9150593966940080570422) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14832804045) (lf 1130496975293464602) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 999900282681540634) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209157) (lf 3424627) (lf 999900284157935664) (lf 40133852209157)) (node (lf 160531180961796) (lf 83571339903000) (lf 160531180961796) (lf 160531180961796)) (node (lf 125907571876035) (lf 13691846728) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108013067185963174) (lf 1130531061630828592) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5436219409) (lf 15302230151) (lf 1044949469739221062) (lf 5436219409)) (node (lf 10994520702000933650442) (lf 123158993928288) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981897982089117834) (lf 1026943874704867414) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224480056518695862450) (lf 84671522357256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118207768879251) (lf 15301959738) (lf 118207768879251) (lf 118207768879251)) (node (lf 169328347742228) (lf 1008906378532044854) (lf 169328347742228) (lf 169328347742228)) (node (lf 46734814781461) (lf 1130493675819008012) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 855765297758978068) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 117657073336406) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956091) (lf 125357210992698) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 1130500274231050272) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 7674638256163890004000) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 91270471270436) (lf 1204357)) (node (lf 8191210140627843104918) (lf 1867915) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 117656200593466) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 1130514568150859812) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1206973497100812292) (lf 100064618266635) (lf 999906881764573252) (lf 1206973497100812292)) (node (lf 56628540203047) (lf 9150548914451132366872) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655337027) (lf 1035944476218802260) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 134703328313412) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 1035926879670681652) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 16644407416) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1035947769519194202) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 1071957875511640072) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 1035933476472012864) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248573974) (lf 1130514567077117972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293455) (lf 936849887629803542) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483101701) (lf 3424597) (lf 12349390886) (lf 2483101701)) (node (lf 123708011454623) (lf 819749700382408728) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 1026930679088742464) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789635) (lf 16845684774) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 900803497418096664) (lf 1071984267011932264) (lf 647199)) (node (lf 15637733541) (lf 900818893063913524) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 136354744336504) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944113) (lf 134706147213382) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268876947) (lf 954863185621057590) (lf 10268876947) (lf 10268876947)) (node (lf 1450033) (lf 1026937275353301044) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 15436071014) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153058410180968632) (lf 8560226073697495678984) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 50031738707987) (lf 1035937874518523976) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 134700241305622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293467) (lf 127553416003606) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 8781587019075087368230) (lf 13221666949)) (node (lf 11208532131) (lf 8264961083723387158552) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 1026943873228472384) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616103) (lf 1130534359763107882) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 100067101958198) (lf 8781695118660283990078) (lf 1695919)) (node (lf 15637880969) (lf 123156845822010) (lf 15637880969) (lf 15637880969)) (node (lf 127557309112456) (lf 1008922873220038740) (lf 127557309112456) (lf 127557309112456)) (node (lf 2007251) (lf 16443621486) (lf 2007251) (lf 2007251))) (node (node (lf 7822230218758660702340) (lf 100064887291958) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 15302295604) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 137997836664840) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 114358605185036) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684894357) (lf 1035944471588290644) (lf 12684894357) (lf 12684894357)) (node (lf 1414164371814629402) (lf 1117018064128245814) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 1130511268944838682) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 1071941381092065306) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143287027277830) (lf 3408249) (lf 107763951239216) (lf 9740205143287027277830)) (node (lf 99517413499043) (lf 105563317338136) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747322053) (lf 8043744296414825070664) (lf 117111747322053) (lf 117111747322053)) (node (lf 8121032807) (lf 16845832262) (lf 8121032807) (lf 8121032807))) (node (node (lf 14026940557) (lf 136350985674872) (lf 15972810822) (lf 14026940557)) (node (lf 95668988559498) (lf 14228488276) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510062301381) (lf 15302574166) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007221) (lf 828752500516749320) (lf 2007221) (lf 2007221))) (node (node (lf 6715326495144419672198) (lf 1105978) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 1116992771199549494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922681532436) (lf 138001058463756) (lf 186922681532436) (lf 186922681532436)) (node (lf 3547567) (lf 114359142055956) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 14630871130) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 105561572507706) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025162959) (lf 1130511269347491872) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 936849888300892192) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 855771894828744736) (lf 155653)) (node (lf 6375858207) (lf 125359359058016) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 109959619084346) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973726) (lf 1130525562998865952) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 7379382255801213173892) (lf 3539321) (lf 127555160834096) (lf 7379382255801213173892)) (node (lf 15369347237) (lf 1026930676404387864) (lf 15369347237) (lf 15369347237)) (node (lf 125907571875973) (lf 981894678385999944) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257893) (lf 138003608961118) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027071633) (lf 98965375107124) (lf 122059347443786) (lf 14027071633)) (node (lf 846773498580123812) (lf 1117010366875762774) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 14362329174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8121147447) (lf 8781397851398063046664) (lf 8121147447) (lf 8121147447))) (node (node (lf 1253401) (lf 9060728890) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 7896071254737473241142) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098995421161226388) (lf 1130517865075179532) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260681) (lf 87970996813846) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3342663) (lf 107763145932836) (lf 1335431)) (node (lf 53328528744465) (lf 15436177510) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691421873) (lf 119855223881786) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345375905) (lf 1130496976098770982) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 13758505101) (lf 9060728843) (lf 122058139484230) (lf 13758505101)) (node (lf 88859811120685952352403462) (lf 1026943870544117784) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630687883331) (lf 1035945575730430038) (lf 56630687883331) (lf 56630687883331)) (node (lf 13503584176538181550126) (lf 1130525565414785092) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013756563) (lf 1116991672695062580) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 819754096684089396) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1117018066946818144) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161192) (lf 8191210127429340741640) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 101715094446217) (lf 1116998269764829248) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925142) (lf 125358017265718) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1103469879702585366) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 855766397270605846) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 8191210143922015158310) (lf 2483200005)) (node (lf 15101075617) (lf 963864888458526744) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545776) (lf 112163071967296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425541) (lf 1130534359494672422) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1302673) (lf 981868290710913048) (lf 12751257662) (lf 1302673)) (node (lf 15637880999) (lf 864791195556511798) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077023300) (lf 1671294) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047094321) (lf 1130525565817438282) (lf 7047094321) (lf 7047094321))) (node (node (lf 117110136283283) (lf 981884783653765174) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 117659824472116) (lf 106114751783085) (lf 106114751783085)) (node (lf 1008921229322191048) (lf 1130485978969063432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 82472767504396) (lf 2105565) (lf 2105565))) (node (node (lf 10671579283) (lf 123158993625184) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 8486484158687564480566) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 16442900502) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 747682205236772890) (lf 3178789) (lf 3178789)))) (node (node (node (lf 188423) (lf 3457383) (lf 8781650069469870669862) (lf 188423)) (node (lf 12013854883) (lf 819738703521300504) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 125357211500608) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 138000521019440) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 13691617419) (lf 114362363281476) (lf 3288473613)) (node (lf 1044936280432230536) (lf 12886310976) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 113813212455107) (lf 126458065109076) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 1130534363923857512) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 116557292929082) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 12080627764) (lf 12282388643) (lf 12282388643)) (node (lf 14295916691) (lf 1130525561388253192) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 828750302298767380) (lf 3187075) (lf 3187075))) (node (node (lf 846764701211852940) (lf 1008923973335646294) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1581245) (lf 1116992771602710582) (lf 1581245) (lf 1581245)) (node (lf 52232909938767) (lf 1130525562596212762) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211569) (lf 8781650062872800903194) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 10737991712) (lf 548875)) (node (lf 14966595743) (lf 123154363039840) (lf 14966595743) (lf 14966595743)) (node (lf 105565935550638) (lf 1671226) (lf 105565935550638) (lf 105565935550638)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297))) (node (node (lf 352267) (lf 3359103) (lf 12752191550) (lf 352267)) (node (lf 99517413499013) (lf 125358017019928) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377182341) (lf 15302459464) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835899593) (lf 138001460543550) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 130855843250256) (lf 1543675923)) (node (lf 846773498580074636) (lf 15033794656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 9150593986731289870426) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619751945) (lf 954868683179196480) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 8486367065097252634678) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1130534357749841932) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7010510428015306260502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3162443) (lf 127554355527716) (lf 1597579)) (node (lf 10625756950164884619280) (lf 126453166358630) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197744825) (lf 1867834) (lf 141300197744825) (lf 141300197744825)) (node (lf 9445746397716005126304) (lf 1130507971215212582) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 13758734477) (lf 810731505138958360) (lf 13960151120) (lf 13758734477)) (node (lf 12282355879) (lf 15302066200) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 119860458668122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040706222) (lf 134704133701702) (lf 16040706222) (lf 16040706222))) (node (node (lf 29138736029715) (lf 100064618299446) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 105565196386356) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 15436906598) (lf 1712209) (lf 1712209)) (node (lf 141303956299961) (lf 8560172030501967134728) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 828750302635278484) (lf 105562445430848) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288719541) (lf 1026937275487518774) (lf 106115288719541) (lf 106115288719541)) (node (lf 1794139) (lf 1130494776001740822) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 107762206408726) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3277151) (lf 8560172046994641551398) (lf 10000343173)) (node (lf 1335331) (lf 94568201568280) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 1026938375670251584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004452) (lf 1130511270018580522) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 111063425695806) (lf 1433739)) (node (lf 15637815461) (lf 1035927981396901942) (lf 15637815461) (lf 15637815461)) (node (lf 114912455598217) (lf 117661971955796) (lf 114912455598217) (lf 114912455598217)) (node (lf 811091) (lf 16443375696) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 1035927979182309430) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 1026940573888233524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1103473177297993736) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 855785093665898508) (lf 1810621) (lf 1810621))) (node (node (lf 10805797013) (lf 1671179) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 1026943872557383734) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1130491477735243802) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 882806692369694746) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1237127) (lf 3482023) (lf 114360618450986) (lf 1237127)) (node (lf 8338730055520019054755) (lf 125354526588952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459205866317692932) (lf 1116998269160849472) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1108016365787996386) (lf 16845766704) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 5435957257) (lf 117659288035414) (lf 8781695121958818873412) (lf 5435957257)) (node (lf 10994520702000933650442) (lf 13423181896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 927853687049044106) (lf 119861129461846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 828744803935240200) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279848181766) (lf 119856096297018) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 954863182198292534) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569923) (lf 1130485979237498892) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 96766955749396) (lf 3252619) (lf 3252619))) (node (node (lf 990895282450497676) (lf 14362402902) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1564735) (lf 963875879145439290) (lf 1564735) (lf 1564735)) (node (lf 69825364418639) (lf 1103473178908606496) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 7010510433512864399392) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 127554087092256) (lf 77978150488493595035746308)) (node (lf 12819095703) (lf 1867783) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 981902372551442490) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401457250336) (lf 138001058660388) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1400971) (lf 3506559) (lf 909834889216999492) (lf 1400971)) (node (lf 8412526040113556504708) (lf 8043744270026546003992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 136352864600136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 1130525565012131902) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 125356406267956) (lf 8781695136252470034526) (lf 5570224147)) (node (lf 4228259887) (lf 136354744074360) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1117018066544164954) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 12349145096) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520954929301) (lf 981890281211904064) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 918844287360761910) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672326) (lf 1130494775867523092) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211535) (lf 96767089967126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 855785095410728998) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 1138814) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171377) (lf 1032250) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 1130514568285077542) (lf 6913024035) (lf 6913024035))) (node (node (lf 385041) (lf 83572212318232) (lf 15570763880) (lf 385041)) (node (lf 11879637157) (lf 1035911485635477528) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 123158993551456) (lf 40136939708425) (lf 40136939708425)) (node (lf 909393) (lf 138003608223814) (lf 909393) (lf 909393))) (node (node (lf 46732801122309) (lf 900819990092513334) (lf 46732801122309) (lf 46732801122309)) (node (lf 16040452263) (lf 9150485879449511854132) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 1867902) (lf 53331750363153) (lf 53331750363153)) (node (lf 9445854497302812360888) (lf 1071931485487415304) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 981894678989979720) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 954863185017077814) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 1103486372377247766) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 114359276273686) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 8781559997477323096102) (lf 11074117765)) (node (lf 2886000675) (lf 819738698957897752) (lf 2886000675) (lf 2886000675)) (node (lf 6644342851) (lf 1026940574693539904) (lf 6644342851) (lf 6644342851)) (node (lf 1892455) (lf 16845717546) (lf 1892455) (lf 1892455))) (node (node (lf 1695879) (lf 83572212875288) (lf 127556100358206) (lf 1695879)) (node (lf 12416589961) (lf 13691617338) (lf 12416589961) (lf 12416589961)) (node (lf 114362699776136) (lf 981901275455766612) (lf 114362699776136) (lf 114362699776136)) (node (lf 2023669) (lf 1130534362313244752) (lf 2023669) (lf 2023669))) (node (node (lf 14295408773) (lf 1116992772206690358) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 6107603027) (lf 138001058430984) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 107761535320076) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12684845205) (lf 963886877550231636) (lf 12684845205) (lf 12684845205)) (node (lf 34638576050203) (lf 1008906380545622070) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810645) (lf 1130500273828397082) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 104463939911706) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3539315) (lf 1044936280431722544) (lf 9739988966106397196292)) (node (lf 11611185315) (lf 8265006119719660945432) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289283) (lf 1117004871196672072) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996326) (lf 1103512762401538096) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9731940489) (lf 1409159) (lf 1071971067906097222) (lf 9731940489)) (node (lf 783720904639398026) (lf 1671340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082885) (lf 123159664394326) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 828750301493461000) (lf 2040053) (lf 2040053))) (node (node (lf 118209782161559) (lf 126452897726522) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 125356539854902) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681647172) (lf 1130494775330652172) (lf 186922681647172) (lf 186922681647172)) (node (lf 3449251) (lf 104463537258516) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 1008926172627337306) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 1035933474257109050) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424395685918) (lf 138001058627616) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 96767761055776) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 828755800930730020) (lf 1335429)) (node (lf 1318945) (lf 136354743771256) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 1008926169741606970) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 16443015204) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1206973497100812292) (lf 105562176487435) (lf 1044942878038360132) (lf 1206973497100812292)) (node (lf 10846928735012479320070) (lf 963853891597418520) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56629748359235) (lf 14228750420) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927727) (lf 138001863196740) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 12080021511) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 1409150) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 14630764634) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 7231979435594699227144) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715631349911) (lf 1035933476740448320) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 900819989488533558) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 1130517865612050452) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326223) (lf 12349259798) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630585349) (lf 3490133) (lf 999900283486847014) (lf 4630585349)) (node (lf 12953329817) (lf 94568201011224) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695665) (lf 109964048269376) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 112160387686424) (lf 882809985267433534) (lf 647215)) (node (lf 12416589991) (lf 963869287847215156) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874309) (lf 15302492286) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449747505) (lf 138004682096710) (lf 7449747505) (lf 7449747505))) (node (node (lf 99516071190675) (lf 954863185889493046) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362477615) (lf 116560312827956) (lf 4362477615) (lf 4362477615)) (node (lf 123709085573321) (lf 1117019159881777254) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056411) (lf 8781587002582412951560) (lf 2056411) (lf 2056411))) (node (node (lf 10404224882845061103626) (lf 13422878792) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675162) (lf 137998776188950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178785) (lf 130851950936086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 122056931524646) (lf 13221798021)) (node (lf 11476967587) (lf 1026920780799590424) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 123158187999296) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 138001058758704) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574581133446) (lf 100067101990966) (lf 936856480001867844) (lf 7600842271574581133446)) (node (lf 828759099600830600) (lf 1409082) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 1035953272848695380) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 16846274670) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 105562176487482) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 125356406194228) (lf 3959840803) (lf 3959840803)) (node (lf 5839151123) (lf 1130514566271811592) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 122055186694156) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832378005) (lf 1117009264881107028) (lf 14832378005) (lf 14832378005)) (node (lf 1414164371814563866) (lf 125356540411958) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 137999044624410) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 8781559990880253329434) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10268778629) (lf 3424633) (lf 11811733552) (lf 10268778629)) (node (lf 125905692565667) (lf 864774699795087384) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840344261) (lf 8265105225299742343240) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274569) (lf 138002266783818) (lf 7047274569) (lf 7047274569))) (node (node (lf 10805715081) (lf 136350985707640) (lf 1044957166320730182) (lf 10805715081)) (node (lf 97318390292645) (lf 1117009267364134996) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1117018066275729494) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 90169080578056) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 475147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 100064014319670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 1130507969470382092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3383707) (lf 122055723565076) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1117012563415990362) (lf 4228112411) (lf 4228112411)) (node (lf 34638576148527) (lf 112163608395834) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162911) (lf 137999447277600) (lf 123710025162911) (lf 123710025162911)) (node (lf 3391803) (lf 12349341728) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 104464342564896) (lf 286725)) (node (lf 10805829787) (lf 1035951068658057312) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 119860458373178) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 1130531060557086752) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1138699) (lf 3187075) (lf 130853695766576) (lf 1138699)) (node (lf 12148056197) (lf 9150485864056349065240) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1026943873765343304) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 138004280049768) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 864790093830291508) (lf 127556905664586) (lf 14027202705)) (node (lf 792728653582860428) (lf 117659287928918) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 1117010363788755030) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8523800679) (lf 93467615510536) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143619768341) (lf 9329164346) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 8043645207327418089526) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 16442818572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3408201) (lf 11006427172) (lf 1597575)) (node (lf 53330676293657) (lf 1117019160485757030) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421857) (lf 125359358738490) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564942032) (lf 1103478676869480486) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11610988677) (lf 94568201642008) (lf 127555697705030) (lf 11610988677)) (node (lf 11745419427) (lf 9150593950447406153752) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 14362968150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040902862) (lf 1103509465208782916) (lf 16040902862) (lf 16040902862))) (node (node (lf 14161240211) (lf 1116991672963498036) (lf 14161240211) (lf 14161240211)) (node (lf 11879702695) (lf 125356405637172) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 125359358984288) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 882780298453483528) (lf 25233924214) (lf 25233924214))) (node (node (lf 101715631349897) (lf 1116998270033264704) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076626847213796245654) (lf 13691699254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254360342678) (lf 1130491477466808342) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227927) (lf 104463671476246) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 8560145025396877279270) (lf 4630683653)) (node (lf 123708011454617) (lf 125355869536280) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595545760) (lf 1026937276158607424) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 1130500274902138922) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433745) (lf 981868290979348504) (lf 999903577189695550) (lf 1433745)) (node (lf 15637733513) (lf 900819992575541302) (lf 15637733513) (lf 15637733513)) (node (lf 12101532530700077023240) (lf 8043744303011894837332) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1657385142991847472) (lf 1103509465611436106) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268876933) (lf 1008906381149601846) (lf 10268876933) (lf 10268876933)) (node (lf 12953460911) (lf 9150548929844295155764) (lf 12953460911) (lf 12953460911)) (node (lf 8265082710607389065360) (lf 1130488177992351752) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 8781343810401557757964) (lf 2105533) (lf 2105533))) (node (node (lf 14698143899) (lf 15302492167) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 119858981978166) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 16845553686) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 8191102050933888303130) (lf 3195173) (lf 3195173)))) (node (node (node (lf 319495) (lf 3285391) (lf 855785095679164458) (lf 319495)) (node (lf 15235080355) (lf 864774695634288664) (lf 15235080355) (lf 15235080355)) (node (lf 1017928978064244931) (lf 126456722931776) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798886) (lf 1130514568956166192) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 116559776374868) (lf 8560226106682844512324) (lf 5435957261)) (node (lf 1044936280432214152) (lf 963880282963492936) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 120410416455883) (lf 9150621005030519259220) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056419) (lf 76974940848136) (lf 2056419) (lf 2056419))) (node (node (lf 47832447049751) (lf 116557561364538) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 864791188308705334) (lf 12282388627) (lf 12282388627)) (node (lf 14698602707) (lf 1103509461182251016) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 87970862596116) (lf 3195139) (lf 3195139))) (node (node (lf 990879889287708812) (lf 125358687969366) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685058221) (lf 900825483422728250) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130531060154433562) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244337) (lf 828752502127362080) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 999887084515278880) (lf 286739)) (node (lf 10671579287) (lf 123154631475296) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550622) (lf 13691240506) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332689952801) (lf 1130496975964553252) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 3383707) (lf 999903583229689918) (lf 614411)) (node (lf 125906229502117) (lf 1035940074682630168) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 1117018065336205384) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016101) (lf 1130514569895690302) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 8781695128555888640080) (lf 1812111379)) (node (lf 1433647) (lf 123156846067808) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1008926171754922074) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 101164197134344) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261025489527685140) (lf 963875882433953856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 105565330604086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 1103464382010146836) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 91269531746326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3195211) (lf 765703200816054310) (lf 1335443)) (node (lf 10625756967207516225552) (lf 16644137080) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691323553) (lf 15301853242) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564843680) (lf 1130511269750145062) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7527046280383705464964) (lf 819738704125280280) (lf 999913478834339920) (lf 7527046280383705464964)) (node (lf 15503581351) (lf 125354527146008) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 125359359623264) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 138002668585030) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801122323) (lf 100064886734902) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 8265042163909842763828) (lf 12819226795) (lf 12819226795)) (node (lf 5436465225) (lf 1117019166726881382) (lf 5436465225) (lf 5436465225)) (node (lf 136905775456441) (lf 936823494653034504) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828746454143238280) (lf 112163608911944) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 8486457137089800208438) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 1130496975025029142) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 10066903062) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3293535) (lf 909818389160575014) (lf 11074084997)) (node (lf 2617548835) (lf 918833290231054360) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 117660629778496) (lf 1597507) (lf 1597507)) (node (lf 9003056068993060733092) (lf 138000118366250) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 114361960628286) (lf 1695883)) (node (lf 12416491657) (lf 12215222326) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 9150548947436481200212) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 16846028880) (lf 811059) (lf 811059))) (node (node (lf 117108257235077) (lf 12214919222) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460881) (lf 119858847760436) (lf 12953460881) (lf 12953460881)) (node (lf 1008921229187940496) (lf 1130494775062216712) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153058959936684220) (lf 12349177868) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10805797005) (lf 136353133158520) (lf 10805797005) (lf 10805797005)) (node (lf 136902151184537) (lf 8486511180285328752694) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 1130493676758532122) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 101165405093914) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1368199) (lf 3359091) (lf 936849889374634032) (lf 1368199)) (node (lf 1351717) (lf 1035911484024504344) (lf 1351717) (lf 1351717)) (node (lf 112713432342723) (lf 954875284611039304) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394278) (lf 1130525564072607792) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288604689) (lf 119858311258202) (lf 1071967769371164742) (lf 3288604689)) (node (lf 1342097980609806346) (lf 109962706534472) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 981897982156300426) (lf 9150566962934502342742) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1859763) (lf 82472499068936) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 123154362794042) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 963870381587251254) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569875) (lf 1130488178260787212) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 12349243412) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853150860) (lf 1117010364392734806) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356244535) (lf 981890277923356730) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418591) (lf 1130494776672829472) (lf 69825364418591) (lf 69825364418591)) (node (lf 3424565) (lf 91270202834976) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 130852622024736) (lf 1106053)) (node (lf 14966579351) (lf 1867911) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1008923970718318650) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 1130507971080994852) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1663115) (lf 3539327) (lf 936856486981271620) (lf 1663115)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 13422805064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 1130531062570352702) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 125356406300724) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 15302230142) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 125358956331098) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 999900281473581064) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 1008911878976176192) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 7822320307239519846454) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104422856248672278) (lf 1103486372243030036) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244303) (lf 855785094336987158) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3375445) (lf 101166210400294) (lf 872488965)) (node (lf 15100813471) (lf 136348502573176) (lf 15100813471) (lf 15100813471)) (node (lf 106115557171361) (lf 136347898544186) (lf 106115557171361) (lf 106115557171361)) (node (lf 1594330349826490402) (lf 1130517866820010022) (lf 1594330349826490402) (lf 1594330349826490402))) (node (node (lf 647185) (lf 864774700399067160) (lf 15973417070) (lf 647185)) (node (lf 12416508069) (lf 10201579544) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874311) (lf 126459139686502) (lf 57729796874311) (lf 57729796874311)) (node (lf 909361) (lf 134705744511046) (lf 909361) (lf 909361))) (node (node (lf 10182836929063844724740) (lf 112162400952374) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040583343) (lf 125358017249332) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 136354743697528) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 111059801817096) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 50029859659795) (lf 125357748445256) (lf 50029859659795) (lf 50029859659795)) (node (lf 136902151184567) (lf 8043744286519220420662) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 1130507970141470742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 8781587010278994346006) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 114360350015526) (lf 13221601413)) (node (lf 3422871587) (lf 7084369463003828371480) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 119859653066816) (lf 5033746499) (lf 5033746499)) (node (lf 57731273482311) (lf 1130525563669954602) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433759) (lf 98967590330420) (lf 130854635290686) (lf 1433759)) (node (lf 15637881009) (lf 117659287601210) (lf 15637881009) (lf 15637881009)) (node (lf 1044949476249731208) (lf 1026943874570649684) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056437) (lf 16846143582) (lf 2056437) (lf 2056437))) (node (node (lf 14295670933) (lf 1116992772475125814) (lf 14295670933) (lf 14295670933)) (node (lf 3959857203) (lf 1008905281033994292) (lf 3959857203) (lf 3959857203)) (node (lf 5704933443) (lf 1103486371437723656) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563509310) (lf 9395814412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14832328845) (lf 1008922873824018516) (lf 14832328845) (lf 14832328845)) (node (lf 32439015923739) (lf 1035953270835429430) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810637) (lf 138001058578458) (lf 1810637) (lf 1810637)) (node (lf 3326247) (lf 8781505947684724785178) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760533807327459983364) (lf 3252619) (lf 1071957878195994672) (lf 79791760533807327459983364)) (node (lf 12148056227) (lf 1026926278357811224) (lf 12148056227) (lf 12148056227)) (node (lf 125907840311491) (lf 1026937276695478344) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 1130534360165761072) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715085) (lf 1409035) (lf 14898937926) (lf 10805715085)) (node (lf 95669055742090) (lf 963886880033259604) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724082829) (lf 9150593984532266614870) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007269) (lf 87970057289736) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145171) (lf 126453166161978) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 1035927976698921014) (lf 101716973625493) (lf 101716973625493)) (node (lf 186922681647124) (lf 1130496974353940492) (lf 186922681647124) (lf 186922681647124)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 1035947770123173978) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956087) (lf 12885426234) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 1103486373048336416) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424567) (lf 855785095008075808) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 96768029491236) (lf 1597573)) (node (lf 35736342749209) (lf 15301853191) (lf 35736342749209) (lf 35736342749209)) (node (lf 1441187619047604256) (lf 125358956036154) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 1130525563267301412) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1206973497100812292) (lf 117656804573195) (lf 1071964475802632260) (lf 1206973497100812292)) (node (lf 10847144907794593103878) (lf 8265123213309972791320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834058006599) (lf 981902380201885782) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 1130517868833275972) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 1026920782678638644) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1117012562812010586) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 855758700689211400) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 101715094462601) (lf 12886007872) (lf 101715094462601) (lf 101715094462601)) (node (lf 135801968320663) (lf 954875283403079734) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068439) (lf 1130525562193559572) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195157) (lf 999900282413105174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 1044936279760633894) (lf 1409392645)) (node (lf 15100813465) (lf 864785696656195608) (lf 15100813465) (lf 15100813465)) (node (lf 141300197695649) (lf 900825487046672448) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007363) (lf 1103509463195516966) (lf 15504007363) (lf 15504007363))) (node (node (lf 81605370723245044590002182) (lf 954846692946640920) (lf 7674728344649111994430) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 12081004596) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 15436709990) (lf 44535120437257) (lf 44535120437257)) (node (lf 860241) (lf 1130517869235929162) (lf 860241) (lf 860241))) (node (node (lf 117108257235091) (lf 963870384875814966) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477585) (lf 8043744285419708792884) (lf 4362477585) (lf 4362477585)) (node (lf 123709085556937) (lf 16644030584) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105595) (lf 122054918258696) (lf 2105595) (lf 2105595))) (node (node (lf 10404368998033136959498) (lf 1117002667811340360) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 963870384271835190) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029609626) (lf 1103492969447112726) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211553) (lf 8560289131788860375062) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7231862348606289805445) (lf 3539297) (lf 127554489745446) (lf 7231862348606289805445)) (node (lf 12013838499) (lf 8486322012608304431128) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1008911878103760960) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 1130507971886301232) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 11543863354) (lf 13153910852) (lf 1187857)) (node (lf 1044936280432230564) (lf 136350985551930) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12175256455500754599946) (lf 15302557780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 1130531064717836382) (lf 2056439) (lf 2056439))) (node (node (lf 30238247673875) (lf 105562444922938) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130517864806744072) (lf 14430150867) (lf 14430150867)) (node (lf 17248821441) (lf 127552744914956) (lf 17248821441) (lf 17248821441))) (node (node (lf 12684894349) (lf 1117009265149542484) (lf 12684894349) (lf 12684894349)) (node (lf 1414162721943142426) (lf 126456051843126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 1130514567479771162) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 114359544709146) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13490004101) (lf 3449251) (lf 1044931877553094704) (lf 13490004101)) (node (lf 125906229436579) (lf 918844285347495960) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342661) (lf 1026938376207122504) (lf 112713432342661) (lf 112713432342661)) (node (lf 8121032777) (lf 138002669437008) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879456905) (lf 819754097288069172) (lf 1071978764487606342) (lf 11879456905)) (node (lf 97318390292621) (lf 116559776301140) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769924) (lf 125358687895638) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523817079) (lf 828753600028393480) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026202252887867526) (lf 1138746) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330671253) (lf 1130511268005314572) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1117012563684425818) (lf 6375596059) (lf 6375596059)) (node (lf 69823216705591) (lf 981894675969933370) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 1130514567882424352) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440955) (lf 999900283084193824) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 8560145022098342395936) (lf 548869)) (node (lf 10805829783) (lf 15033491552) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 123158993305658) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926440472734) (lf 1130534359092019232) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 106507) (lf 3219847) (lf 104465953243198) (lf 106507)) (node (lf 15369412773) (lf 963882480644571160) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1008916276150272072) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 138004682702958) (lf 16712016103) (lf 16712016103))) (node (node (lf 7674638256168252833928) (lf 900818890580885556) (lf 122059750096976) (lf 7674638256168252833928)) (node (lf 846773498580123788) (lf 14631141466) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1026943874973302874) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 96766150443016) (lf 8523800663) (lf 8523800663))) (node (node (lf 13745439023113) (lf 900825487650652224) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 8265006136212335362102) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 1130525561656688652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3178765) (lf 90170020102166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3457353) (lf 114360215797796) (lf 1204363)) (node (lf 53330676293649) (lf 1117019160754192486) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389105) (lf 123153758814266) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 1130500274633703462) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13758472325) (lf 94568201674776) (lf 130854232637510) (lf 13758472325)) (node (lf 12282290339) (lf 1008889887871205400) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 117661435412566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040902830) (lf 1130534361507938372) (lf 16040902830) (lf 16040902830))) (node (node (lf 7748434236364146507923) (lf 98965107228724) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 12080070708) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 1035951068054077536) (lf 16040845519) (lf 16040845519)) (node (lf 25233924200) (lf 7674728314962298044424) (lf 25233924200) (lf 25233924200))) (node (node (lf 6789122479188201341064) (lf 105562176995392) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651826838) (lf 112162400878646) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254830145686) (lf 1130493676490096662) (lf 135254830145686) (lf 135254830145686)) (node (lf 3277079) (lf 8191210135125922136086) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 8781505954281794551846) (lf 4630814725)) (node (lf 123708011454609) (lf 11543969816) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933595480224) (lf 116561118134336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474179749) (lf 138001058709546) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 1044939574134489150) (lf 1695889)) (node (lf 12416589989) (lf 954863188104085558) (lf 12416589989) (lf 12416589989)) (node (lf 12101532530700077006856) (lf 8265105231896812109908) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 974931) (lf 1130531063375659082) (lf 974931) (lf 974931))) (node (node (lf 12147957909) (lf 125356540485686) (lf 12147957909) (lf 12147957909)) (node (lf 12953460909) (lf 963869284760207412) (lf 12953460909) (lf 12953460909)) (node (lf 941365585509941392) (lf 1130491476527284232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007261) (lf 87970325725196) (lf 2007261) (lf 2007261))) (node (node (lf 14698111123) (lf 15302492295) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280857) (lf 9150566945342316298294) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853197) (lf 1130525562327777302) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 8781415875692177211418) (lf 3227941) (lf 3227941)))) (node (node (node (lf 581639) (lf 3309935) (lf 12349423658) (lf 581639)) (node (lf 12013887651) (lf 112160387055640) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1035933475868033088) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118569510) (lf 1130517867491098672) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 2214731785) (lf 116559776407636) (lf 122058944790596) (lf 2214731785)) (node (lf 1400875) (lf 125357748748360) (lf 1400875) (lf 1400875)) (node (lf 120410282221763) (lf 14228111444) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 828743704423596040) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 117656804573242) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 819754100241744018) (lf 900819985864540214) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134467) (lf 1130531058946473992) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 7010510426915794632724) (lf 3219847) (lf 3219847))) (node (node (lf 990895282853200020) (lf 1035945571099918422) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1548469) (lf 112163071459386) (lf 1548469) (lf 1548469)) (node (lf 69825364451407) (lf 1130534358689366042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260721) (lf 90170691190816) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548883) (lf 3506497) (lf 114359947362336) (lf 548883)) (node (lf 12819095707) (lf 126459138850823) (lf 12819095707) (lf 12819095707)) (node (lf 105565935485086) (lf 125358553333818) (lf 105565935485086) (lf 105565935485086)) (node (lf 193520556818512) (lf 1103478676735262756) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1155211) (lf 3408255) (lf 1044939579503476798) (lf 1155211)) (node (lf 125905692565637) (lf 13691453464) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 125357748371528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 1130517868430622782) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812127763) (lf 963869285632622644) (lf 127558247841886) (lf 1812127763)) (node (lf 3288719403) (lf 126459139424358) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1035953273251348570) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 909828288926007304) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261021641035644936) (lf 963875882702389312) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101717107957911) (lf 9150449851752004452406) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641372183) (lf 1130485979774369812) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 93468555034646) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3293515) (lf 8191120071929467584550) (lf 1597587)) (node (lf 87046201075363972919787536) (lf 1106046) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744817) (lf 15435874362) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214430625952) (lf 134701315047462) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 139271) (lf 819738704393715736) (lf 1044949475108126800) (lf 139271)) (node (lf 15503646887) (lf 126454038577176) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 15034056800) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407076245678) (lf 2007110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 29138736029701) (lf 864791193073483830) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040452267) (lf 1026930678283436084) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 126459139047526) (lf 6510223439) (lf 6510223439)) (node (lf 141303956185273) (lf 9127378952) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 828750302635278472) (lf 954873081225707592) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107974297) (lf 116560447045686) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558297154224275530) (lf 1130500273559961622) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490073) (lf 999881586957139990) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 11140644902) (lf 13221568645)) (node (lf 2885984291) (lf 1026919681287946264) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 963875881829974080) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 1130514568553513002) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302663) (lf 1116976279800709144) (lf 8781587032269226901566) (lf 1302663)) (node (lf 15637880997) (lf 100067101884470) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035209) (lf 963886876946251860) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 1130525566220091472) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 12214255627) (lf 117110136316053) (lf 117110136316053)) (node (lf 864788446912544912) (lf 981883683269722164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 1130496974085505032) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 1044936278015803404) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684894363) (lf 136353133191288) (lf 12684894363) (lf 12684894363)) (node (lf 16711622809) (lf 123157516910646) (lf 16711622809) (lf 16711622809)) (node (lf 1843421) (lf 1130494776270176282) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 12349292570) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3391859) (lf 12349472816) (lf 1122313)) (node (lf 1315079680977813508) (lf 10201022488) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 117111478853827) (lf 125358017413192) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071984270166999206) (lf 1103509463866605616) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436088337) (lf 119858311290970) (lf 13959299142) (lf 5436088337)) (node (lf 1342104577880973322) (lf 119860459044954) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 981896882577490058) (lf 981902374967394390) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1728691) (lf 828747002958528520) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 15301296139) (lf 100615582834835) (lf 100615582834835)) (node (lf 1387137825643986964) (lf 981884780365168694) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1130491476795719692) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 1071957876316946452) (lf 3293443) (lf 3293443))) (node (node (lf 1302559) (lf 117656804900950) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 1008911876090232890) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1130496975696117792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 8191102054232423186464) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 828753601907441700) (lf 1138821)) (node (lf 14966841503) (lf 1867787) (lf 14966841503) (lf 14966841503)) (node (lf 35738356162593) (lf 125358687567930) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 137999715713060) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1155085) (lf 83571943604235) (lf 13154844740) (lf 1155085)) (node (lf 30239724199971) (lf 1026938372985896984) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172896167501956) (lf 125358554316884) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523735143) (lf 1130534361105285182) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 15436447846) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 126458467762266) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 1044936277747367944) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 125357211574336) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 1130507970007253012) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260687) (lf 101165136658454) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 936849888703545382) (lf 1409359877)) (node (lf 106113677910169) (lf 810742501127651352) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 918844288031850560) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504023779) (lf 16443031590) (lf 15504023779) (lf 15504023779))) (node (node (lf 385055) (lf 864774700667502616) (lf 1071978769453793374) (lf 385055)) (node (lf 11208532105) (lf 819754099771097140) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453641) (lf 1867980) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944145) (lf 138004279394374) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182981044251920580612) (lf 112162400985142) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781505959783715651750) (lf 13691682868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858317001) (lf 136354877866086) (lf 114912858317001) (lf 114912858317001)) (node (lf 1121531563521933496) (lf 114358336749576) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 50031738740763) (lf 125357748478024) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639129) (lf 1026938374999162934) (lf 12416639129) (lf 12416639129)) (node (lf 120410684874907) (lf 1130511268676403222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 122055857782806) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3440993) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 6644097059) (lf 7896026202248525037592) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 981890280339488832) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 1130531061228175402) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695903) (lf 98967590363188) (lf 8781650082664010203198) (lf 1695903)) (node (lf 15637815433) (lf 119858310889530) (lf 15637815433) (lf 15637815433)) (node (lf 127556839309448) (lf 123159530176596) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007267) (lf 16443572328) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283269) (lf 100064618856502) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 1035953270701211700) (lf 3557187619) (lf 3557187619)) (node (lf 5704933395) (lf 1130507969201946632) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884026638398) (lf 111060070252556) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805747853) (lf 125358553751636) (lf 10805747853) (lf 10805747853)) (node (lf 1414164371814629418) (lf 15302311990) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 10335338522) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 104465416306736) (lf 9740205138888510980100)) (node (lf 15369281699) (lf 8486367048604578218008) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 9150539933640156676168) (lf 125908377182403) (lf 125908377182403)) (node (lf 1908841) (lf 138001461477438) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 1409163) (lf 15570108486) (lf 11879456909)) (node (lf 94569476931722) (lf 125358554054740) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 1035953272982913110) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 8191075019440519381000) (lf 2007253) (lf 2007253))) (node (node (lf 118209782210711) (lf 475143) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 12214288438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531270608053633044) (lf 1130500272888872972) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3514795) (lf 9932685332) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 1035947770391609434) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956079) (lf 1116998268757737530) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195735) (lf 1130507970812559392) (lf 123710025195735) (lf 123710025195735)) (node (lf 3522871) (lf 101165807747104) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138823) (lf 3260743) (lf 855785095276511268) (lf 1138823)) (node (lf 53330676293663) (lf 15301927038) (lf 53330676293663) (lf 53330676293663)) (node (lf 175926222913568) (lf 1035947767908483130) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490593) (lf 1103509463061299236) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 147335631970314) (lf 123154362793995) (lf 111063023042630) (lf 147335631970314)) (node (lf 10847144912192639614982) (lf 119856968712216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630151028807) (lf 1008923977966157910) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735087) (lf 16443277380) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 12080021515) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 1035953273654001760) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7674701293364533772296) (lf 2039929) (lf 2039929))) (node (node (lf 88520954912905) (lf 12885426187) (lf 88520954912905) (lf 88520954912905)) (node (lf 7010591510958326464662) (lf 963882482657837110) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135254830145746) (lf 1130534358286712852) (lf 135254830145746) (lf 135254830145746)) (node (lf 3227925) (lf 1044936278686892054) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3359063) (lf 855775193363628070) (lf 2483134469)) (node (lf 12953329809) (lf 900814493675225112) (lf 12953329809) (lf 12953329809)) (node (lf 141300197630113) (lf 125358017347648) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130531060959739942) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187979) (lf 963853892201398296) (lf 107764890763326) (lf 1187979)) (node (lf 15637815463) (lf 1116991675178090548) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 126457528434790) (lf 57729259970569) (lf 57729259970569)) (node (lf 860209) (lf 16443326538) (lf 860209) (lf 860209))) (node (node (lf 12147925139) (lf 963870385144250422) (lf 12147925139) (lf 12147925139)) (node (lf 1369129474381430800) (lf 8265105214304626065460) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556881) (lf 1130480481410842632) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413))) (node (node (lf 10404369013426501148682) (lf 109960223506504) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115288703129) (lf 8265123229802647207990) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224362949183415074970) (lf 1130514567211335702) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3244321) (lf 8781695096670051434518) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1105927) (lf 3309923) (lf 130853024677926) (lf 1105927)) (node (lf 15235063971) (lf 100065759117336) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1035953271506518080) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1103489672657010736) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 109962706608200) (lf 1044942872669372484) (lf 1140957193)) (node (lf 1044931881714614408) (lf 11543756858) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1486237360290619402) (lf 1117018066141511764) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023651) (lf 1130534363252768862) (lf 2023651) (lf 2023651))) (node (node (lf 47830433718291) (lf 109960223064122) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 16442785800) (lf 14698586323) (lf 14698586323)) (node (lf 141303889002688) (lf 828744804740546580) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12684796045) (lf 116557293273172) (lf 12684796045) (lf 12684796045)) (node (lf 12953559221) (lf 1035927978309894198) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701911) (lf 1130517866014703642) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309867) (lf 8781587012478017601562) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 114361021104176) (lf 13490069641)) (node (lf 12148121765) (lf 7822320290746845429784) (lf 12148121765) (lf 12148121765)) (node (lf 125908377215173) (lf 963880279876485192) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835916005) (lf 2007224) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940553) (lf 819754097556504628) (lf 1071984262045827142) (lf 14026940553)) (node (lf 95119232770189) (lf 1035945573582946390) (lf 95119232770189) (lf 95119232770189)) (node (lf 936861435992506508) (lf 126458199326806) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 747672309632122888) (lf 8121147495) (lf 8121147495))) (node (node (lf 7896026205551489900678) (lf 136348502523962) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424645268) (lf 918839889314185270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653364932) (lf 137998105100300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3211529) (lf 84672461881366) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 119855828156506) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 125357747929146) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1008928926708973774) (lf 1130517866417356832) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211583) (lf 1044936279357980704) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p39494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc540748df31baa491c0c4810f247b1e5c8ac81669c270cc48e980af011e48e40368edb0e821cf4207841301b61054225839b039a1cec91e8e1324a244dc92981f90d763702929c6bb1bbd49469278de304023682927c1f903fa371a91ed23d1cb5493600384a6a47b48ec283800901d20adc15c86b91acd002618a833f23c61f8400480630ec648f46d6523b8112022c6e8520581e203a46ae40af8662023c91c806d1db61d0439e86e90dce0c0c91d80af081e104c20a83910736474c22580db039a075c0938e471b62396c6ea831b03f20224283808f0dce1b9403191e301e203a473e8d5300921474056915709f61192709cdd303f236ba6d3c8850f4102be198808f24723b6c0f782170426083c104924301160c6c0578e111b4e37346f48e1d01da146c90281891c260b046a440af9db60cc4047923924860c6c04582090426085c0f780af1be236bc736851b249649346a8520580c64812926c2c11cb5492e031803901ce0624922c07323c302f48f0877c815f3b6c198808f2472490c127831b011608241078213042e07bc06b8741060602bc92283910816105419f87e10ec648f63eb82ec815f023c39d80af01da03c491e8dff23ee37f2924c58f02d9491e6d88e8300c6146c05e5245811e1cec35d8db11cfa018c91e91f71cf5490e7228e470586490635c8e56a47f21943db523d8636022c39d8515160e0bb43ec87670f2602f40768dcb0b5a380a91dc7410662023c91c83031db60aa458d8697162d474e3a0873d018603d48e9523984c20be291bc653095548d690b87baa467109c918c391081548be1938347081d48b62cf817aa4570c4403280bd23c61e5420a876b08161f3c1c0829aa453479c913c4150702102a8fcd1f90f9547be39d91df23c63b4c8ec91eea44b07e40b35165867e459414d5223910a1f2a910c8870f65487e3a083070616024c196921aa43b0c2c90dc25b05f14866104873b0c1217fc06c8243081d44f639d84f709ea3aec7538ed300ce142c22784af242a3b7c29186050c12182c2c4913ca42f221440c52158a16019c0fe80bd0f221e543b1876b1062207429a85d90949484e05e92118f66483e4438792a41b0824193842d081d482e3dd822aa4131ba436e806b00da0e948eb5207841210a42075205821e02f43c887930f2a1d8c3b3876b0f761ecc3d2822b037a17640b45203841e4732900c11502f147ae07691eb00ca08a43dd87bf0ec61dac3c887cb0f0202f414e8079093e3aea8ffc7a710ca1f428fec16700e647ee3d091f9910a1df23cec8870f3947c604991f0a3ef13d42765153812a454a8fac7710fa547ce3e980bd0ee21e628f2c73b23c947c619682f4a3df44dc76f51ed872610a420551eb83de1cec0f881f31bce37248f4c09123c9479e129829aa3cb04740e451e3867e02f43f091e1910a1e428efc0f1067e1f843b18791017a142c75d51dd8c1608b28edc2cb0895476628b8ebaa3af033c0688412a3ab030c434c0c508251dd63ba8868a3a7112c20751d1a24a1c828e7c28722d5473639d912981220722206c6fd2251102e20680d50815472e19a86af01ae103a8bac5310cfa45d23fbc6f708f217442bf47798ef21fda8c9d1930ff1472637b873484c7098c13286f0a3070f8c2ea9182a38f1bcc3428730a38b15d48e1c83b0e4a1dde3bb88808ef71dec44551c182e60e928dfc0a30a0946f637e8754a3770db48dcc879236f22243f551b38df246ca3bdc77b10ee1c928dac70b0942164a8d9c35d06f146c610b840f01b2181a8d7c7150de61d6c1da8734a35b1b3c1b651ab8dfa1c928d4d1550065469e3bd8808a34b18442a88857107215d28d1c8590eee4686407841aa33f1c243aa519d844a106a8cdc41b0716466640487f3911a1fca8cbc837111221523f6c6f70aba174c0a485808ee71fb420d8773101946564459193911a1fa28c8c35306d9463e04084d8a1e71a5c25090f2a31b058c1c5487190e21b4241cc87d10711ebe3bb87ae908b2234422518b848618ba8c4c7730fea0e2a8c3c835107f223441f518590fa1fb28c1c23f014607a28c0c70f22ff058c2ca517d87c61d328bdc33d0442107a8bcc32b05e545de36f86d70eb21cc28bac72122e7183c2a6c87b10fa215a2a1c543018e1532324c6f50c9145c638483f5071145be2a88572a2db0064017848ea2d71be41de83df06ed45a665c86791969459e79b84b51e5d1ce63ac8738a2cb1f2c8b1c8850fc1458606180c70c09457e1f0874ca2bb01a407d819f0105456e40f915990ca1e9a8abc0cd01a600ca8aac25d04be1bc28a9c52309e1454629380daa29f1b7c37585a2a29b1d6c39c514b8e221cda8a4c5dd0c25451e2e68504a28b1bcc39c51438c3a450628f854aa27f04041a7513d894a14d440c88851061169e19486ac8b43169c37085a0a277188c310874ca273186c30c874c8c07356c2d68d6289d3025422d84e88bff180c06b85fea26f082c30e851f0c0944d603480ff0996020a274c4f30a3a13a2899c29104fa00ca898c6e70db244be2ea83e90e9944b62ea874ca25717343a6453b8a76150406d51298e46449e3a9912590ee448e446888aa2431c04392511f8e061c9288ec5610ac600ca88dc35907da0f5a86bd0d7218a197c821511984c20cac15851178bb215642d74cb18a6232c288ac4a10985) (ReplayFast.packedGroup 6 0x84c6d081ef019248346e582b3057a472c91c8dcd1a8a3b6c6e8923b0a360c6c92551a794de4bdc36a86e90dca1b7458d83470816103c109932926420e92537ca6f0daa1ba437286dd234e375c98b8347264648a41f8932907424c8615982bf26414ca636a86e5058e0b54990c64b1a6548a653791a71bae4c5c1a3932306821ba436e9229055e4c841d052298d4e48a46f35317a34e375c53786d50dd21b9436e8b1b07e20ff45718acd07620e8415982bf0c962c428d3ca6f0dd21b74057931705760ea48d39323068e4c9e58d932587fa2b32991d32307da0ff4634532397c20fc45c651a78dca1b5498b82c705aa192c05786e90dba0aec1d4932117ae29bc19c8359234e0f62990c6e50daa0b1c16a864b263e31828d3c419234e1fe298fc34716214c5e0578a6f0dd21b741d19317068e2c6c98f8acca62f1ba436e83a314de4c5c5c68c69263f0ff473b53178dd21b741d18a6f1cee0fc41f68be094df1ba436e8c3315b60d1c1a08bf514de4c84057931f07464c5a98fc6d50dca4c7a990c6d50dca375498fc2c705aa192c6154a6f881e083c537530d8d4e4bca537cdd5241a372c97b92b105a64b849868a6ea63b0fd45bb531b85660e8298cd1b906d54c5e5bb83f51ced4c561218446a6270bc43ed88750f9e4c4693a930f8ca61a92986cda103123512985c2130749499e97b820f24ce4aec72d53098e0e177c3aa530786aa0daa982ce8d0a2a3a5a97fc09125fd4c0e97b9301841e104a97fc2f705ea00b406a91cca5fb09b41e583bd1a7a2d8c1b592fb8fe2204c441911ea5f31fc440988830e4902be10680aea5ef0cd497ac32725394bce34b8edaa4cf083c05786e90dba0ce494e83352576104c93383a4a5e30d641fe83d8a5df0cd4974c5210d55222e446888b2379180e3018d448bd3141c29285210a4e17a48f180f11d9e3af42d68dde8bd306dc2f48de2a5b3149c355482fa5b20ce43a0873d253a0cd4417840b08260824225482fa3e24b649738339253a0cd490486e90dba0e041d28213081e1054057923b25da49ec97480dd016a038c07892ef0d56149429085271c6a377c7678ebd1d5a479c22a85ad0fa6213c41784dca5df35d4728808f0a42036a976c30f0622388a974c0af25d1383693d8e231c9a0a8414d865b049a395c1688e0ca5d30cfc3f288750f9e49ec91d92e905424bae32986a6a5d349ec6e786ab0a0e149c8f181fd1c754b9e19c929d066a1d0439e91cb089608242099267855e1a9a924c0631caa3934933820124914b9622a8012a397102c15791caa5c7145c71852e184260e4c20952df822e480a96cd2d925bb0cd495d92db81ae1aaa96bc06b04264b5a96cc33925394b5e1c98178a55b4ab46d081f11b4948ae049832d05f2092c91552d5806a026a969c2530cbe0a8a968c0bd259f49448f352cd90ea1f3a965c7bf259321d43c052ab80ca4aaa963c5191c614b1603180bd24aa05b295cc109021e4ae2961c0f101794b0644687f8a57f1aec35c8ed0a57b196432f8eb6a577103c1d88412a573480c6e7529584a64a5295bc0d708254ad639d809509da35fc27a8eaca56703b40748d46a52b4a548f3522998ca1d9e34b8c688ec7094c03282ed0fae1f643b187670fc21f34914833ea5630f241db840aa55f46e43914e0585b23812956c1f303f2372a8aec04b22b94aae01b8072a5530d548ddd1bb0e454a9e37486dd0412481c1d28412a54b38cc32f8ea8a4bf497c04e52a3910e1e22950ce3523ee35ca94fc38123cd4a7676d929b8d6a39aa94bc08b00ca4a5a928d2510f9d4a66121844aa52f094c93a92958f9a4a4e3b387d905d94a460f8928f817a026c946c791110a1e1a945c06b0e821cfc9448083033206540f352898e821cfc024804b03d547de28e91f6a49b145428c8ea88ee31f2c3e987630ee21df4410924c8ed71dac943c79501794a1635d8e50a50702f43c887950ec61dac3be881d249b493403b528190ea207293fc7d3109e208293ec6bb1c6949ee03280671c61381635c8e04a4f30a7493bc24b05f147b670191ed1d0549d6129829ca4e7197c73152718a3e35e4032873b23ee3994937c6090b12398c936c65f08aa12aa8fbc08f0e7647da923c4550b1e12aa921c6971a354796032829b23ce092c722832d05f135e628c8e62848f1154058c5ad09c102be04891e480133b6c19880af248600240f7840f08260ec472d841501620c6c0458d79067e1f843f187630ece1f5c3c48099000a0bb2004cedb248602bc90f91f1066201b49238209240e103c209839b1cb635e420a873b0012141c287851b11ee036c08182470c0a3b3a923c3310e821cf4936844b0816103c1c0839b042e083c72d808b1b621ae492382c51d0949b618d808b243e47c419882b507220b042058413082a085c109926d24de00246b78d6b1ae2492c69f526f9be238446a8924b1b5d002604580e3001149b628d926b8a323aca921c0af243e47c49218edaa4d31cec287851b1ca244dc72a52678212043c9018dd0a4cb043c91e526380e6000c0b3526181320cfc92fc78924bb221c3f1525b812a384e28e80da815f02bc15a80af0662023c91c8edb0e821cf470981ef042e084c10782090896102c1c082b71b62396c91d9246a47b48f405e525990ea1e9292bc58f1b6149563d2925190ea1e52923cd5300c6)) (q (ReplayFast.packedGroup 6 0x4cc61c98a6ea65f4cbc6f342fb84b60bea997c3d31cb14c8e0fd80892645205e43a8816a65b096c183532b8646388a411c80710454ca604782fd05e94c9e19486aaa6470ffc0dd8805109e1ee2946d28d01794c863c980bca63b0f4c908c0bd242206ea98bce4507a63972986c0931bc94c0e8b1841e85f7024c17d82f6a5ff4b2c11452fd8dca1b7433852f387a606ea973c06101be026403a92dda5921e2a95dc10f02cd4a5e1e982eaa52b15642ec85b0a4cf083c193840ea4a7022c1755239a39a045c0f647fb91121fea914c06101ce07cc114816724b21efa8f8c7df234f213c3c7516390f620326f2c26106560be26eec7df0026213c3b74dc59b8e1d3c6e44d9790ca1e5a6c8cdc51c0206246b04d6d8aa647123bbc77710752f162a6861094df109c205499f8dfa1c8a423c889108d21ee43e887a929b1e6405e4837a41a487a3ebc84310b6224a3b1c889106d17a60c2836c87df0d541b641c98e7629bc3b1894d07de02bc2f48e5d1b6a018c3eb8df703e6072406a80d704223a4c4cf8e4905f248e4018825b1c5613c470a83111d1a0234289924b1cee355c35582d91d2e1ae474a499f933e28c63558e96933f146c6b641c9815e17a46da87d71bee07cc0318e5d129a1d0439f873b039200b4017811703da267c7248a31178a3a5c6b685070a2a13c47464d6d861e022c07680bd0f2639dc35c88871d2a1f6416182ed04a638aa5e2cdf71b6a1cfc36e873d0dce1aac29085271d1e3a4c3158e8b0b5218342c78cf294633974724830f01b228c41998e2b261e4a5a518ce5d1d2e0cdc517ce770d720b0c74a499f815e36d40f9873b25fe0be417f80ab01b20c341978e1509da3a5c746808d0a2a492c73b86b91aae0b6474a47d7929a17a40578db500c6397439d820503920734016802f022e35ec6cb808701c600f404c87890f0e221c44287930fae267c17c80d9061a0cbc2788e971d1a1aec28a8e8f017a44dc1008e92933f35ec0438e5d1c920c3c1768253049e38ac70a82b51ced1a8617c8e488bd302bc3a0873d0bd21a844a789790886111c1de81cd06160a0c615899f16c62f841aa92fc933f30ac1fe8bd68d4325343a086e90dba0ea41d182ab24720ad41d883030d4117a64a687410dd21b7420a86a112f60ea41d182ab247237921f7c7631bae17a41f7897b882a4c8c98e8c3287df1d8c6eb85e9129e29bc6e983130e821cf44bc844307de374491d8a2f0606373c16682531a8a0bb407487d70ff3458c19f43ef8e7a1d0453787631bae17a44bc844708860f241de83ef01aa03446e9873f0daa1b9c195832f1b9e379c3fc8b63156a2f841c28da102f204544bd8d908ff31cec51845e987de29bc6e987631bae0c4c37486dd07020aac6e783a100ca0ec41d683b70bd20b9c1978de70ff2372c0fa841701da267c8f185191bb51fe66f38dd30e762f143fc8a3118d12f166f38dd30e7630cc518c74f1bc644dc92947f98e7e1b5437383f116c62ad41aa83dd0ff222343f4836d025225ee098858119cd1a8656d8b1b07e22b8a2f4c0651ba248ec94a43ef8ec6375c53787410e7a25ec6e783ef0bd2110c22383b10d4125ee6eb894d0e821cf491c8a2f12f62b6c58d83f115c60ec4221497b8e8225ea517cdd70e82253c4bdc303056a37524bcd32317e9253e9938ada8bd329bc4a687630e821cf414a83ef082a110c22383b1079217a24a6c7410126023c18388f68d431cec103820b047236846f1838517c22f142ee8bce8bd301945378dd30ec6375c189873b0d4225e44a68be1129e2f148e587cb110a1f8419f80dd01e2036c6ef85e9226e379c3a78de292f31a8453787631bae1d041fe8385163628bc6d08179005a0be418182831a651a8653787631bae1d0456d897916ee0e146d08179005a0be4181828318550fbe6e78a6f1ba61d8c6eb83130e820fbc6198adb12fa25ec5fa83f523961f3c43a87db05de374417c825b061602ac60543ef8d42372c6ee8763234e01ac6e78a6f1ba6375c37486dd26460e841db83ef01ba03a407880e3049235146ef8d6d2516023c29d43efa6460e04032831323e20fc41f78a3323961f4c4278799245228c405e52298a0e036c35581031bce143c6ef51cb80ca472a8f8c06513420cfc3f288750f9e472e8f3829b24ee3742350c7631b9e01945378dd31bae0c4c0fa841701da2fd44cf8c69067e478c1fe87e50a0e21d43e782a10d561a846f34ddd8ec6469c6ee82071b95469e6e78dd70dd21b746d083a9070a4c8c5bb4ddd83de373c0328a6f1ba61d8c6eb83130e761ba436e841701da2fd44cf8c5518d24c8c8f183a90bce08546f1476394de4bdc94e876325b6103a3b1ca6f24ce374c8d38dcf06220194417921f011e4a7497b87410e7a105496e920923a6112c104841301b60e0429285211bba377c04680f10ec60cfc6e887e505f221d412587cf0535469e417921f011e4bdc3a0923925ce379615a830294df1ba436e8a6f25ee469c6e680af2606083c95d840f074a0d1c15786a725e62c5a6e6ca6f1b9a102c2138dd49b9b469c53792f70daa1b7439e8dcd068e109c8f88dd123960afc15787331bca2c5c33c8b18a397373c18b92970ca64c326e6ca6f241a372c97b86d50dd21b9436e840f042636846e683a525620b1c16982d51a8a192c0c48aaa9b9b4bdc20782171bc6) (q (ReplayFast.packedGroup 6 0x36dc01d84b3094e206c40e888710ea1d943ca8013017a043407380df1b1e36940eb8d6a847308dc10a82171b6a1ba436e83a912f608dc10a8dab0802085c6da831d01ae03540308239053a194c3578dc90f1f197c6dd440181aa0324125825305f236b211cc237042a085c6da820b0dd21b741d487410e7a08e422389788473085411b93431b4202246d582171b6a0c743e9884f0f9e21d43ed878f047236b41fdc253252d08e69a182151b4202241058da501ce035499492d51ad508de37486dd02b60fec11b8a3117920fac1c283a917f236448f5838507d6056c9a1821916ca043c1c2831d01ae03540648061170a0f4c11c82a10536194c12586af05f239643a78233172108e60f7873b0fa61f3c42788750f5220040b684010bbe17943c08239177d47be28c8dfa96cb0fac9a182191d0639b421c91fd16c936461fd823714622f241c2815b0dd21b741f583a917f20184074934b1b2247ac8f78edea3d70e148f58bf8a3df022418e91ef1caa4d261e98b76a3df07bc06b80d501921cec17c803109e2478c28a8ec29b23018418e838501d24d2c5fc808903de36448f7874f0a364d229a3d34701792fe618e934303de035c06a80c917f2472c3e78875100210043a786ab1bcd2e1639d8b8516dd2f265e48e908ecf0c7c03080e9017a1e5443a87cf0ece0a729a5c0d701aa1aaa5e4c0d502b60fec9a192a71b964ddc06b80d51be6109c94d934a94630fec0ad934301aa2f249ad8a311bae4a9c6e5535b8416085c6fb4a3181aa056c1fd8bc926b6105411b80d726ee28c4350810f00c24dec14e87d3109e20849be8e8d0b5a4de29bec0d701921cec2788e8b089a163c28b84aaa6f7035c06a86530d5e3a5c32f8e8aa6f302240f787b9037921be444886f0da128c618f8a30a6ef08dc1fd815b01ae0354953840b0702364418f934a9b2301840ad81ef00de36429adce93254e380a5e4c23707f6056c9a186e90dba0fac1d48bc917f247ac76a52b984b60c2a8fec089063a0354064806107a6395417c93290496361c14d80df006a469e04c91a70fa547ae1c2831d02b607bc030806f041636466c892bb0f4e21943e891fc97f3378c1058dca97930e141f5815b2686175c10c8bc90dba1b9c5c283f1046a2f4c2ec85a317792e162eb815b0dba1b9c5bd85e50b462db211bc3fb02b64d0c06b80d501921cec37486dd0dce373c6f692a704160ea47158e3b046e1e842d68e3309e238c42d480310b1e0be471183d316da0fd460c47a18e762f241f683f5184508de06a80d7046e47aa3c0c73b170a315c1fe8bec846f0fec6f6820b1c7603540ad92a71c561ba436e83a92686373c373874f0f02388c1e98b7b17f208dc53881630b5230623c0c3fb1bda082c71d80d502b64a9c715874f06424b8c9a18dcf011207bc06b80c900c21cec17c803109e238cc2d68c571c5210e471380e923c50fee9ad83fb0f021e8495c838114de38a295cd35b07f61e0495c9229831248a28f5c6ab1c851e8606b80d50d564a723c0c2170312039c03087a126ee1efc3e0887510ca1e043d287cf0f2e01cc0c481ef00c2000c0b4818923d639b42c78e62a3d7001400080e703de035c06a8061062202f414e86990d5647aa9bbc18901ce07bc11453758f7e08a23d0c7a1070229bc740536380c24d8a1fdd35b03124d0c1fd937726ea375a9bbc1ef07f64ddc0c480e7063a1e129bbc3fb26864d6c0c48dcf26eb043c914536d87a60ffa1fdc21b02b64d0c10c935b26da0fec7155373a5921f921fdd3731ae64d0c6e7935b0312039c0f780d500c208a49b887c107f60f4c4328e230fce4ca419f8e26a6e74d0c6e7808926b6062407381ef04521f04432878d25a94dc608780890f7a06ea9b6c21b2686062407381ef01aa01843a0873f0e7a0e146eb8e770112043c0f4936d0452111c3df87c1265221d44328e490f021e943cb831702d202f49b88075093a3a2a9b8c039058e38529adc41526b64db471c536f8c5e17fa350c0d50192092c12986a0a6db0e0420583851d214dae073936980c201e23dec73b0f6a1ecc43a88870f4a1ef40b4936784564d962c4860b0bfd4d8e01c8072a6c3062407383110f094d7e32986aea6bb396417d8e20a6b74d6c3d0c7410e7e086c9a181e900c206240f7935d25761e84442877d0f4e21943e8818901ce07bc06b80d500c21e140398311062e0c7c002803924360a7c99486530d5e39629aec18901ce4d0c0f780d50f0a0c4418b8dd3265237429adc7410e7e086c9a181e90312039c0ad81ef01ae0324030873b1b9e022408792bb0f421e9444288750efa1ed40de935b1c6613b48fb84f71c6238d471684b7007601d29adc6e90dba16b471d8217075225ec7155359813235ca9abc035251d4d5618c830f1cb94d4e1908e58a46f035c06a80cf01921cec74684f11d1600c4226858f246e0ac29a8c58f18314d3e25984a6a4c7035c06a86690d5d47f606a80c923ce0a6c93b8dee8f0b01843c2884f0fa60a6c006800523f91e1603087850f52498a9a6c51b23b1494692882a0a6971aac7034bc98e762f241f88b6ea69302f420093478f2e4d164328802a68706cc0e453418d56372299fd3291ad54cf628b8dbaa677144c05e5339864e4c0299bd2590f694cd64bd8bf4a41f004c05e920f0ec94cce42787dea437384472280932435) (ReplayFast.packedGroup 6 0x3a5c724831b017a035c064873b26a713c49a0845b1d114cf618d8dad1caa37462c78cea81634a0c9a59343046e4c3491d81ef00c2376405e87930f2a1e5c443887510ca1ecc3ec881d109602c40e48dd1040e082c99e81bb26a64de600682eaa67b082c1038237261a4d0c06b80c900c21cec99783d3267a39446d68e551c9e12dc2c784f1089a12926e2d23b0e764de461181c1021e37129bcd32f07a636b472a874f0b1e17d29bbc0bd26e31e44442877d00ed4d4e37386dd0b5239646d68de71ca937469a980b1268608dc986923b250607bc030934b1bb202f43ca88750f4a1e4444288310f7639446f784b71ba2395430685349afb01840c4816881634d0c11b930d24764a0c0f780612696376405e879710ca212c3ca88750f4a1e4c443882d0f2222143dd8d7d03924dc472c8e4f08aa4cf46f78dd1016239529b8c1c926a70f4c11b87f926a612e415d82bf1d094d4e9a18237261a48ec94181ef00c24d2c6ec80bd0f26221c3d98791110a1df403b800303754d4637385d70dba16a439d8c23183216b49a7c58f1b7d37469a18237261a37440f78061042a36b40c492bb26e20fb4114533d83de081c1058dad1caa163c3a785ad0be9376618c93529afb4a0c9a59343046e4c3491d81ef01ae0324030873b09da13cc8fb8d7d1cb2392c1909341017935f6941934b268608dc986923b03de018418c80bd267a4d047538dd91afa1d3c1e98035269e4a441038df8a69f175c36e86e70b524d446db53418f2222143be8061267d4cf69a18237261a48ec94181ef00c20c6405e8791110a1df499e820b1d464cfe01d84b300ed4cf69a192938e821cfc0f45283a696146476d526b83124dc2934c4f11c9d498e9ad8e930412380a8add2331d05374e9198db08ff308dc9a181ef01ae035403087f91ba649a472e82090426085c0048df11b5e39b435792630312043c3298e711cc612e428b858f02d2456c25452698ff2035c06a92691af21aac73a5269846e4c343fc8e4506324d0c6e983d3247607bc030926aa46f0c641e991d980220bc26f3c58f0e9e30623fcc0d701aa1aac3fc4a2f80c24a0a3fccde7046e4c340048bf9145e47649499343046e4c3491d800917f207bc03080bd1bce1fe28ecd343046e4c3491d81ef00c2381c1058edf23b2478a3fcc7f90f21379e11b930d00122fe45179343247607bc06b80c900c21cec91b92691bce381c99782070416372476f810f23b202f43c98795110e21d43d9881d038216b476484f11d76113422d858f094a12cc753526980c24d0c11b8a2f00124c345fc9269246d4a4e8f7851b252549a691d81ef039225ec1c0933d1bde49a4103820b1b5a395408792c50b1e393299ec1ef07a630cc3a782ef0fb2221c3c980bd23de4a4e28c820b1d6549ae05e8793110e1f641775237a61a48ec0f7935b1bee375c7248e93040e08e46da80bd021e1e4c44387d9105a48dc2d684e100220bb291bc1ef047202f43ca8875103a48dc1c08e8b249b163c9624a2f846e035c06a86ab0012493420b8a2f1d2d493611b80d701aa1aac004873d0e82086c223930d17f24d0c935924d265e2fd2926d343046e4c3491d81ef00c24932935d343046e4c3491d81ef00c23a5c926d1e30d3a31a290dc189257547f69268ebb0a223b228f5ce93042a36d26c8c7910179363e8fb8e8c95a3105c1e98ad097f34d541898e48846f035c06a86ab046d1e3e1298b648ecf0f4c60d42398a2e3a2a11bc237042608e4350c6a1063e0c8471546a19c860c7474b42399db61e3c11b821304724d0c3508e3b1d26378c3b38e5507a649ac3b38e5504a64d0c6f1808903de2efe0308a31817a26a63c988870fb20bc23b3d3431bc602240f780d701aa0324030873b05f200c412584f11d8614545b2865f1d651a863c78237040e084c0f780610e821cec39e851b17f2111c51889a9011202f43ca8875103a2efc3508ded1c5638cc713874f1b1d1a863b3873d0e82084c103844701aa032439d824b049a1a8417c921b0e9e37bc7278d8f882e16b462b47678a3607bc0308089017a1e5443a87cf0e7a1d041098207088e2d9414d865f07023a2c3a78d8f0ece37f42d687a09b1f1d3c3b384171b1e1e823b3c0890a361cec62b87671b1f16b473249a98e7a1d0411b8213040e111c28d934303de03540648dcf1bae372c6e98dd10e9e105c17c89a904961d9a518c73d0e8208dc109820717f2111c28d934303de022c5188dcf1bae372c6e98253082e1d9a5fcc1c9146208dc1038e53268603543a0873f265207a25e4c73b1c92393c3a785ad1a312efe06b80d50192018439d84f10062113422d82f91c96388c5c28e4c9463146c3c781ef00c2022405e8793110e1f6411b821314612e1632f934e946302245188e2b0d420bb2518c74f07a630ca200c73b080237da3c7c237040e084c11c934301aa1cec07380e901be03ac6e58df71c0637c46b78dff265247dc6f784019bfa0f4c2d68c20846f08e411b934303de03540308da11b56371c0448401267a28c46d6934b1b920c7c3c78b6501d2037c99f8dae96cb47cc14e4a31846e035c06a9341046e36ac18b82391b8e4cf420093431b4202240f780d500c21cec5188dbf0b5a346c3a78db5254e369407380bd25261e4a518c4012686368404481ef01ae0324030873b09e236ec226845b0cbe)))) (q (q (ReplayFast.packedGroup 6 0x16b40fe81b9011201843de8ebd021e03ac2869210847316b40fe80890e7608e46f380950a4a00942784e19a5d201ac0dc8de706324dc404485ad1d7a03ac0fe80610a1a02f43ca8875103a1e4c44387b30f2222143be806b01623aa425b81bb0212003c00184a500ea37e62c4818302f5379e2d681fd011208e499e8e4d1bf2379a11ccebd0a1a33bc75441b9836e06e48e982391c320cd49728e929c33371c05892e51d26104c2078381082a48a470192071d0508e60db808900c249a470c852b26f60c3419a8d8f0472037c9ab528d804a036a70cd26901121cfc39d928d012a149427684f1089a116c282809726f60c3419a8d8f1c323a2a9bdd371251b49a42d691d3037202c43de8e8d066a104c2078381082a48a46fe92071cf549a62d6873b07a64a34011801f004a034406982f924d1474e0dc81b723a64b94749833526f34b8474152d19d9e022428493791caa0c5c96853799d9e1424044809305ea48ac1a38e6ca5cb02241e98e5501263794197933d05f238ec761824b04b60c7470e803925ca4ba476752e580c203ac28480bd0f26221c3b292e51d65474e035928d23a63a2c19a9378a3a701ac94685ad037206dc04480610e76145c8e9937b0a5614849778d8f1d1a037c01a809509e2113404d878b0f1221d444387690f26004c17480bca6f716b4035928d0e7e1cec9ad80950a4a13b4278844d08b6141404b9379061a0cd490a8d8ea6f316b49ad93718a4a1aaa9adce8d066a4d6a8e9d1d30a424a0c7249367866a1aaa8e9c06b01621cfc39d9367012a1494276933d09e2392422d833525c2141406d80f723a54d9e7278e8d065a4d6e9708e7aa51b16b41e9928d1c9a3aa499ec093065e0be4018873b0a4a13c2948c65316c94a361e985ad036e022405880610a2e379c6fc852b020614849418e4f08a2025406f803501b6026c186928c9bf3145c2d6808901621cfc39d8cef012a149427684f10062113422d85051bf203d490a80db065e3942677c0611c9e3af40498de5065e03ac6774de78a2e02240308de70a5614849418def08a2039c01a929125e70c3435552838a4249ae19786aa9bcf145c2d6808901621cfc39d8de7012a149427684f10062113422d8505012e37e490a8451065e0be290ac0891c3303ac25b92149bf30c3418980db05f203dc7224de780c237f47278ebd01ce024c6f2832f19df0be425b8e3304b60c7470c8237817a00e49b840b1839202c439d8237184110063558eda846f08dc200820907a63a4211bc23701674c3472940b18162037c07580d701664ad4760840104160bc62d68ed4816710041058209040e08dc986873b269602cc178879b19dd369676f858f1b9133be37386dd0b521cec7498dd11b690bc637386dd0b521cec7248dad1caa39642c7874f19dd02ce9a586e70802082c36e82070b52082405880eb01be03a411b930d08a236946c783d31bce0bc42d680b31cd9379e6ee8de71bd3361c8fb8ece9bbb362c8fb8ed285e33b24761874f26a102ce11b930d0162037c0758401041611441048d8f07a6081c6d2810f01664d0c91d84550b5a0bc41598e1c9b1f3a4c7478d7b0b5a363a6d2c7bd1ad647dc6e044519caa35d472885ad23ee393a200c0b101d2039c11b8df1080248cc6f944018162039c06f8d6f01d637fc8fb8dfd046e4c346f78df708020f4c2288df909f6302a200c0b101ce037c6b780eb1bfe47dc11b930d1bde03a46f880b3268648ec6fb840107a6380c10a8da5021e0bc41598de885e3018401c824f1bba0bc2058c0b10391498e3a78d1a9d2f0f4c0e0479b87a63082123d30d1c8d08663cd80bc816302c49a18237261a48ec0f78061043208241058e8b1d2e39341239227817a1e4c44387d91ba547ae3a78c329ba70f4c17747bd9b8e16b46df42198432085410b80b1268608dc986923b03de01846fd8dbb1ba6043c0c487bc9d2f3a5c18c8e8a9d2f4c347264dd39b763934745810f25e536de43a87688ff3376474b42199b6e1fe411b9343043248cc0588e789b6f08dc0588247261a39349a1923b03de01841098e8b07a60c6405e8793110e1ecc3ec93790375091e06b80d50d564d3475940b183921cec8f58dd3184247ac6e98247016207bc0308db7042e4d6c9358db49b6f47ac123928326964d0c11b930d247607bc0308edb1b6e02f418d9227021e36b26dbcdb723d7091c058873b0dba1b9c10d82090416498c9bd8db50b52163c74685ad19d5374e12380b125064d2c9a18237261a48ec0f7806123d6374c05e93670e761b7437385a9267a3b6a6e9c24701621fe49a18237261a48ec0f78793110e1ecc0de810f1ba636d28f5c24701624a0c9a59343046e4c3491d81ef00c206e48f580bd244e4d9e10b8e979c920c6c74b5227846e4c340f780d70192018439d8edb063637bc6d68e550b1e16b46be8e4f0f4e13c4432844d08b6207c25284b31c9547ae05881ef0e761e443ca888510ea1eec3d28db70bae085c9ad91eb03124d9c6be4db78f2a21d43d28791110a1eec12387f9046e4d0c0f78061043248cc6f98db7031208a491392ba9b6f091c06b80c90e76371c2d68dbf09e24d0422d8db6848f02c4941934b268608dc986923b03de01840ad821323d6392474b831b017a1e4c443882d26f6091c746537ba68608dc986923b250607bc03080b12696) (q (ReplayFast.packedGroup 6 0x1b406e80db0a3a3ab40748e67177f195c5c2c2bf1da1219e37286dd18620afc335476b86321dac401d1eb269a0c6403080bd0f2222143c38e7510061b0c74382c31dc5200e96a8ddc8ed747ac0589215269a018405e879710ca200c3c8888510621df40368ebb1da61dac25b84030702219c32982b104b2388401c807690cf12dc517422d813e1e3c0da822d10ce2e1407480df01d6363c1939356970b06d43c7809f045a219c04a873b01b213c422d844d061a4d340fe808900c202f43ca8875103a4bd40da8edb00c23a2c7158b851d11219e04a873b01b213c422d844d061a1b74372867505ce4d340fe808900c20fac1e9833710ce02f406f80eb256a37743a78c310cbe4a82433d1eb0f2a21d440e86dd0dca19d49a680611c863aec75391d309661794252422d8f1e02c45df822d01ce03a406f80eb1b1e4d5c351d215241a37fa116c1b5253a06d49a6808903fa027c5df8edb0636018405e879510ea1f3c3c8888510621e3c05892150d4649a404481fd0636018405e822d10cd49a6058876b1d16376620784271cf11a8e9348eac845b1e4444287bb01621a8c745822d241a18346fd4867816238ac6ec840e8d471e6442788670636197c3515215812a1cec90a5269863602c40308e351d1e094c32f841307020a8a116ce8b081e483420a822d1bf52efe0da878f013e07f404483d323d62efc06f80eb1bb92efe721825306324d345df52158a3a041494684f08ed712dc3b551d39862196c77182d51d0d1dae2ee8534813f06d4058809f0ed64c3472483310826103c0048381073610549068d399b5a37bc08792288ed706d404f8edb0f1e02549a681fd01121cec3b58d3901b20c34196832309e23a2c7158e5d08b6197c07491d31d1134e63b581b51db61e3c05893791a721a8418a831f081e389c6ecc4271c5134e639d809505f200c427784f10a3a0bd49a681fd01124dc23b5c09f0f1e06d49a681fd0112018472c8e231c920c7c6ec93790ed634e26ecc1b51cb2388c18f8e4d0f1e025439d80d909e2113422d921524d134e63d280b108260e049248dad25c2391a04fc78f012a06d49a681fd0112018439d8dd901b20c34278845b013e4c341928e4d1c96391401d84b301d24dda04fc78f012a1cec6ec80d909e200c41868d3906460bdc04f937d81d203ac9abd31323ee399a04fc1b50e761e3c04a84f108b613b49a681fd0112018405e8791110a1df499f935723ee022403080bd0f2222143c3809f0d6a35da9abc73f268302ac282533f80c23aec99f8ea69a7306d469c8e589bb31e3c0da934d03fa0224030873b26f24d5c9868e4d1bb202f49bd84e92682392a9bdd30d1ca24d3404481fd00c2376405e8799109e219c72c874f0d46195c72b82bf0d7639129bcc0950162037407480df01d6114417c802301b6147473393291b054d5e0da83eb0d421cec3c78095269a07f40448061017a1e44442878726ae34e417a82f9006213c4277851d26e3018405e8791110a1e1c04f80ab1b0635cc6bf84b726b7197c5174d398e9e06d436e86e50cea3934711865f1a714d5e04a808901621cec72c82f90062096c2778e21227a00e404e8d8a8f1f16b476042399d921b9436e8675254a30c20dcc06123cd06d604480610e7606e411c81b5012a149499e84f11d66395422d8ea3007612cc3c78ecf23ee361c06f9371061a0ccc71d825326a30bac03b92c90fb51e3e044806101d6142c355830d066a3a4c0fd9376836b08e40dc808900c206d42909351061a0ccc1978e3b0f1e39526f3c0611bcd4d4697481b584723b0c04480611d9e03ac28481b501b20c341998335065e38ec7498e5504a607ec6f341b5836a1aaa3d3c50900c211543d352e580c21e9e25b84a6836b08e47618ecf019a3acc22a84b725ca3a4c0da8e550f4e4de49274e19a3ce4bac3b847a78162104c25b82391d86115428480610f4e3862968c4271d051e9e1c08ec30a1203ac0448061103a207c43a88650f2a1e9c05e830f062e39b471d920d0736380c90d87bc836b02c42098381081e3b3c075808900c2379417c8e3b0496096c70e803900ee1df44428761002606d496852e584723acc25b8455019a1424075808900c207ec60a8e55063202f43ca8875103a386697584a6982b01846f282f91c76096c18e82371c3908e611c852b182a0cbc1998329061a036406585ad03fa06e4044873b1c3213b48fb84f309e21134934931300c21a9432992e50f1e38c2972c0610a2e1dac972531381d2037c6bb52e580c220743e784a7096649d4716526983fa022403084511c9a392c06f80350a2e49a270cc32f06660c3406c80611c9e38cc3c7c253262508e660a8335061a036406585ad0e7608e47458e8d1d1e13c42269214847330541998329061a036406585ad03fa022439d82391c3213c4226845b261e1e3a934c4b326ed1e3e0fe80890f1e399c7568e9d01d2145c8e9c4b3145d1e3e0fe808900c203ac28692150f1e38c270cc0611d7a38cc075850d04a6379e9878b64982b4ba435581b91bce38642d681fd011202c439f86dd0e7a1b9c28385251d523a349ad8ebd082616a43de935101d60e04087858f0bba4b1460a830f0c5648347324e198b5a07f435580890162033428385251d1a3af4727840f01d6379417a8e3324560d1c7324de7a5d24dc411c83191c32) (ReplayFast.packedGroup 6 0x385c747840f084e39f274ec6bb1cb938b661786971865385e04f85270d663b6a517d2851c8920ce39f80970a02302a3c4c03508aa026c3c5878910ea221c40e88331ae102d604f873b145e039c07580b51c2d360e1c28b769adf147c75640b5813e28bc07380df01d635bc04780e91ba6362c1e980dd016202d4716806d064a036a05ac09f0a4602d26b7c73b1b0644dc6b74e2d8e761b9436e93270cea366c89b8e071b1e37b26cdcd9b1da5374e39d8df1226e399a6c5c73b177e44dc6f788031add2efe6c188031ca12e1672c88031b1502d651780eb01be03a405a809f00c2147c2938ddd1d7a399c6c18455100639441e98d9b05de221c40d8b85177e129a5c2c0e901d6399c25c8b849b371b9436e8dd31c6928be04f80b10e7628bc18c83d326ae148c30292271b3638b49ac933f1d37143c93c8eba9c5b025439d809f0a4613c422d8e9b011206cc3a0873f1c6238b4129803b00c212f49a84e2da56a3ab404b8e2c9b37489c04f93570a4628bc18c85190a1644f493c87cb812a1cec29184f108b6113401780250f9647dc89b87410e7e06cc0f447cb8632022405880611c6a3a74129803b096601dc3be88850ec21f2c00991e7021a043c1c08d9b1b8205e40cb8e7ca27b025439d809f0a4602c4276808903661d0439f913d1c5a3b4a9acc0950e7613c422d802509da0c9490a80db01ee451a750c4b31d414d5e760809f145e489c97a83d30a12141c99f932723f94cfe1f587410e761cf47568e63226e37ec2239329882e2fd297ac5111d814b7619286aaa523018494841b583f602240da5227945e0c6404481fb00c2489a968c793110e0bbe3ec82eea4bf0184003807685df0f4c18c808905dd3a9e29392789bbb147c2938ed29ae3018439d84b7094a4d9429a4a2f83f6027c044873b145e025429184f10062116c6b892a1267a0be41918ddd1d76398c74d850f00764ad492f92f49bbb14642858ea71bba4cfc01d92dd01394a8639d81b30e821cfc726850b1ca249a68fb8e2da26e07a26b8c73b0162148c3048589012a13c422d844d00620fac0308e531bca4cf417c86a1064602f43c88795110a21d43be881d267e4ca403084a5095612cc32f8e2c945f027c93491fd01664a8419081fb013e4b446b88a2f013e07ec044832100c202f4994c791110a1f8473192f586421cec19f84170d76385e6fd91371d5928be0498321011207ec03080bd0f2a21d43e7881d0f2222143be80b11c2e38cc952829d0542092c008800507020e1417c84ab00e636fc0688589145d385e0448e3908aa024c03080bd0f2a21d440e80b10e76197c25585890c12036417c824b16c935c6049808900c202f419182fb10060be41258d710f2222143c380891c2e35fc01c80989ae3022403080bd0f2222143c38d7100724d64970c0611d4535c63c888850f0e022496a8d70a5a30c8404481fb00c202f43ca8875103a393c7118e4d0162018439d84550cbe12ac3d385891ca2147c30452a1813e49a476d528d8f2a21d43e78791110a1df472c80931bca390c1f586a1016201849ae8323049a4d8c17c829b0306008c0168381070a05e46e4527986661aaa934c52724d6394a8f6c3850f0947ae8ec8ea91c9a14249418eaca3b314442858e4f25063af28e9c313063a389a6f4c0611c623934049832f24f11dae727928319dd1a8e2939326836b043c1c292c4813f06d404f86a31d661dac6f4822d1d26219c92781f123d9219e76f88670636146404480611da3094c751c65f16c908b66f4808903f60f4c1164de981be03ac6f4422d9dbe0c6c759851900c202f43c888850f0e3a8c73686bb1d9e47dc1164ea39d463b7c75985190636018405e8791110a1df43ca8875103a1f3c7688793110e1f640588325242a3b3c8e992e50cae0afc76e51d386364762768cedf06363acc28c80b100c21b9436e8e3b0cea094c32f82a312e6129c2548381070a001c2c48dc700ea28be0c1817e8ed706d404f8edf0d463acc28c8095011239546f28e3b063e197c768876b1d2607ec5174ed1813e395435180e926f20c8c7364a2f9d4628bc7594ea38e763acc25984b71d4613a476746a3836a027c76f86e50dba1a8c07380e901be380c7368d87241a3a4c4018e5507a63acc768866b1dba456e32b8c2e9da30b547414e899c763b7c37286dd1d66374e33a8d8f8cbe30ba401c32326511a8e04f8ec30d46200c74948679c76456c0044803836a027c94e878f81620c9c968840e8ed702240588061012637941968e3b05f2104c207831f04960e0420a829b0fa61f2c42788850f321f8405e833f03e239b49068e028d4706d404f8edf0a2a022403081fb064202f43c988870fb21a8c9868dd31ca91a8e0da809f1dbe145404481fb00c20c8405e8793110e1f6471d86a307f63952351c09f036a3b7c28a808903f6018419080bd0d461ad473646a38f2222143c3809f01120c8c994822da5aa361a04fc1b501621e3c04f822d0ed6200c07380df01d6363c19886a30011200e04f81b50f1e08b43b58edb06364d340fe808900c202f43c888850f0e200c0048e5d0d764b546c74803836a027c3c7822d0ed63b6c0588325242a1acc74792331cf91dae0fe808907a61dac192937d0ed60c94401476b80da0254058876b01ba03a406f80eb01b6377428e874f1cce219c07580b1012a))) (q (ReplayFast.packedGroup 6 0x149c758878f24a33a2c89ec79b1c993ac60fd81fd1d251e3e04480611d6202f43c7913d063239da89ec44d261a1e3c7234eb18a4a113419287a7a5d613b23c7c2bb089913b63ca8875103a1e4c44387b30f4e4b9405a8e8c889b02c422684ed0a0e1e3c99383271db61464756921523f91e3e283852b0a164e1c9bf44ed889a027c276878f064e02c4207842724121cec73e8dd9820a27e406d478f89da1134058852b270e1e3a276c4ed089a0c9c0588dd88f1f3b34295920d0e7e1cf43158eb10f1d3b360588327081e109c9068df29d63027c39d860d1a1113b622680b1064e103c213920d09da07c46f944ed89da113476d83270162103c2138e2901621134193841307020224030831f0cbe364a276c0b1089a0c9c20784270a4213b473e4d93a4a202f2276c44d064e02c420784271cf2113429283270162103c21392eb1cf611543d3809f0112364a226c4ed013e11349938ea189e23a2a6b8c73b13f113c676d8e2b0e761b9436e92e0889b11342768e8f1c56027c39d86e50dba14849be8e8a89db113404f8d710a0e13c499384ed1b8b1cec0d987410e7e47f49348eac89db1cec28380b10c0a027c0d9851923fa3b4c04a84ed242a13a429e83231d424cbc5fe44f19b8a4d3476f851909e1371628393269ae335c42268dc503f6022403093270d4202f43ca8875103a3b6c89e8eb09b8b027c39d86e50dba147c2938ddd1ade4b8471a4d71889a027c058873b1ae24c9c6e28e3b1c6a390c3a78105184627fc50080db07a64caa6e2c1fb011201846b893270d4202f404f873b0dca1b7433a84f1253637126b8cd710d4214d437286dd0cea38e40fd808900c202f43ca88750f9e0364066809f0e763b3432f8c1f1a320f4c1fe874f1caa49dc1514ecd83f602240308dc5017935c622685211d9911362268e9089bf221c416444d889a141c285850f264e3aea226c44d09be4c9c3508d709bf3024c19180da9ae31cec05886090b124c9c04481fb00c202f43ca8875103a13847584831812a13b2270c061096e385a26fc1fb089a022403085270a461a8405e87910f2a221443a8831103a137c7188e3308aa35c226fc08903f6018405e8793110e20b4291809f09c212dc26f8ea889c302240fd8061017a1e4c443882d0f2222143be86dd0a4e1b9433a852301a6027c2708ea924be1372270c08903f6018405e879510ea20743c988870f661e44442877d013e02c439d84e107a6070460f8109001e000c087865f094a01d46fc8dc889c302240fd8061017a4d6c946444d889a1384745537f8a1a3aca270c4e1089a027c99384f0a46f018405e8791110a1df403b800516c913862268e8b089a027c03084e10a6937163c988870f6607ec04f8089251a35fe1e981be8a6b027c278c73b1d66498c75d44e183f6141c04485251d5238c418e80bd0f221e4c44288870f0e1f6441684dd000e48dc7268803013a35fa226c09f0e761b9436e8535264e19d42268e2b25363b6a226c535264e1a8425b850b013e02240d980b100c21cec37486dd03f602f43c987950f2e221c43a88650f6620744258e170b12113408084e1012a13c4012802f01b60c8c6e2818102f6066c1d044e18f2a21d440e8793110e20b436e86e50cea142c04f808926fe4b942708eda9ae7388c4018d72a6ff1cec22a84a31d863b243a78d18889b142c993879510ea20743c98887105a1ecc0fd809f0e761d9c9bf809509e2113492192e4a6ff142c04f808926fe4b94270c4e125491d9e295873d0e7e18ac04f873b1dbe381c946860d0ecd4dfe04f808926fd385e25284a9089a115499f92a51d9114d604f873b0dca1b7429a8e2b1c2e4df676d92e18cea4a6e32f8d169c2f0364285809f0112149474684551b2636ae97587a69b27206c443882d09b930566bd88031c9114d625b850b011202c403081fb25361a8405e87910f261e54442888710ea1df441887b3103a4e142c48c151b5614d40c1819300ea001c01b92e51b3e197c6c94535a6fa182c29a4dab81a6027c0d980b10e821cfc37486dd1c2e06040bd83a1032e079a60ac08903f6018405e879710ca212c3c988870f660364066809f036637146d28c1505f2163c12592e11b554e163ca8875103a1e4c44387b303f612dc285809f01120184252937f801e06f294dc1fb0a160224030929b017a0c7471c537d818e034c37486dd02fe092421c83a0a537149406c850b0f261e5444388750f66207405a92eb25c9385e0fd8089021206f205ac1fb013e0224007845503820f4c3b5409fa6fa4a6c9c2937f013e02c470b80b503661d0439f9351270e0c9c082840f084e48249c4c0db011e07a29bece1726fa3b6a9bfc52b013e02c470b937f270a4a749c3c73b0c0a1cfc39e920d0c5d495605e925502d14e1605a8e90a70702f43c88795110a21d43be881d00ea001c25253798e764de29c0d2691d194dfe70b937d816a4d9c74853799d1e44dc6fb4821896e142c03086ab061a0cd41978e491c56094c41084a5089a115499f8e8c9043208442787d3261e0a729b8c1b303e24ab46fb93658736104a9abd30d0e76182436e86e71c92104c1cd85a4a6a31cec89b920d1d1d44f689e844d08aa3b0499fc73b256b02542785227a412036a89ec5190e7602c4304858900c212ac32f8e389c2f027c293929d0162036405a809f0a3e) (q (ReplayFast.packedGroup 6 0x1e54442888710ea1df43d9881d0f9e11341e98e2b246e479c03b80790ca60e0400381830d5e1294068858902c605fc6da4247845a091c27691d3062238aa276c0b7096e022403080bd09be4cf4197935f09d9137e0448e23261e48da123c22d1cba391499e84de816f027c11680b7261a091c004831b86361d9e35d8eda889b027c044806124ed0c6e39d93171841091e05b80d90162149c1238eb126ca493a123c5250a4e02dc98680d9096e08b404f80b100c21cec36e86e7048e104c1c08391073616a4226831b061e1d9c675431b896e022403080bd0f2a21d440e87a524d23a0c18d934e8ecf39b42c78dae889b39547278dad08aa49242c787ab10461292123c52501b208b404480610ece149405b930d01b208b404480611c923914189844c816f08b405b929c846f39743dd8e74837328bc72c40b781b212dc11680b100c2149c0dc80b703fa3ac471d8e6d081e104c20a8381046e386472a423781b2033417c824b22c906e6116824705ce06e497683171c4d06e612380b101b208dc20983810a4a022403080bd0f2a21d43e7831b037238ca18dc08900c202f43ca8875103a36aa123c0d9046e149406684b7045a0224030824705f2096c18d87a7062238cc705803900ee1df444288191b551e9e1168e6a86370364058840f082a018405e879510ea1f3c8f180b101b2104c1c080cd23ca389a123ce451c460c4412342378a4a036406684b7045a022403087a706360be412d84df1c56397470a8311046d137e295822d013e022403091d309be33ba3d3c52501b208b404480610ecf4d54226c7a701790c6e06c822d011239147248e230626091e9759236845b027c058873b089a01b4192822d0a0e091c355934d1db614546ec873b1d9e3af49ac8604848f141c39d850b0a124dfc30293591d5108b622683250162091c11681fb26e248349a88eb0845b091c2268325261a01b404481b3016201843a0873f045a219c906840f082610541c0839b0ece1aac76d8d39063602f43ca88750f4a35bc08293888ecf02240308e4d0ece0c6c05e879510ea1e946844d6f80c237fc90d8dc090cf08b4123844d064a4c34036809f01621e3c6f98e8f020a35c406d47f98e7639647248e510e9e041450080da8f1f35bc72687671d161e3c3ddc73b07a61d3c61147679d7610062908eac845b1134192930d013e0224058873b045a0fac2098381073610049938edb0f76043c3b388670c124d5c2c4831b25891006116844d01620c94209839b048e4c3404f808900c2100476d87bb0ece219c28f85231ca23af418d84de8ecf1b7437385d70b521d9a3ddc22d089a02c419284130736091c986809f011201846e08dad242a0c6c6df84df817a4cac26f87928ecf1cec6e844018e761b7437385270a421e242d48dd11b8108b6123844d064a4c3404f80890162018439d84010d561fe405e8793110e20b43dd8767045a18149ac932b1d811d9e0448061089a4c34192824708021aac3fc80bd00da027c058873b0ece0f4c611896b0e9e036c0828ed28803091c226930d0112018420087890ff202f474b8e8f0a3e3a4a74bc793110e20b41238789089a4c3404f8089045a147c291932b1d791e2629385211d9d1006123844d064a4c3404f80890162018420087f9017a1e4c443882d0f121eee747921526b51e260448061017a027c39d879b0ecf027c39d92632519100639d85211d1e1e6c7284247889a0c9403680890162091c20081fb26e248340808eb101b6023c04a8e8b1af61e2474644018ece1134058832508260e6c1c09233241a091c98687bb08011d9e22687671d1637ce986809f0e761e6c729478f8e761e6c72a4767848e1134986809f011202c4030873b096e1d9c3c787f9017a1e4c443882d1be63a4c995860526b23a326f9c79510ea20743c98887105a1ecc226930d013e022405880610e7608b43048589094a02cc0078e96845b027c0448e55045a4cac7614767848e1134986809f0112018439d8df30ff202f43c98887105a1d9c9958e8d012a4d4a3b3c247089a0c94986806d013e06cc058873b0ece040406d896b14021d3c99747678f2e219442585d7089a4c3404f873b0ece1d3c61185f107a618346f74df3848e1e3e96e844c848f11343c79233048e39e2684cdbb243637ea3ddc08900c2391c18d80bd0f2a21d43d28db1257606246f942478f1e1134058832508260e6c1c0840f082a0fac906937124664c3404f808900c21cec25b8d091db6495c4338523048e0c6c05e87910f261e54442888710ea1eec416881d0f4a49a42c485ff0c164cac6fe8dbf031208ba934c4a5001e11540b68dbe848f1134919824690cf219c72a5257813e1b7437385d70b52495c39d8cea9a131e3c22692330a4e3a0c373878f089a02c4192841307361b7429385a90a56483439e873f0c56027c39d8d1b1a12177c675525f8e76308c60d85df182544f60fd8e8a8f1f1e3c745844d261a1e3c04f873b22791e3e226878f03f649a23c7c44d261a1e3c3fc809f0112018405e925f0f26221c41692e11d26148c9adce8d2657115426e52e1889a4c343c787f90112018405e8793110e1ecc3c888850efa12dc04f80b307a649de0e0800300ed497e3c7844d24be49a615d8e76a4bf022403080bd0f26221c3d9809f1afe14ac9bd844c8f1f1134986809f0e76) (ReplayFast.packedGroup 6 0x1e22433cebd01de37f2410c3d30e7a1cfc31586dd0dce16b42cf925e903314cc25247f99d1e03bc6fb47e180f2353c1698e468f97396437286dd1c9a19d411b8bc88f3714f41a080ac837f06fc18c83171c5506fe0df8e488a6b48ec03c8e530f3614d43e58d4505a637523e5c50724f602f43ca88750f9e149c03c87cb1aae38ac74582d724ea196c74a47cb870201e43c0860305a639ec3d3c5ad1d0514d6283927b017a1e5443a87cf019a0ca429a91cb1b9d14d6283927b017a1e5443a87cf0a4e1ba436e85350742479c7158e331c7616b43c047a18f420baa29ac50724f602f43ca88750f9e1e4c44387b30a4e01e429a83d30f420b4c14d8d4c8f43003412981c11c6616b471d479b8e7a1d04222832905aa1d9e97e86a68a6b01e41698d5689bf499c99c8427074910062d2860880f301e40e442379cb2197c711422d8e9e0e145ef41bf863a388a06ec385249902d690b877c81631484993409f83fe080c6e380af1bc501e6058807901ba039c07480eb013e02d49898df11cce023c94e83350a42481c91340b5813e01e40738ecc813f01e407580e901ce027c05a81bf045a374c11b8e6c845b027c05a873b0dca1b74200822d1db63a2c15f8e950cd6195c68b4401813e02d4750822d89be06fe03c80e91cd602c404f807901d2037c07580b5037e039c37286dd170a362c60a822d00da4c341928e55242a1fe43c782bf1cae19ac32b8bc8845b01e406f8d7301ce03ac6c580b5170a027c05a86e50dba19d429a865f0e76345a0dfc73b1cce3a3c3cd8bbe816b01e407480b50a424c9c73540b580f203ac06f80e9013e399c7478bbf07a602d415d8e7c816b0ca439d86e50dba4bac60f867105aa39f203cc22d253a01e405a850726cd01e604f873b08021e6c03c40b9882e2fb203cc0b501724d3403c8edb0ece3a4a05cc0b501720ccc28386aa81731f2c74587cb0f4e1e84200822d013e1d0439d873d07a602e489b844717da105c6fd40b99daa10041e9809f0e76308c05a85e118364b8c11687410e7a02e498a87808173027c05c80bb011201841c091e70fa6213c3dc81be8f971e9c20080b503661d0439f873b0a22145c3e593811d251f2e05a85170a2201e4116809f07a61f843e592f48fc30b9c3a0873b1d8647dc1838ad68f4f100403c8e8f1d5a02d4283927900f2144428b8ebd0f963b3a3d0c0b50a0e49e41168e5d08021e9c73147818f421e023d3c0b500f208b428885171cca1f2c7364401816a01e4200934d1db614646e28eb28f4b105c3c0476b876e0e823b3c5191b8913b66bc8e74880302d41238e4d0a2e47649508e54848f141c93540b5845a4a7405a833500f202c420987a7048e0c3c27692e90702022471a839b24f237042008789021e07e492644ed8f4e091c18780b1016a0cd4209838100f2022403091e70fa6213c3cc80bd03fa1e2435542478f4e01e405a833525de02c42098381081e10540308e510126379417c8e3504960c448b240b58f4e01e4116809f0112018412380b5261a2fe405e8793110e1ecc3b584ed1d16091c3b344ed80f2091c04480610f4e08b405a930d17f202f43c98887105a1e444428787013e13b4747932b1d1a47dc96a8d7a89db1dac03c8247011201843d3822d016a4c345fc84ec8ed702cc05a4767811235fa26fc09f0e761e6a05ace911c7201e4123808900c202d435087a7013e1cec05b92431db502de05e8791110a1f846c983810f420cfa05ac079048e08b404480b50802137c9aa8767016e38aa3b3c08900c213b605e8793110e1ecc04f8d7e89bf01e412380b5080249ac726424783f607c49bc8eb0816b02d4123822d26aa027c0448061017a1e4c44387b309be35fc71544df8f2a21d43e7852100c24c42123c22d26aa1e9c03c8e351d1e094c0fd8246816b027c04480610e7613b4290928325e639240fd80bd09be1e4c25988871c961ecc41684e9016a13743b544ed8f4e01e471a8e511d1e0c74049832f05f207ec1258246863719b468c407980f2141c285850f1d763a6c9b3831a89c30f4c1c28b6e8637142c2878ebb0a0e1aac1978e4d0d4a027c39d86e50dba3a2c33883d30a5a1a245fe407980f21d9c3d342478112018405e879510ea1f3c04f91e305360e043d0407980f202c4123833508260c6c1c88e78863708b4731936701620cd42098381011201842938e311d660c440fe922b017a4b3c726424780f2027c39d8247261a4942123c079227a01e4123831b01121384715926b062202dc72444e18112018403c8247062602f43c988870f660c6c04f86a509c20f4c0e0800d252238c2270c07906361a94329808900c202f43ca88750f9e37a218dc08900c203642938eb11c623a2c18e80bd0f2a21d43e792eb1c62018493a8de8848f08b473140b784a6379a03cc22d013e1cec37286dd048e01e40048edb0cea1aec94d8e2680f3091c03c930d013e08b418d4079845a091c05b809f011201843508079017a07ec74e8eda80f31a8425b80b10e761e443ca888510ea1df440e87cf09c2162430484ed0d7636940358589016201847218da500ee01e4002818305360e040bf44ed8dba1b9433a873b1cba389c73a8e6d089b1d3c32f8d18848f02dc9b380b724f202c439d824703f63ac430485891041091e05b84b7045a02240588061048e4d5405e87910f26))))) (q (q (q (ReplayFast.packedGroup 6 0xea404e80d7264e03540648237089a027c16b878905e914a636e809d01ae4c9c3a086e90e7a081c10a844d05a60e8422284f18f4e1e020dbc3a9036e36fa116c3850a6a0f4c6d641bfa69206fa06ec0791a9e0f4c294409f8f96395204ecdcd01ba0b9c04e8c1505f6385401f8e2b00ca027c9828edb1d1a0224350809306460be41258e8b08aa197c1168db5021e07e40098765110e1e4c40d80bd248e039407093791d2508b636e80791aae0374049832305f200b401188030e821cfc37487a0813b07ec044809f01ba024c19182f900461ba437286dd0cea13c41d4822d0d4602747198dbf1d924a940dbc38517b9027639f88030a02024c17d832305f2008c04481fb036e1b74372867524f6092c173809d174a1ed41698e288f6b1cfc28083851ad636ec419865f07fa32fa04ec0891b923b4c5c2935d1d76043c04e422d8dd21b7404481fb09e20ea404f86e50cea1ed47198dbf1d924a941168ec28f6b0374049832305f2008c17d880305ea027c04481fb036e1b7416b84f10dd20ea43c4c7b50f121ef23dac6dd0dca19d439d87b51c8638c471d8e3f0b5a195c5e147b58dce1b742d4873b0f6a2f0c5da92bd1b4a3aea3dac5ad1dbe4af45ee41b7a3fa49ec0db86a3089913c636e809f23fa49ec06e809306460be4016802310060bec3a0873f0dd213c435181b70f430b4c1d08179032a07aa351c1050a3e036a278c09f01ba024c19182f909e2113636e86e50cea01e439d8d4d1ad23564301844d1ac5027e06e809306460be440180790e7e1ba436e86e7016214043518527013e378c6ed8dd71a8a373c27883a91b4216a41c2858f173d027e06e86a30a4e1cfc40180b10a02024c19182f900f21cec36e86e7013e355c7468e931d1613c42d68db50b52163c64e46a386461aaa04fc089013e02c406e809306460be440182fb05ce49ec35191eb036e13c43d08e331b7e3aa475e8d811d860c741c2810f0b1e039496247a18d461b7437483a924f6022440180b101260c8c17c824b05ea0bec3d0810f0f6a16b43dec3470f011ed67678eb31c3a361c04ec455007e039404e80131b6e1e2a3d0c73f0a021cec3de8c0519560ff45d044f1805a008c37486dd0dce0b4c1d0859f030106de03c8d4d1aba352469f831d007e039494740dd8dca1b7406e809f039207ec7158edb0cea3a2c750865f036e30ba04fc4f11bae1a8c04f44f18d463ac206ec07909e2072406e82f10dd21b741d483d30a524d2471c838505a636c23c4c5ad0f7a0e1471d42f185e2355a200c73b0dba1b9c2004535870a36ec6c78dc88a5301e46a68d831a8508de3fc84e081bb037437486dd09e20ea47248e231b5a0e140dfc6e50dba393433a823717b903760e484f10a521ba436e83a9037e48ec35184e101ba0bc61698e7681bb1b9c36e86a30b524c9c05883d301ba14d43de82f11c663aa476183850b1e2db229ac73b0f022dbc60987890872091453481631b61037637386dd0b52141c93d873f0e7a18ac3c487bd0a6a043c7198ea91d86219c06e47898e762dbc92f8e3b070a371a29ac5070b5a1ef47018789021e03bc90844e18dd21b741d480790e7635346a18d570c061382294c6e90dba0ea47248e4f1c4636b41c28dad0e761b7437386a31c9a16a472a858f0b5a2ed2278d23b0fc214d40e4852909e11e3e76f873f0e7a1e3a278c7a101fa01ac39d86e90dba1b9c278821b033220b42c4928b0b3e12b489b82d305ae0e840bc81090f6a0f4c76d8bbf26f11ed68fe927b145e06ec3da8875103a385c75b86b71d751e6e1a280da89e31b7437286750f4203f403587410e7e1cec39e88191d1a38ac7458edb09e2197c2d68a231d26036c302862f25124a2c3cd81e890330f4c36e86e50cea0b5c76d8c2f257a38c432b8e3e8ff30f4c3fc8c330e9e3a223fcc6dd0dca19d475d8edf0b5a0b5c40c478f8c561e3c76945298a6a1f843fc87a1105a0664063873b0a5244dc2fc824908720b5c36e86e50cea20847478edb177f1adc74a482187a638b474347f98fc214d43d08507037e48ec294851f24f61fe47198ea910ce3b4476447f98a6a48ec3f087a10a5249ec28f8507018e06fc4108e2b1d161fe476d84550cbe02f43ca8875103a129c256928a90430f4c4108a2f9b363ab2410c3d30dba1b9433a927b0a0e20841778c2f110e1e4c05e80ef1bda197c6fd48218a0e01ac37486dd1c0e03bc05e8793110e1ecc0dd8109021a367c0ca882102f11e3e39d83d30f76306c3068e068a5314a429582d70f1e3a347618ec907a61d3c11c478f8f1e3a4c1e98e888f1f1b7437286750b5a1e3c75088198e760f4c3dd8c1f1c86196c77147a180f21b9436e8d4d1aae35a41e986751b1e356229ad327065201e437286dd0a6a351416b8a2e8a6b149c29a80790dba1b9c40c87a1177e358a40cc0790dba1b9c5df8d5a8f4349ec29385070a6a1f840df923b0dba1b9c3d088870f26206c05e8819177f167c4164a2f8ce21a9a416c19900d61ba436e817f10430b4c1d048198b5a49ec2938507016201e439f873b0e7a355c6ae8d5907a6115461188190c4a306a40cc5df10311e862d68507105a1e849958e8a8f43149c3ec87b307a61e821fdc7d900f235341fd8d568a6b02c40df88211bbe372c0778535264d208699380b10fc206fc29385350ff2219c4108e0301de) (ReplayFast.packedGroup 6 0x19d475982ef8cbe3192175c0ed00ca474c0fd80891dbe4d342d680bd0f6a1e943ca838110ea1f3c166829b049a3882125c0790e7635a46a386031ac6105c3a78c56846f1cf43a0844723a607ec04480790e7e1cec6a88e271be213b473a8065033a39b411b82eb0c0a18bc1258e630cbe49c493f829c8497024c125824d05ee0bfc708429d80ca0a72175c0651be2024c06c851f05f2399c731824b01de3a8a11bc06503f6022439d8d7701c202f43ca8875103a070406c926e8383024c3a0921d05e906768e981fb01121cec37486dd0b5a1d3c3da878118ae0ea40ce8aa1044a08842f880bd1b2e212a04bc73d0e82027422380b723a607ec04483370382025c05c80692526023c07980db0a3e49ec11b83d3145e4b4441042478d863b8a11bd2851cb102e603c8d4f0fbe351a04bc09d016e1cf43a08447046e02e494983d3048e025c1754247a3a61e2406e8e3a8383474c7138e45262e39d44bb8c3317ea0fd417788870f9a4b4c73140b780f207041978247016e1d9c6ad82f185b239ea123c1c1065e4b6a05bc741013a0704049832f05ea0be412d830b05e203d401191d303f6022412380db0a42149c93d876707f602dc16c87a70f6902de19780791a9a180c90292eb016d0fee03c8d5109c239b2178c1c1013a474c0fd808905e238cc7328dfd00ca105c076824723c50bc604e81c1065e4b6c3a08093065e0bd417c825b0616092c01191d303f6022403c824705e2149c06d80f307f63542178c73d0e82111c8e981fb01121cfc39d82f107f603cc06d85210c5649ec3508e351bda14a471d46a1811207ec8e986a10f2a21d43e792eb053913862d682d90f690fee03c8d4d1a8e4acc032841723c50bc603c873f0e761cf46a88df11cda03cc2d680db0a4218ac733860d18a2306c1f88d0c83834d2c0e042eb9c7616b417842378e7a1d0404e84471c46025c29a41c1813a474c0fd808900f21d0439d81c11ab638cc727806504a60f4c1fd82eb046e149c302913710360c0c1668e7a846f01e46ad804907a638cc0328e6523a607ec0448ec309c2221c3c987911d7a08dc0d28e7a846f148407d8069046e020a3c8c0f10a1a02f2270c0890f66075c11c8d9885d7393c73287410e7e1cec1838d8101c62b5c1758adf0fb2221c3c980bd0bce3b0c89b87a087f7393c1e98e650e821cf422393291bf908de37286dd0fc1070604e86e50dba08dc290879902061e4440c81c100d201241fd87b5034a1fe21fdc5ad0e7644dc76a41c18e7644dc04e91d3011201e46a684e10c06019412987b507f6066c44387cd0ffe070494f8780838301ac1e981fb011210549b6838102f204240e087b710ca1f74175481987a602743a0830715b51e46081873b226e14848e981fb00f21b9436e8d4f1c8a388c72a806900ca144c2d687b5034a1e4402487f981061f8626788188f2302246ba80e3017a1e443c98885110e1e1c3d980e3011206f400180988fbf0f4c99447998e7a1d0404e84471ca60f4c3cc93291c011f2e03c8d608f33027473544518f2e02f204bc0650e7a1d0404e844701724a4c04b83d308a20bc42d6878fa652380a178c0490e7a1d0422386d50e761ba437286dd05e1114602486d50e761ba437286dd1cda16b4178c7b50f020ea40ce9135059a193c60e4097812e1cf43a084470a56474c0fd80891c8a37bc72a845101da1e9428980bd07021e5443a87cf1c1902e603c873b1a9e35446a3860307a602e211bc09d0e821cec178878f1c460f4c11b87990a4e18143e5881b06060b3471447cb8e821cfc18387a18a022b4a3ccce2307a61fe471d42378f1e388c1e9809d1c4e1d0439f873b0e7a111c6f6841717da16b411b8e3a8f1f027417891d303f602243a0873b00ca1e3c3d085270c0a1f2c72983d304a6206c18187e105d60b343ef884f0f3239f4410c5092585206e024808f01f601a439f86e50dba02b411e84fd0106133440cc6710d491f863a08303059a396a3e5c741060e394c1e98ada8f4301948e981fb0f421f2c1e987f91d9e14243f047f98e7e1b7439e86e70b5a167c312925e8fc3022473680f1017a1e4c44387b303ae08e46ce47cb9c8a395472885ad0f6a0b643618e568f431d0439f83070a021e841e98ad28f7b16b456b47b58e821ba436e873d0742110c3c047a18e820c1c39d8e550b5a2bba3c7c09d23a61d0439f873b0e7a111c11b878980ca07ec044853507a6094c4d486a18d42399c6ff8ecf01da4cea350c509017a03c40778df0832b01a43a0873f0dba1b9c0f38115032a48b229ac73d0e7e18ac39d8e451bde39547288529882e16b43068c5085e3474c0fd808900f235346ae8d4f1aa20194078850907a6094c5184239821a06ea11bc5270c5e181204ec09d1bc108b68b48ee2837f0f4c99a41b780f21d0439f8d690c06358c3dd82371a9d03762d687bb0f1d027e39e873f0c5601e439d86031ac635746a3860d1835027604e807905e1027636e809d01ae4c9c37286750dd2027c7198ec9254a06dc06b93271d921d0439f8207042a3b0c3a7823907a608dc727409f813a035c99386dd0e821cfc37485290752027c1058535046e1b74372867501ba06fc16b822d1c62388c71f83d322b514d636e86e50cea01e43a0873f1ad2390c6e48ebb05ae0e14771865b16ea4cbc11bc80303d1027e37486dd0a52)) (q (ReplayFast.packedGroup 6 0x1a4041417d80d605f20bdc06b02f517a637a86508bcf1bd432645e38dea193a2c3c6f70b0d160e37b85828aff1bdc2bf45858dee16121bcc6f906f10dfe37c837e86ef1be41bb45c18de61cca29ac6f30e6d14a6379873489e31cec2e0409989b60262276c06d2231138603c8d6289bf01e46ad444d80f23562224c0791aa1110603c8d4c87f701e46a143d580f2351219bc0791aad0c9603c8d66863701ac103819b02f10bfe97f807285f7081c0358193240108e6044823885ef13ec2a342f18ebe1d320f2c0e92555078e0f2874b03c50bbe1f2830285d710f43a6424b8e261cc211bd25d0fb108b60fd8065070a4aea0dcc22d258a05b42f387a90372100a116c5e50bc64d1c20141c98c0a181c2b285be837f040c2a341b9909e20120cec31d00ca07ec9b6819d23cd06de3a1874b088506763e78875100106562248745088102be0ff87848133025c37486dd013202bc26f4099812e0c9c04c841301ae29bc39d86e50dba065468d809f05ae1aac33681b71db506560e48097064e0264209821714de1e9a04cc19d012e026490687410e7e06540f441b78d2e345a0cac0970dba1ba41d282132412483419387410daa023c02481b7032a1a8c1648377045906de04b8213245d065604b82130329067604f8099812e4834193808d084e4cc420792ad042e067404c82d30392067404b8327084e103c10b920d06720fac03c873b1a8e180c6a78c5518420f5420c880b11121fac95883ad153e17a45a6409985f6200c16980791a8a351c3018d491a7e043c01f80e1013206f43c388850f61067604b933100f20b4c6a141098622038c8d391e6817b021c071803f013102e6085818502cd02de01784948167024410886a2813f01e46a94097a68601e404b809f1a8a0b046ea409f812e01e405b809f0436025c9868741017202cc05e82c505820adc1818e7b02123a9c0ce873b226e0bac743419d9ce239d435b8dd282130f4c39d87bd1d0502f605983d30172027c04b930d00f204240ce80bd056a354a05ec7410e7602f20cec0791d4e180a084c0791aa21cec6b482ef226e0672059c0b3012d02e604b82bd0171037610380da817301e415d8d52813f027c04b8079016f355c1608e76813f1cf43a0809f088e025c98680b71cca37f43ef8e4e816f025c04f873d0e82111c05c810901ba06dc94480ff261a1cfc36a873b0dd21b7437381b9011e0b0415b80b706ee0c0c05684fb03ce06fc040853d0afe08dc0ac41bf8e82025c04f873d088e02e408480dd036e03fc16086dd0dd24a2c1d181be848f05bc09341b987a64c3437286dd058a19ac7168741060e39d45688e06836f4c347228e59058a490206ec109012e027c39e8741088e02e498680dd03720f4c16282c1056e1ba43a086d506ee0c0c39e86dd0e664a24372866b036e08b6079808f0e821cfc39d86dd0e7a1b9c05684fd03ce08b4040847902b218bc11bc115046d08b639f873b0dba1cf4373928b0b4a4dba0dbc6e50daa192c39f85011c5a08b206ec53501ba0f4c3c78e6c8213025c199809f0e7a1d0422380b924f2149c35382af058213c205cd30d00f202e46a8409f812e01e4084809f012e0af40db42378b4a17fa0dbc0791ad201e49868d4f07a61d0439e8e2d05760abc22281be813f025c19292d9012e01e404f8109857a355a04fc097013e0af40db40b79d0616b472387bb1d0d027e04b930d01620af403c8d4f07a6027a04bc0971bc102760279134812f3a4405b809d0e76025c0849137048e08dc12582eb8d7639f2125c09d016e025c39d8109226e092c1234237846e396a123ce751da63a1c03c8d6905b2091a125c237033a0b6495f4237843601e46a88dd305b21adc738419d80f21aec6ae4109816e027403c81091ab60bc476482371cc904260ce8097016e027403c81091cd6092c6b182eb05b23a0a177c0791a9e180c3dd8d628213474c0fd808900f21ba436e8d691c863b7c03480fb00ca4d342d687b50f020694166838107523884103824d04920a6c30587d3109e1ee442681bd0bde04242c4817a833b02dc04e80790e821cf4221819d1ab6399476482d9046f1ae4763419d8e7a02743a08443012e02dc11b819d089a0b6412582eb8d723b72125c73b0b5a498a11bc0790daa1cec3728d691c863b7c0d282cd0b5a0b641d8864b17820e146e4820700f235a403486dd0dce167c0bf419d9cea39b42d6874f00f2354473a8e270e761b9436e82d924e60c6a05ec30315ad025e76080970e7a1d0404e84470dd21b7405e8215075225ec4bc40bd8e7a1d0404e8447016e01e41258d511c4e37c42768e751cda01940ce40979d821cf43a0809d088e02dc8e9873b012e08dc12580bd1bda381c17782f70c12162419e82ea85ef147c35d8dfe85df381c6f686e50dba19d41778dfa85d701948f781fb01120baa05ed1d303f6022439d841701da0bdc72192c705fe18148ee87c110ca1e5c93d80bc85ff390c28f927c85ef03b420b81fb01120bdc28a806523c50bde03280ed082e07ec044873b05ee18148ee87c110ca1e5c05e85111d750bde03291df1bb90bae05e879510ea20749368dfa84971cf43a0809d088e02dc39d824b05ee105c1758e43258e38ec2d6899103390bde7038e030b5a38143da42eb8e7a1d0422382eb00ca145439e8741088e067420b86e50dba) (q (ReplayFast.packedGroup 6 0x1d0c3a281e892cb009c064817912c20bec09481810fda2594496808f01221c0c6f381e90b9235b44b54df18eee15d26f3c027019205e44b08147120624b438183530252056c1f1836d12ba1fa43f98de7071525864b083e911b92586047809103d617544b04def8e2614a26c1c3e11b0537b6389875b0a5137a64ae892d1bcf0fd44c24de5a3f6059a6f1c0550159099e13382690de135a61f48d689bc3181c06185489bbf04142a44ddd80ca093439b45158a2a115432f84aa9bb709341374dd98e0a1d4a6ebd097097a42aa151c10f03f2018c9909287258a1ce496684a30545375602680829117222c43b4dd3a222417432f90f69ba301ac2d04dcf982a447a5cfcb9f0949373602b81589b97026c8f892529b931d643a64dc783f2043c0dd4dc581be1eda6e0c0e900e536fe09191289b771ce43bf4db780e61fc63f8877e9b6b018c92a4db180b600ca6d7c63d0e321bc211bc30f067e08dc9294dad8a32195c2534dab841a04740c04da586ba0f9c1bc4da181ee02b26cfd1851019367622281db0e99366e2ea80ab03d921f643e844a9b33149c2d34d97a2461d4243ec87d0c5d364e2a885749073154441c4d918bbe4c246c7c6111b171e544494839a61215d441c88909b0f173c3144d83868e112a6c0c3cb0c9d35fe13f83769afb1d6c3a64d7b8b9615fa6bcc5650b7535de2bf8d758dd619226b9c55f0fed35c62af857e9adf1d6c1e685289ad71cec3a6449781560c2a246c48d003a125a6b4c0f90159359e37685e29ac717743084d618b8a157c2c04d5d8aa21d8c2b94d5b890a16126acc71b0b51355e38d83a29aa715742c14d518bbe18426a7c47f0b0d35361ef828706fd352604081b09a8f0d4c1fa838a9a8b15742c04d4387be1d3269fc3df06f134e624285e29a371ff48c283ee9a33090c2224d1790aa183a686c71b02e6168a684c47f0c9133be31d803299d7174c2bf4cbf90aa215c3b1887b0aea1b1c3924cab844a185a62bcc5706d9327631d86390065315e364872498a315d42b9812908ce07b42828c23843614ac30b4c218dea1d3260fc70118371c9460ad1630835304e0aa837c980b05242c04bfd86aa0f725fcc3470885212694a884917db21ec3924bc9865a4c025e1c5d523060f8c9c44bc18b8e16fa5dfc831256a116c8a34bb588aa12e405ac4a7016a01da5d0c5cf03d92e7e05a8074970b41ec5b7c4b320f117f62fe85650b712d9606380c50d5518b631687430c4d2bbe0cb817895bf105c0fa82fe95af07fc1c2816695a715942e185f70b712b461048248953f19043784a6f8ba61d32534c08b06324c72518c3e706ed10de21f84370e9928be0ac85d303d126a62ae857e87ff4d141ff4991849a4d8c8fc829a92f71b7c2e0497986ba0dda4bbc61d049110ce219874c911b08540bc40dd80d60372444c5d10e99221e07b8301069d22161f4830890fb0c9c10b86a28fb7085c43342ed849e0bb43ed827090eb15743fb4873889e1292438c115030121b6408849290d7149c4154867866a4542432c35507ad218e1c0840890c317442c0485f86d646dc405841890b747fc151474fa2b21d3a42cc0f50fc1214606280c3081d213e10d81a8885710ac3a6484d80621242425c7830ed208aa421c13f04ea00ca420c7a5241520ee0b49337037920ce1c092c4905b4554149482b866a1ab2413c02d02f5208622784a6903b04540bc481b8c8e124a40cd2c900e520560f8803705fd204e3cc841a9023117c22e86f0900f0cd420848058c3e1d32400c7f30fd11f6e3d387da8fff1e5430747f9862200fe071803f0fb11fd608185448fe34a8c04d47eb876209223f0d13b0a950e9e38d83a0873f0e7c37183a68fbf0a843eed27f094d06e610181b88fb3021c9304109810e04223e9c087251d1f3e0328b648ee3019c3b847c983e6492a3e3c08b252d06d618e81b48f8b021c97340b983e602e23e0c1f31af91ef60f993608f77142c97247b7810e4b52301c0790c0501de030807680e70184039407580c201d20ddc08903750a6e032829a85db022c17641bd811206f2253c067094d129603384a48957019c25544a980ce12a214fc065053d0a8e03282a285430194150416d80c605b20b4c06302d105ae031816a82cf018c0b344dd811a137204dc0870135092e379824a8f6b21f443847b390fa21823d8c87d10811ea643e87f48e9721d43a547a790ea1f1a3cfc8750f3d1e964428d908e6f221439b47a1910a20aa3ccc81310211e5e40987f08f2b216c42c479390b6210a3c8c85b10751e3e43588628f1321ac4134761911a1d823c0c80710a118d642786348edf213c3e4476d90ca212a3b4c8650f811ce644387388ecf221c40a4765910e1f12368c8730da11d8643686d08c6b217c31a40138ede004a3a7c76d00251d2e3b480128e731d9400947378ec2004a17fc0e700c20bfa1ffc3d303f60c641ff4735821e018c912423983e208e2399c711238d1cc638991c88dab024c8bc46a18de61ce2328c6f32295193e379914c8c9b040c8a140ad811e02b2325c6f50c950dee37c837a86fb1be41be44eb812a13aa277c09509dd0ac603682b085f3024c17c42f381260bca17ac09305e917c637987308b031bdc2c045bb8e7616ea2dec73b0b7916fe39d85be8b731cec2dc417980d605e20bfc06b02fd060603581808107) (ReplayFast.packedGroup 6 0xfc7ac5143895a450a8a3c7171d75450e06980c1227944de29884ad01a6030489b913d8a9643ba89bc4b90a6212b406980c10a964422339d1b706e119be33986df0cdd44d629884ad1ca63de287ec531095a034c06090fca233428425c90b2a2273e6c0c48ffaa1fb152c85550fba2e61c9a83cc4ad1ca5206e0128015103541863bb916e9fa306247b04f9181363d526adc55d0ba2356a7b1c6fd0ea13d7e20890c29dcf01a47974ee38852092276ec24d1c993b6e5e287269dab033c01091289da7034406784210821233e46787269da306143084ecf819e03040c182491d2902d6348868d136900461dc8e82800b004400280b49d9b11ac3b3877e9d2b01ac0348e9482bb05840ae920e9d931c541da8dfa9d8f1a4426c485f86a6217a761c0691e82197c7974ea9819e01ac7d990ef070a197c866880722153a7674e8ea89d37034c067806b0c0e3a6c3024ec187d60ea275ec06d00d601a47808f8d03123fb2759c0d301823aca75dc06b1d6f15742d24eb38d16152a754cea9079601b482d806b1f6e3ac475480d1019e03047598249202206241dc88ad070a10448684eb3879e3aa2758c0691e793ab611290109d533a748584ea381a603042a591069d431a4429a4e9d81a6033c03586070c0a1c4c74dc5650b493a5e0348f129d2b3a4c74a8ee700d601a40c28eea9d2b01ac74980691de53a4e749818903163d7a749cf63030e3e02748c0cf01823a3e1f182489d1b3a3483090510cae418a746ce8d21f6196487e4e8d8cb6197c8894e8b8d5619ca744c7551d0f1ffc4494e8381a2033c036806b073e1c546fd840e9cfb0fd48cf8e7b883239e63cc88949b370fa46cd4e75a36e0db2738c74d0ba639b62ea848e9cd70f9c8964e678b921d32732c06b00d23e5c78681891fed398e46588b9094222fa72ec28d1cb7359c1bb4e5980da01ac1ae83a49caf01b472ac6370ce1394e06980c10a9539462a88e4f230e4602727c1311b25393618887ce8ee31dc414e4e4b8dd61bbc1354dcb8b9207b23e3c24d0f730c7c14e478d99d6056205dc4a701760a722d9c04901e6020a198c33126c906ee2d99128801b0f4c3c681bb000600346e5478d8f7248fc999878d0f8e001404d4dcb861e372a0b6c1f9021e05b2724c06304022532723c5671c8b118c3784e43818202fc22d80590065064e0c9817a9c7f016426c84908bfb171c27285fc907707e408781851075305660a87269c770fa40f48ba1022e44a271cc52508c613aa122c06b00d209140d44e358dfe1c82719c55d1c631c6c3784e058eba457a364c715077214a2363c6c70d923812716c5cf0c5538ae1d78da49c530f2c6fd48a78c6e229a713c71b0b3d388e1b0814306f9120e1f480ab060d11c62388483006502de00c80b69c3b1c446fdc75b0b81280650082ea941b023c049828d061128060478093068e09fc18249f384fe0dfa46ec47f09ad0bae17588dc91d720fc2ca42eb9bfa0baa453c6810c910bae45382eb11f5236e1ef837685d70bac3ad8def11b623aa27fcdfb09fd236e46d85d713e6025404885c90b79236e46d83e30b120bac3ad801f019a032c06484130c0e111411d809301223f4484683fd07a6234c0b18f9093e728344f985df140128362ec85e51419381e0b18f9c9bf7033405f854a8337033405f8095011e066a5e1c6910b8113c606680c9012a0244370860709e123be122844a91cf02040d748d78baa1402453c8db114e239c38183e311ae154c70e85c911dd235e04780910e4a21e43b18575025207ac2ea88e2914f236c453808f01220f8c0f5812902aa447c46b88cf90f246dc1f748a78ba2238a175ce070796233c6fd8bc311b60f241de82eb0ba6235c453835911ce04c497d836c85d70ef446b83c9114e0d6438182eb11ce38860988e1885d70ef41e486f707c60bac5174e1d812a02442a785530b7e23ba70cd2f906d932fe65f86109c2f0a0c1824dfb91ba0f2c467892d1bf609b470b812906ea240c1a992fb06dd385e1f0808f012602440f18439060d37f61f1808f012237f270ac7170b4938462e58d449c1b0ff42064e0b90f246dc9834e078196032404a8413012d37f62e7824303d127f62a9857493bb025404885c51bf92496387918c919f26044aa835907c602540478027002e02441e483bd119e24945178429087a025c4ee81eb02b21bdc3a649dd8ba617244ee89fd0aa604c4702c5751c070db4700c797107928be0478027002e024451781e29bff023c04983069bfb157c2df4dfb87c637de04780930611350e163830692c30f944b04bc387c2023c04989ce976b14445da49cf868e0c1a4b0c27f061118d631a801292131c0c4844937a3122242484c38b0e4a1de4441431b8df2350a0cdc54b0a01007e4b08027019205e40cd89cf0636009c064817912c2056c06680cb003e023c04883eb081208ec5e181e30252051c49b89090e060d641b68df390020e2a6f3c23b088935b604780910b9e08f40f449cf812602447e7906707a6422a4b2c70306b20fb48cd431b804e03240bc819b03020c6c3a283e912c9066e04780910336065c0f149659bde23ea18dc027019206040478091139e0bec18d896503d5273e01380c902f20604047809103c607a40cb89658e8617546f789ce92c3009c06481790302023c0488961032e0bec4b289811bde)))) (q (q (ReplayFast.packedGroup 6 0x152c33047cf896612e487446618cc212dc25990e28cc33aac25e8e988a5b280c3a644c38bae374403580691dea3cdc776860d0b1e278a200c33905aa0e1c0ef90c4870f01a48b38f3e83bf12dc25c9108801b12b41c386610802130c25b84b303be003425684b70966077c7af852d00f20344060874d07d20f8c1a7461981ce06240f9884a88b3425c16a90e883bf4634873861921c5003620084c3070e19842968807001a0764317400d870e198420084c3100e12cc036806b03b2003480490971f5641245b780e7031207cc3de831123da0e0476990be8213094c3e7400d870e198420084c3100e076425c806d00d6003488c901320ba3ee484180e7031207cc3de831123da0e0476990d2801b0e1c33084010986201c0ec806b08b23e0c7cd8f9301ce0b3c7c3803907d201ac0ef8f4300da3e3418880d1019e017c01181d305e63dfc7c781f1021200341c08fa507c6102222cc3870802076487e845920de3fcc16780e7031207cc4a6901c88b30e1c20081d921fa01b4074845920723fb475e82cf03e6253480c484b909601ca22cc4010986116427984fb1e923f9c0468f569e930c442798fe71e9a3d1c7ab82cf0a221f247a44fe7862203a4035805f006a026c3c592c9259a01cc8898189059e3f9c126849f02c20a6a403c4ad09663d7c29688069ebf450c74f480780f21d32261c3870cc2100429684c300f212b48778eaf097a43748c6913c8987198420090f50a5a01e4067806d00d6186430e90a11f5a413c8058eaf01ce06240f984c321ee1d347af907b06221ef48f683812186108440386b921f13d7e1639025007201b482780730f071dfc3b2861b849a09c2261c40100d63eb433090f50c3a402c0c480e7214243f426190dd007601cc0358fad0c3a402c0f9818901ce01b482780d1019e1e0c3b4822f082a0b5483d87bd082e0e047af44c38cee01ac7d68661080243d430e900b0312039c036904f214214ac23382cf098640944128039049a4d8c8db877f0eca0b5483d87bd232209ba296c52d21024284862861b21e943167bc82d520f5420625b84b91136186c884914d2155226e858910f05aa4202296c4ad01a60304036806b00be03a429684b7096612e444d88a32162439c8838fb7221e0b3c31185472052404427d803903e6127c7ad48a38eba0344067806b0c3e186c8078fb30f7a0e041c284112199226e82d861b20a914b685091650a5a43d4812861b059e3de2296c8f30eb21d7429691a7049a0c4407487bd11361f2445088a30cfa267c892919e91e701ac7d6452d8eb21d7429691a7218a268c33e88f2a34f43d430f900aa18b1d7406880cf00d6105c862841107021ef47d650c5a182186c86248f39346269c4cf86fd0d3a44943a844018cc20e1c03488f31e5e3a5c03491671d6210042568d5f1e6e3cfc257850b1e5246341678efb227a01b40348f01049a3cfc0358eed01a2033c02f875d0eb2187c16a8ef51e0e07cc077831111363c84208838105364b3494388a111461aec206489b862207cc02f8385082e0a6c44d91f2a337222c4cf513da27a18ba8c6c025002a15f48c4c5cd091d1f8e3b287e288b312b422c48f38cc223cc758449f862209343e9809b093e1e2c966829ca30f01a46af48f380d2357c479840181a6033c0358400a30701a45018448a28f4abc8c848f3a2720fa44795143804a005437b86f5092544f60ec874c9d47008400a86f90dee0562501c0d300da01a4012933f0133026426f49d59162270e97c83ee929b212c9b14661938643f425680d3019e25344ea84b70972198450291470c0e3a8a330c4ad00da1984729905493ab275425680d3018201a479f854b22cd27564a689c321fa034c067806d00d219dc79e8f010cc228148a386068cc33a7450486610cbe1c8443b8d97141525364e184ad01a60304034913d13aa3ca4257894c93ab43f474e8a0913aa01a489e84ad08ce394c8b38a02a27b43f474e8a09138612cc25c89d514073dd439349c3895a034c060806913863cbc86e84bd2279270e87e89c32286460c2428a02a30b033c06081a10492075c20a87f91ea9460e29584ad01a603440348025002a124c79790a11ef21a0c16a907b0d761ab487c517990f246dc8c8516580da413a7bcd0ef098243da7bac8790ec615e21c3c3871eed398e27d81e2870f457c25c8f7d22be12b41c38e530f8312dc7bc4387895a457c25984b7070e3dec7bc80d3019e01ac034861d1eea3d847b281a90312398c3e08d610c111f0601280150d06124a22cc0d30182151a1c3cf7b1c2217dc1c38f7888af47ec3e04387804a005430e8f75091e13ec76a81e284af095c12a87608707197c18f9287250212ac007845908ae4b141c383830e421d8443b515f80d23ba28adc06900d6213a89bc7770e4143f6305853121fa44da793c4b11e4d44de25680d3018201a44a6c54b1e6d197631b864a82bb1bac36f85a482271be473541118622017c990894d1c9a1ce48fa86610cba0444089829b0ec2057443b8721119943f689b86770a6243ec87e5151863a47b28a6c2d520fd44d614e83811d5143f689b913521fa14c42568e9d01a60304036854b20aa0b3c8138039049a0b5483f80e90622452c466807313220f241db877d1d52488c14e514b80da4154188806b1f66033c06081830312403c12481d7082a) (q (ReplayFast.packedGroup 6 0x1a46af87cb0f823cd472987850c3a44ec6e88f3d0b1e073c0388ef08933003403484990e96061c789474b80d63e6a39ac38512790a5e01e8087021607cc44f80e10f161e1c92c874b0f4a0a5c0b3449980d2126478942f781a6030417b44998932037c2b784b3095a034c06088070a8e3d3427d90968c371dbc1384499801a00dc03988070c3612640358f9b00d215bc0068129095a01ac0d68e530c3a3744858858f117d12663be8da70efe003401b856f025212b4036806b00d2017c0d3889709323fec7cd90390f8202e40f9810b2152144422a8734893301a4006812900d6069c44b877d1b4e1dfc2b784b7006e01b402f8ff91f3240dc05c81f3021605a424c849d0e6b1cd439c47a78402163c0b44735852e1e9230dc56f0966425a2b7d0a10ade3b9c3f0907b095a1cd48a1856f001a3b9c01b88f3030e1e9c425916503ca1dfc3b282cf0c36409209bc025002a04dc247484b80d2113425680d30182005474c8f790a8a35a489d47c1804a005427984e91ac2123a3d3c8f3030e03a401b916503ca1dfc9518f9081370934188803f013610543c587a7259a376c14d836907020f4239ac56f1dce003475590790c3a1884034844d1d5e1f043f08069089a12b406880cf00da01ac5c28eaf1f5a413c0c3810b03ca1df46d38ad72186394c89d81cf1fae218c39a47e18fc20b544254ebd9d7a12f425f90f09d7b436c26090de9d57437425e90ee8fc30b54034844d095a3de43f083e91d551f8606980c10fc13aae21c80d101820d3a74ccf7909f61982425c4ad22863ad425f8e988adf15bc805481983fe45422b7c06b103215bc0f98fac8adf43bc773800d0316039c01b8531109504de2b781369cdb062c01b8e4d83e60bfa724c1e506224782501c0d1019e102240cc0d1019e01ac40c81f303ea3e5c7d18a030842103a501c81903e601ac0fb8faf1b7201a4226913920f1206625680d30182152c773800d0316039c01b8a0310321efa501c60b1dce00340c580e70455227e070809a90b337444f647c98ba635123c2c025002a172c8c446278dd616122bec06d0e2e19c2296c4b51e4d130e2eb80d3019e01ac034802500421b9c36e873b07f64cfc8e685a90b1e180c4f0449f870a1ef221dc6370c9110ce21d843289371a5c33144018eee1c9a1c1c06b229d0cf634b83f51bb101c62de85ad13c1003603885cf001904463bb8572801b003403884ad01a603042ea8544801b01c400684ad004a0054403852d02223b9c87784bd21ba15f473641118b9e076c1c385d71ba201b403584c3096e41547d9900f031225348a64071801a175c6e8806d00d601a4200833d100e14b40388ee70a2e0e1c7838f371dda3c0407883110b1e22741678e491df647d4126829b07020e1479081111d2e1892088c0cf0182130c0d08ee280e3201c0388f7922ca175c03590ef20f63eb4075850d062208041679025007204448c2900b0c1a227c3e4411180be189c0eb87d31ea901c640385d71ba201b4035851703be12e425b90551f6641fc16782010b1e03a44a69027113a060c038824d22963934312849b0e5e044219ec401001a175c25680d3018201ac02f833d00f20e0c83c8785096612e47af8ebd10b23d847c98fab1f72280c07482cf22763e1c2a38f83007213ec0fb849f1e852166256800d08020cf403c838320f21e1425984b91d7a3d7c2eb8dd110b23df48418a03129a44ec0c4901290b300343c2858f095a100419e8079070641e425984b91d7a3d7c2eb8dd110b23dac4a681891eca44ec1f488e890b3163c10084ad09663d7c03c85d71ba2034c060805f1406151c7558b6f01d225340388189059e40248118859093e3d4a75ec5d71ba2034c060806d00d63da47c6904920ba280c2c78ebc8f0b01b4827806b1f5a10043c2907a9d7b3aac2a34785801a0cf483c80790bae1e140c48f771d5e402c501913a8f0b0c4419e80e9001a080483c85d70f0a47b41c080791eee3abc8618a030e9a3a5e06880cf0eba10424a6c51700be08042c7889d0f6f03a418887a51b6a1df40018072870712b406980c10a960cf403c8401001a175c6e8806d00d6017c8508f9b207241bc28b8e970402163c18880e90e8a227431487a50f0e07743db8f4c867b01a4789907922be100400685d700d601a45018f071e5e3bb428b82010b1e25346e880691abe1f2c33b889d00da3c040358eed1e5e017c3a687c122761cbc4c68ef513da27bc19e8417070610324a6c00d00d23cbc6af87cb0bae457c501874d0eb22532755c2cf09f60c2c4744a038e8a280a3e0c75d0e9a10d4314440180d2100477484011eee12e47be82d51ed914b68af87c11eed1006006852d1d5610044034eab8e8a175c25680d30182152c501c1d90c5114b600680690a5a3c4c4038a03095a034c060854b21423a5e40385d71ba212b4035806909663d7c7cd858f227606bc88988be900f3a5c85087f1896e42aa296c52d08010e1e0ef83868a5b003429684ad01a6030403582d50a96151c16387590c46201c4a687cf097213ec8098fb920561fc47ae494d801a175c6e8806b00d23bb479f858f1299201e06084ad01a6151c03488071e5d253633e89ec900f01ac33084fb204a402c7d68f550fe3039c0c480390fe24d8a330d0dd097e43da296c5d7095a034c060852d1d46450c0d091870c52) (ReplayFast.packedGroup 6 0x12dc7d982f70252175c04386290e8a2e82043c4ad054601ac25b8fb309663eac3c28dc300d20fec2eb8dd100da3e3425c8fb905aa3e4c17b8f4301be04a43e08fb1006e44ec1678f87010e0fa40e7809b11d23dfc2de8687094216b44fa408780d601b41518f8d09723ee42598fab059e3e1c12685d71ba212b425b8fb305aa3e4c18882f71e86037c09487c11f621154288808d006e017c0c181e50efa1e9404381fd1ac23b547bf42a380d601a477641378baa07b2043c05f24460a7432984a1026e227439b83c3025a021a14bc5d10b0909162a9857284731dec3a8422f8b5618020eec1f301da36d20dcc6f51c0904463938553022104de4e984a113b1021e48684a1122d00f600684990ade04a4036803d096e061c09b8087070e41540dc824505aa41fc07481e506221df491182cf204e26441269134837312b409b856f007a12dc259808721c61e140369055070e00340c3849903ba441c0dc862f229a01b482a8187021603a40f283110efa369c91182cf15ae409c8668991049a10a489a41b98ade12dc4519080810f04dc006803d030e15bc2598037021604a4036806b00d2017c0dc81a9112e0774043822f117e38442fb88bd11a2230c2a98573106a21142d785b10a2211540fc81690f461eac9108739104612ac382863304ae1d847f6835b047108be006803d030e15bc034812900d606e40d48897097212cc036805f093a08bc824845920122dbc07381f31c9108be2b7849d094204dc006803d030e01a4094806b037206a444b84ad09721264036805f05ee08bc7a390131fda037c16a8ff303ca0c443be92230f4a0594150422f8c1600dc30c4087895a15bc259800d0252439c3e082f7010d07762eb858f1ba222fa0dcc137095a15bc01e800d030e042c094861d1ba207743e082f7037222fc2c7808683bb04dc30e8dd1001a00f40c3856f097212cc036904921ce11644a68b6e837300340948137048a18746e8821b0c1612b42b7803d030e12e4085849900be1f0417b80870402145c2c787a703ba22744c687ab0f021c9c2f785f311061e6420d841f07ea0fdc1f880e90371021e2b784b9001a00dc24c806d221e416c7ad91031136021c22a81e50efa3774167902883bb163c0384137801a00f40c3856f093204dc0ee85d70b1e374403888be83bb15bc09b81dd007a00340c384b702161264094806d00d601a474e88cd0352086c30a885d0f3241e41c390550792268c16a907f03ca1df46d38ad70835077650481dd1d3904de25680d30182152c09b41dd8bae163c6e889e2826f003401e81870ade12e425b84b3093204a4256806b070e438c09b85a10bae038487d81dd118d038603585a101a6033c07041dd80da4154012801509260f241db8683128a3aa450241378ade00f425b84b321c60e1c25c800d025212b406980cf004a005409b84a10b1e164488387210c0222046b087950926183c3418a04826f003401e81870ade12e425b812900d601a44f188bf0e4e06a4440821b0f2a185a070cd610c0901c61e789ec807b0034085856f025212b40358069007a01c477a81a903e60384285849d0a223cdc0b48f350f461f049518f29008a22ec44f84f51dc9038601e8069001a04a403580710352225c77a806d1e0212642b784ad00be03841c083851e42077409b8f3f09623ca43e082f71e6a3b9422a829683bb01a4006812900d606a42b784ad1e6e12bc2988f29118e1e1474b862e826f07cc03680691e02034c060805f05aa3c1c18880ed08a21da42a580d1019e182c11784150821038644b81f300d2042c256805f115a04dc91e80ef01c203b479b8ee51e0e0bdc79484b105aa3cfa09bc06d00d23c041888f0705aa3cfc1dc867d119901c601e84990ade0034256806900e20e1c79b84af0a163ca431082a30ede0774085806900be059c91e87a3010e0234000879d1dca3cd427b813683bb12b4034856f00e23cdc2578f29086a1e140fc8ef1039e0772151c0690ade01c479b8499001a042c01e850b054601b478080d1019e0e041c284111e4110d60678069001a1264085803d0ade01c41c38f370a1610d479082a301a2218c24c856f00e201a479b800d021600f428582a3019e03041248531076e2512310c06d00d23c0418886208edf01a43b7443580d210d40368f0100be0c741c281ff247a1dbe078862185aa3c1a21ac08701123b940e68ef0854701b40348f0100be10e42148f071e420c44078838503fe48f444b83b3113101c601e856f095a034c06080710a95094e3ca880e80e301a430e8dd11e7a163c11e88be807b01a46af87cb093215bc0068129095a033c0608183030a3bd401e8f29095e3cdc03882490c46188430e85871ba23cf42c789d302622704735890c80e310f421a824301a603048968544807b01a400681851dea060c6af87cb093212b406780c1004a005401e82491d2210f4738403d895a003424c8069030a3bd46af87cb0f0a00f421e84350e9900f625687850ade01a40068129030a3bd40388f37007a07762b780691e6e142c8b383871abe01b478087cb001a042c24c874d05aa1cbc30f8f071ba23cf418880f10402163c44e89ed13de1aec9628385081900f6285806d00d23c0408580d1019e017c01181dd039e0fa47728ef105e6021c01e80e503f23c1418b825314d20a8c4318f2080e3))) (q (ReplayFast.packedGroup 6 0x12247b5409b8e12026a200c4010aed479e094821b026d47962918606a3c3003445c51df80d206ba82ec10320b902be7cd90391e2641bc7b6908b063a0e140c380e9015d47761e481aea3b31bf438186ff17bd2d3e31d82770bc50ab6338866b055a1aaa59ecb3d169e17645a34b3d8bbe177459e51d180d2030406991d0a3a711141638446a3a3152426a51cb8cfa2cc28e4c5d30b0d471605f80c9049228ba306d005219a183486851bf8122023c0f551b98c7609aa8d6c24903d1469e0f381eb01ea09227b5cf6b0a05469628180f90a95464e19182f2a31b0a242f35189890a461e22d84eaa30b1bf470c4d178bb2345c88b518380c64992743c5df1d0e3d8a892c5d3224945e638c82af0c6e1a0c33651678dc217c273dce7b0ea5459675583f51cf5457e0948e18914f11fc453514f8d0e17028a6c6871c39452e34386509ae317146b8514388b613ba6cbc7050d2e177c6cb513d8bba36da6dac55d1b6944d633e8c8aa24b05242c34f5d8bba3d7288cc3f52611444e38c863f0de133d62f285dd19e9440e11290faa1fb179467850fb978a1c9286fc45b21b7016424850c58c7609dc32550a98e2e1bc2846c05b00ae1612840d173133d41e61fa885ea0330ce480c505d8baa46fa824c1310ae940de09886c6a057380c2bc4d4d8bbe1d42677c5e90c96122467747938f2a1e4c3c887070aa2177c6a650298e320e926f6c5511bda4642811c5651c4d3e667cc911ea03b380c72750198436107a804c3b90b813fb61a9836a9c8b11847224fe782521b1a7ebc339060520ce15786708d8f1b1c4194ddb87ea376a7d8c5df234938ce7198b629027204c44a4fab85060c0a7ccc35326313e462e884f30a3a15fc2b0855f25693e3e28e854a9eff1c5c33a4a0d87c22832339c6730e493de604a911d0afe160422d814100653dde35a84189ed74ad428e85049ebf035c208454d8a9a1c827aec5df19d12fb637e8bec9eaf0ec41cf4f5387c22bba7a4c00d137d3d1e00689bc930f00344c34f4387ea373a4ddc00d13753a4e06a80d71d253cd6107840e84a7094c20f4d17908e345a793c1b317f93c16017801d02b13bc605583e918a21c9a1b7c35306dd3b9e23d84c29dc70fa405588629dab086c20d4dc98de63722769d3030e493aae38483f50ea531462ea887911021d8c3ca8c509d53152c74cc10303d13a5e8c9886484d30fbc8dc899e84b709a412d864a9d270be401892b49d2319e44a6cdb7129a2242738c569006539ae23d88989cbb1bac36f859e9c9311ec4534e3b8d2e19e42064e3387ea2c82716d175166138ae33b872690671c9443c91b70ec620ca6f6ce010ae93786081854a9bbb4c643934ddb8ee646426e1c67f0c6e36026e0c68d113110ee33f843a90c70d1c4314db78e0a1a5c3a84db58e26167a6c0c7110cd535f634b8ce2998b17742ef8cc48ce719cc43c4d4d8ae6164c257860e8adf15a437841df83be15ba69dc56902ea3562646d123088132262f2908c9853107c8b18722973f375c78940e38626038a502c55114092e1639b81ae96df008c06882f895df1bcc6be4a6981aa0922445c88b0e4928361a3830a94131a0c3254a058e024712501d179223d278e2448991851e178a4a6c87b133d251634b8dd891e7081406d48c789121412451c65b08b1227e14185e2913b0ecc1cf489b801a241a44cc2830bd1219e141864a90c70a0c185485d801a26ba425c6890cdd211634785e890870a041854833a35a15d240ac697100f177c22c47e18b9e38ea3ecc2851085038e07187d889371c1424d47d38aca34323e7c51f1bc118ce38086328b5f14ac2d744ab811e12aa296c4b90a5919863e786608f8b1bdc71947c1847a361a278c0391bb513860c5881489bf00d43e242f784220bda070ce1101c1130e2ea9340889b1c4c2784193840e064a198c213066111061fa919e87f70ef46a640b980c602e21eac02301a20be401080cf239a48ec035806907f60f54087844d004a1cec06992b509be14448c1806d08820c4426184e10c1216240fc8097254e4acc4198412824b084409247b987ca28323d5c7591bdd1e9e0a38e2a8f4b0f346f6405380a60a4a3cec65f00091e2e293832f01b51e1601882b08f031c048e18e4e8ef7090c716400b8d223602000d3830002002c5cf47718dda19c23b7c0e900091ce637783a48e6f05fc43881b08dab1494366c32f0d51001600287708d4f085c30246a58cf230a2332c6791a5518ce2a885968c433a4c78946198b9616022f9c70b0e021c1c69d45b58cf619f469645af896e3af22c8cc950d2e32420efc1df22cd15be79f81df83be3de21c3cc8d0cf232220ddc035070d049609281ba895701a4079886682d747fc0b5449d8abe16ea072c0e50a1e1f4a24cc63f0065116637e91d10ea110d607f84cf01050e3e13086d4870f037c6db435b824a16dc89442f78a4616d430242a387ca39720fec0371b81079608a838f15dd073e35280d90d4d026e34b875311221ea43d983890d9a1992043c04f099a020a01ec65f0f71003603584ad0ade00f415184b71f66394c035806d007a15bc006849905463e34256806907f612dc7d984b31f5612e47dc82d51f260bdc7a180df1b8600dc09480871f6e187489c81a91f060b3c0c58adf1f0e0f8c7d2809b0772280a043c4ad00d60a8c2598fab0f0a) (q (ReplayFast.packedGroup 6 0x64e08a8192a4831c543ac9240a47b018c91e4d9d87c6367228ac65f0a2a49fc15047dd8cbe1f7401e538983e64c821a5c34b0686036a9c3c5cb0c5d380e72783551c054e160258082a7071a1c2f84d7f87ca35fa9c0c4a121414dfe32490c508e14df61f2874ca6f71afc20f4d9f9b3e4c128c6c08102e606b272bc36506c61c6472b863724c211c48c69126a6f33db478981871f354dc6185830906860be23fcd06f20423d343fc9038a35b024404791aca607023c04a85028cc3198479493031e7d4dbe0ba815ca6db05d42d2536582ea0e929b0d10f21ea12e479e535f8b1e42822b7d1270add4d760b783a49aaf05cc68686ef1aad4d6e2428648a6b30edc94f53578e3220ca9aac0f301594d4e906809697430f8c1218ba094a70fc45295351842e103a7cec48b1f394d3e2af856322514d362e991bf029247129a4c63b04f6192a12dc25b05f14d1e2a89276a41320dc04b4dcd818a29a2685c205225133d60f681e9022e3732663c05902b131ae67a8cc71a1530d661a8c6a81cb159c232404180820392680c71b241117ce2f98d00a687458c20e52f5829208f431481e3024a16026d7c29125e935e61ae8dae905f17dc6bc4449905e11229a0c1491ac14cf623b85610b094cee104933990a2092299ac74503d946b605f80c923593d9604a8f64a66711244178096a663147c303532f8dc219c294bc1c7252d48e63a6923903d14876061921ca6570fac2065329841a05ea993c20d023a05e2107c20f22513f461ea81e903da0244901811725be016404b8f6588b600ca77ac4ef0c72116c2f14ee99dea3d947e88ee8a643042c0b44ef59dea3bb40c58f829deb06140c38ef4a63b0cb417c5203806200b439d91292406035c98cd33f012d4c5e1d283a1262b084c0bd47738ee60daa086c31902194c4e0a381aca5eb0f9c97a51e5a3ca16fa988d1fd0b3d04361e9810c8387070c0f38207024d4c3e3848d46986b30d41f68be2a60b0fc420d4e3186ba38c2981c4b11e5d4bfe2e4856d038e4bfc980d1fd0b7d4bfe2e492ab0b7613ac0e39156a5fb3fb44008d46a5f707142dd52f99f363c4c83790390f7a3fea54eca9d1ee54bd689992e925e92e3e38c91270de12de65bc8b8ea5eb04fc1bc4b6787e22d9a979c3a525df0484378456f8e3615ba976c64b0dda18e431d837d25d704fc01952e986be0d840194f9d87ce11dc7ce512786c6449a94fc06d01a24a7a973c215035d4ac62b292aaa24f0d9401950718a3e15127fec6fd224d08e637e82388f6f01943db4f9d82aa388a676d2b1234d2fde81d8f1520e23e743de8ffc971f2fdc1fe8b8e998f177c6764cc5998a331a972c5d9199d388e711837d06be00ca505ca0b13fe17644f751b58ab217948da52e38ba6447401981410b014b8638d91c0a5bb02ac46b52db82e60e7a96acf1303763d32969c14706fd4b4637783a096db0fc41fa8b6c953b2a747d24417a11641bc20b8ffa99a30fb45384cc7998e17946684a9d830e3c82549ca93153a179454a4aa195422fa62ec8a9a8003019c0004b8197d20ff45c04b7987ea0fc45bc52cf82ee3562963c5cf1b914b0e08c811b0de13ec60988fb0a57f031c06b8248a57b0d941d052bb8416181a959c209081d4ac610581e6a55b175428152ab8b9216e24b6c96d0bbe259a953ce0b133d4a9608b81e8a5430fc44a2529f80d6033c207839ea53702840f452978ada16ea2fdc5fb02ee16a2680c6ff1a014a4e1f480ab05060c22948c015004a01a424a84d691cf05cc1db88e6a51f14045df84e322a549e6013927889fb35cc27e488d8b4a22342cf528d971a29e40b18c4c89fb173c23c853d0fee161c2b0850509fa075c8a9862ca5171b842bf528984da0b6a760c7071d8145fe2f2917ea3b34764390528582c63e6a941c5d7088149f69318376a4f70fd420c517f8ab245fa93cc01702b246fa921c759248549de38387d70ea139e673c8752a4eb0fd44098eaaa38f1c443ac91c6a4e714fc29c80daa4e3174c2c0526f9da244825e2c21b178904360869322a4db1c5c37884998c7a12628fdc63f23f549a688980329d8320fc89185590bca16543aa815b1d814996383816308821f5e3eb85949da321e443b88810ec620fc3ca8ed091171bf44454beda6122fb444848eb91d621da931c275050a00ca930c719055e497e31e8670a3f31c6c8fc525d8ace36ba3d0c08109ad1e1e3d087868bdf11443b685eea4af1d8c6c940a7814e04da92ac16309423eb291fc75b247d494e1a9925182620db2927c1b303cd363e6c78754a49b0f2c8a6524b8ba626a2924c3c51d41491e1e78534952717742ef8a92a4871a442f85241877614a291fc3cb0e6148ee8ce8d9f9b3e0db291bc479224948ce00d802d02b148be348824aa45b17643084e038262380a915c1e703d2489e0288158a44b031c3035127a24e1c92424c7011091487606b8544a43704840be521582060924908c0d70a913b466c98ed10b29482e14385e6a413159c378520782a20a441be52058bbe36da900c05503d547fe1dc8534a03b04c480e51fd8a4613aa8fdc2a90ce147e61db91c0a3ef1c6433851f5879206c28f9c225083d470e38191c3048945ce8b98724a3e304c454251ef803600c424751ed851217a28f5c4750bc53dd68ec8f750e41231e2ea80a7118d12262ea801d014e) (ReplayFast.packedGroup 6 0x249c1a9838b1e423864085841b271a115c9b4474b81a6033c38d89010c0e1ed2190ca0702ca1bec06980cf018201b403482490e9622d4006876f13321c6c4c68607064126663b78a070e96059445a888b0182033c124871f00da0f44732897f0e2e3fec1128999114640e24bfc98d07ea24f23b7c74b019e22d40b280c104921bec503800d01a6033c2c4860700da01a44ce8321911608e419082251fde403477b8ed30a32228c3b748b58e96059445a888b07ea3d2445649018e3627ba3eec519049a1f723a5c165140e1bec4d3910311a1059637d8a07120225fc7d7874b02ca39444fa89ef13fe23442ac912110f221dc44091b7107e1e542ca8611030a4e724face5102ca034c48080cf0c0e1d2c7d78a0712fe1ed420a86fb00da3b44890888b047221dc34a8321107e27d433791d722fe3d8a8ebc00d0d1226ca4fac88b04720c8438f84150df61c741c08f630d2e27d27b1d12111021e5443b883f10f246dc2ac88490c2216540af818507de4c8a768ced11e931c6474888ca9da322b444583fd116139460698901019e181c3a583c92161227600689b08f6b01b482d90f51146279c38c893d0ffa222a0b2c9011f5e25fc37081650b8a1ed44f79121001a21e44df91b727411ed60b280d31202033c303874b12fe1ed4006888b0dc21ff449987f712691ff6036806b20b60e147db47b58e9625fc036806b1eae0fac44546558ff625b20b2d2f10366034c48080cf0c0e1d2c7d78a0712fe1bec035806902ca195438c87b5076622741f58755111e08ec3fd81a712da04a44b3883912c51ed6036806b00d2008400a815920b63edc79e90f51ef6061c45188ca8cab1c7c036871d0caa217411c86950cde1a044eb46558e3e1c740368655001a08e44d886950cde1a044f246558e3e1c7432984150df61c942a8887910ee22047688763224620fc3ca879322de46f47b185930c1e184422781f50a321ff20b2c71f082a1bec4f789df0aa219543da871d1e92255c32984ad1ca21c9487d887910ee22043b1883f0f2a45bc2ca85930c1e113c0b2850b0ffb03bc1149235094d1ed62a8889d24de234232ac5510df60fac8eb87191452260c1aa896d0ffa21ec3d887b50e4219542c952f181a6240406786070dc217242dd489d80da01ac44e5221801a26c44e0c7f7138125b61aa83d88e971d2c1008faf140e25fc48086fb0dc2282c99589ef001a3e8c4b6835524423ea470c8129026217244e9858508f22702910c3550b561bec035806903061c9470c88790252042c99087fb0f46488411d81bd034e4bc41d9893ca657281c2ef897f1202282c7d786df0dc200348908fa310f246dc3b18983260e0fbc13681290b924e7c4ef916f08ce178c50f474b9f5e281c4bf89010dc2282c99585df001a3e8c3a593a307923ea29d1d12110f21d8c8db8e4f13be17149d0d39d02524e7e2c2847913a14e761f78982a65724044bf8faf273e24f438c89e713de282c50386fb0e4a21e48db932b07663ea44b683ef025204c49ce532b80da01ac7cb8f890cb64caa9cfc9ef06a624241fe896ca73b35844e94fbd8d1e244a7d7c97f140e240448680d3019e01ac30389270bbe3ef47d7939d1152058c85183b111f94e76036905100d63ebc44590a3070a0ecc47e4fbd940e240448689270bbe034c067860712fe01b482d86fb00da228c48b871911fa4e6c2c68fbd0cee19bc34a82389f7b01ac7de86891135228e32f88a2a737222c1c288eb224125fe4808a0712fe248c4868e9d0bbe249a965c0e7045201d69658074937b1a3c50d47518aa201b4035806920b63edc87a8751111e224c3b187950f2615cc30789bd2593119c872c52b09a51d4637d87550ea20e1432f89530e32289285bc4b321c9282e5038a0b0bbe17744f04fa991a2177c45f497f9202281c006897f1d3a002c7d1c9b10bbe26fa4bfc901216e0ec44a983c9119a0d4c4bf4f8b80da01ac7d48f8b0cbe3e8a4bfc9ed12a6058c503800d137a1bec0368a351bb21c74344866f0d2a1d4444887a907160ff44bf50b79202281c06980cf0c0e37648584f678d2e42da6ecca350bbe27b24b9c93d0bbe255a480c6e1120237644b989ad8ba215fa4b9c901001a25cc4d64dd9801a25cc5e2c9ad001a12144da497381a6033c43a8dd10c0a35c423f89c692031c6c3898dd10bae25cc47e8923124e222c1fe890092e737442eb87170e36281c6ec8bc51ece28a44a4888b07fa25ca7b3cdd10bae162420a86fb00d601a496490fb001a3c4c7b38f9aa59337442eb83c91d2223425e2ca071bb237442eb86fb00d601a40108015030605643928bc51dd1376638b871b0e2628944ed92c9273623340988dd8a73701ac034823b03514b260358069004200540ac8f71847647727b3c0e703e608a43df92c924b201d400181689bb3254c51a80d1019e01b44bf841307de0ff43f48f671ee2448c32f8dd8a733175c6e8539780d616929cac5d723354e4e0c2841aa07701b481a858f20754e46036806b271f1bb436f83a48ec30d543b0538d81d2039c20e532b80da01ac7cb839f0cbe4caa6ddcdbb00ed4e2e2a88df19be21c829c4c6270bc5218e1f08862a5a706149c452ad81564ab294bc3e725a530162e98c04a4c31a24930520787ce481a3bdc75d0ef512ae10b84aa8f831d643e0482f8b8620ba93fc5c9252d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c40f483d876608ec0ca4839875646ca40fc3ab12f11ff68a9859e8fd7016c7b247bd8eb217c23b7d06123551d4638492fc8e9f1c2449b919e8e97081404881031c251cd603093768cab1a842a54425886210943a6458d8caa202a24ec5c5093914261f186f714dd12a681c83852115115e074807688531c044e143958bc62322190c479117508b6036884a82d31c1c49b930882cf034c0678607140e0c840b38168830f3ea474e416980d601a40d693791f5242c20b3c32101a6033c3038a0700da01ac1ca822d0dfa46ac43b912302d2177c9848eb121ea416c7db8f7b0ffa0c742c688a3021607fc0c3816704ae216a0b4c22d072a1bf419080d3019e181c4868169141635844e98429117e04c422b4429a356220c3cc806b00d206a410d823b131a4c144b34169801a01b4035806921ea416c7db8f3d1ef608e444588a30a3212a408581ff030e207c8ac8168845b0e5419080d3019e181c0358069045a24344f68e9d141635844e983cf117e04c47b08ee9019e030403688bf049204c421483b51ee61cd47b4422d940e01b4035806900be177c3838e9d1d6243d482d8fb71ef6228401b858d030e042c46681a9043614244ed8d6113f6184442a8853108e448c12b9117252a4c2422a874f045914262c687070bbe184442a88530ec6448c12b916f2612113c3a78ad6872b0c840358069124e0e540d4821b0a120f3c51a4509801a26fc4f78a0700d2448443c88810ec61e543088a0b1ac224bc4ef439593de281c06780c100d601a44688ee9043609241e58a35224221e444087630f2a393c4ef8d6114161842190c1290642249c1ca800d137e142451a8e9d1416157c3fb89d08a1327bc38089c313050e5619089ef124e04a44ef8d93107a1e5c9ce43218252034c0678607140e01b40358021002a0c840ac8183072a177c7588e9d20b63edc85881a12022039c0f991510bbe222c41c89da872b008400a832102b2281c09480d3019e181c0b2890d13a614241ca86c71bb235bc1e785c901a2033c036806b00d206bc0e585bb0dde0e94208897f2115142650583959d3a1b1c4f643218642282c74e8395121a27b437e812908af270c4b343958642282c06980cf0c0e0e5406980cf0c0e3ac474e80c100d642c40a488cd1f6e058c0c489530fd640421cac707140e01b482d806b1f6e43d42c6939b1d6205241ca818901ce07cc461870711160c742844395940e1c1c87d432181a6033c303855f0b8a16ec19083951d62115c0358fb7180a072c3a888a888af157c22b874a8ea30624808474b9d3a3d1c3fb89cc88af3ac4383855f0b8a16ec602806b1f6e04a40e59011031227521cac55f24410c8650385df0abe00344e08fa282cb1d2c0b2832108ae034c2c480cf0c0e3a7451a8a07072a1b84060875113b6301446682491d591d2e0b28321072a115c74e80d301a2033c03689ed0e361c5c4a98a25146a10441fa90c32082197c35690d488af05941908395140e0344067806d0bae115c42c87150e221c4c208897313ce27bc1fa908b21864104396865b21a5115e1908a070b12376450385df0b120594190839500da1c44514800d1f46115c34883cf2166428432d903888af1c5450385df12ae162406780c100d609247d4822502c63e0a1caca0713463a743898456864305941ca83210bae281c6e88457931a177c4d343958642175c50386fb0dbe1b841ca872510f246dc3b184570e964e643b785d910923fb4910826d13a6091423385e313c91dbe22b8321140e0e5400687bd12024e643a586fb0e4a220c3cc88810f2a21e43b186e100d601a44f0894113660d4c70c81290352281c034821b083630143b7892fa2de4b2430b49019186177446847bd8642115c3a586fb140e0e5439288830f321c7c0b2806d00d2060c112841f06720f447678129251219ca3a5c71b1415115e2e486fb140e0e5439288790ff60c842eb81650dc201ac2dd81b30e9608943de8457120216844b3490187da25b222bc16506420e5437085d70b7606cc3a58a07044a1ef41c0871f01a2033c48083d1081222c41f684569203281c19083950df6059437085d70b7606cc3a582250f7a0d4c70c812922b51ef650385d70df61c9443c87fb0f7a177c4ab935911a11ef6424871b0f7a25b44b3484980d6168449e47bd8e3624041f889668e971bec503872511061e6420f88810f2a1b0430b439586420e54493445780d63e542c79086872b175c503806b0bbe168448643218642059406980cf08ae16243a58607133a0e0437d872511061e64036806b00d2212420d841904360ce45fb839520863c8c3de8fa6909301b403583eb0f6b0edc1cf45098e4a22043ca8877107e21e442385591092445c3078595011214248c1474b8e9624bc4ab87b5111524be3a5892f140e1bec39288810f2a115c43b912310f21d8c00683210dc201a422089bf180a277c8b7860f08ce14ac34484d48ab7042c2ad8594925f1c7c22b85890e3922d634789468edf0fb44b1474b88ae0c8450381650df61b843a58c0513151d2e4c3872511021e5443c876300d245bc30784670a561354347899688af05943a58457125e269c44583fd12b5115e3a580d1019e059419084110df61c9443b912308ae1dbc4ab87b587e224aa3b7c44107da260a22bc72511061e6443b87f3001a060c034888b12ae) (ReplayFast.packedGroup 6 0x24c4b088fa802f0bac00b8a2c806b3fd40c48f94802f00d41e78016806b037c01a867713ee032c0648091082201844ae89ab12620ff47e440618cee194406f867713ee01bc065802905620b8c19c82e104da01840648411006a0334356808480c324640308a2a81bf00d433b89f700f2033406580c9012a024438a90090772269479987430eb21aac0e485bd03f2288c042c67b1466025404780850126024434b8fc71faa3f647a28fdb06320fe428880df0fc507e604889ab133626544c986970bba3f8a01ac67713ee005c1e7803513d226ac4ae80cb0192103c06689310a6a0ff4389844d0c12263c6448992806b032c0648677002e27dc1e7840f019a00d40fc890307e214d4389844d0c12243c644891083f300d433b801700de27a406580c90cee27dc1e7840f019a025404980290a6a1c44389844d05621abc30482e305c20ce413680610b821f9c6f4885f21ae16b44a1406192ea252c1f8885e806b005c1e7867713ee032c064840f13d226140308095011e0214049801f12b20fb484490871f2a41947a584b90a2211540fc810f01be00d46dd82e90e69005e33b89f7019603240478027002e02441e98a2f03c61d140948159201210244ee92951b6a0e2c40089591252234c4f8898506b20fb41f7870f02c637ca400c8010192009c0bc88b3125a25a44b583f525912006064802702f2200445588c5115e23041f785e5191a1fa2400c3f1100223fc4a1893f130217940c48fa690030fc440089112592243a400c70907de26043f481890fe6351a1c5c905116e24c44ae89ab06aa0fbc40089dd0e120ff494a838b1b6a058c4c743d38cee27dc06680cb019202fc014824913161d6480489f90be21c4422682b10c1225f41e9498186aa367a4bec97d12a2288c4d083ed1301289e33b84b91d7927e606580c9082127de76489ce93d31c548ff49a58196032420749818cb6430a1e9c0cd0196024c04887110e261abc4c09051205e410c8318fc507a6195c4ba4981819603343578981145627dc2f289e8930302543f3905f0122195c7e185ad13f10bae1758e1692ab066c23d93028b83170432c8657205917064aa906885d70bac33b85c11d9228b24aac65b2061170650c80cb017e023c049834f05062212175ca190cee385c2e0863712aa219c17549558c6e219c06580bf069d170650c8e170b823bfc51145c1811e024c33b88f710c6219c14182d30dbe0c243a285c1019603242048029056225544d28981144e0fb48194e179432385c47b4eff81960334357802905623bfc32d8f02a593058c2f28fa69c2f023c0498e168ee31b8c3b8444d812a0244370844d2573170c2df4f03819603343568f029bd30f4c6f44f03819600a41588f030cae288a957c6770f794a5606680c90c0a262c30452898e86092a4e7c08f01260bac1f089ce97f30f845fc4f33855e19c437683a09dff3ccc32c8efe9bf309fc94b46278ba212143138d3896df0c241858b6f1bf149be1f480ab038e0714019926f2572120a937c343069613942dc86a30a0126462458990a46b18ec13d8d38a44312147c8c4c31f224ab28fac3e504fe0c0a73cc3f11cf24c128f1c2c5034d20ce07d8dd486d71b5c369883284ab093412a836aa3af1c0c9578fec9d9f13d407c8ecea367090c31451978476112a8c6c2d70895461e18f83111ce5460e188829ca2ff13dc24a42f785ee07aa8adc1010615423e0d482d903552d7e1818b10968b08ec8fa4ab1876e4632451c8a31a491b6636986d9272d2a665a2813115312a86558813116bd2a4e5498aa1154d40f681e8f9f070a423a7ebc3ed223610641738fd694df1bdc1f48a6e909b006c42651598ba212142bf456f8ade00ca804c7152011454616e82df01020f423f1c0350e690d5e1ab836c84df1d041819332849f03a4187824f00720cfc3f1826e9fe303ac0738ff09da33b449b151038aba1c6c0b985a48faf1c1c3eb87549143174c450404980924d52876d31908b6025a830ce110b96416e02c857ea0a727f48cb9148a09b149c9b34979875a25e2819d0870cb640ca820c31d054140d637092d098cf1c5c8fd925f00652fce6338bf307fa2e2a3cec5190f3908660fa80ef04310cbe19782f8a01b0ec47f7c2af05b91f9e3f3904d0cae414a3f3c65b0cb243b21bac3df06ea112a3b4c7690fcd3ebe78981891f353e0e78381891f253dce1f192c69ed30f8c0f44f6384ce0bca7b0c5cb0c513d2670885cb042a16042b1817a9e471aac3364ef78c8e2632768d373067d3b3e28e8546972f1c0c3808b969d63030c06b85469d5b04840c04ea18a3a461a732c0191cc90f661ac83d89ceb08540bf4237849e08da732c02f09213946018802f06ce2042709c08b061e478a706c4f30a8d376681a8385210d35e638a83b91d4135be07d820704912fde3ac862e95af18dc33f864a9417469c10381e69413047499449fb809605624fac0fb0491279e0bf817d0186006404149e188b647f24eac637141127462d982da9383065c4d3c11502f9268e0988e74933b05cc0d74999a4be449c970498d80b60a4a4c5c759049525fe389853492f70f14143897f06ee1d144bd864a92ff1bb43254963a5d200cc09d837892b705546d249378df235e2480c6970cf23832451cc2507fa2f2a450d11d0afd216e2038194903f0f7c40f485987be)) (q (ReplayFast.packedGroup 6 0x164c10c8823104119463c98b310ca2002c59546518f262cc408e86810b1217fc328888f11261d8c3ca8e2d0a563a9a328cb63023a2d4c902930916ba38cc1dd86509d4f387459d916f08ce3eac2684e2d823a183c5a94e1d9ae211fc5ac4793823a1a042c485ff16a62d8c8ba8b610ffe3874449879326822cea70ec58916c604746e38b528fff04745a98531079a1ffc449920516ba19fe70e867f16b11ffe08e87ff16a5253624085828d032d0c5b1811d16a62d647568b611d4e19dc4a68b5d0d0238b2753cead16c22d8c7538b5d062e2532753c7170c6e3954753866a9d5b1c4c756868d248d3ab65b18ead0d1a2d746db88930f2a2944389811d16a617c43ad8b2b1f7f08943084ead8e2618dc33f8e551d4e36021a1c875167504761a18b611d5a2cc408e92429d5b0d0c5b08fbf1fb60f3c7568a509fb70d0c7ed8b609d5b0d0c5b08fbf07722c84256811d0f7a1a1c7564fbf823a0d0c5b08f2b8eb214a208ec34316c21c4c5a18f2b06862d845b1871116ba1a5c0e78713023a2d0c38a8b211fc61a447df86a102c60f3c5284fe38cee3f8c36f8b5910ce2af27f1c343255e2d827edcfab13153cae598834316c21c445b181cf16ba1a5c33d84a11f5643fa756cb3116ba2d0c08e92549b0f0d64492411d86862d846c382150b9e3ab4017811d022a3cac2e7834316c21d64379874d07d22af2795c73b0e82454c0f39219012d3ab60bd9241030121c675688710b0121f63ae85cf07c621f45b34c318d1e30c2475c8eb0e410d0e5b18f451b0e175c8cd83eb164e0fc4595875d048627741f182430b9e361c48e8f2b157a2cdc39d834301564a3c05981e88b63154c4fe85b11fb304a49274fd58d2e103271dc47b11331a3c44c4d879c76361a7e4c68f16e938ee5ac8abd12322d745b1875916c21d745958e3b07e22c9a7e3cd390dd645627e2c2af1ead361e6c38e7916553cae7958b589f8715742cf4f2b8dea2af47958e049cf3173c8d94d8796c6361c73c86771e8a2d842f887150e222c845ae869724e93d167a283169cf3361c5b18e7916c21bf439188830f324c145934e799cf21c449c14e799b0e2d8c5ae86970e0a39e45934d878436361a7d5c68d16b13e9e7248b589f430f3c3504f4b96ba3d165ac891915793cae2e68b36986b09dc61a4a7b94f643ba328c6850ca13ca61f083471f553c0e34b8d36806b00d47844effa0023e840c48f189dfb171c27384750a053af6290854a817b1f3495180bc8fbf146432f87de9d7318fc17c4ea1823e0d9a733c101049139362d281151119390639d8e66871b058c1c64e2f8d1a3b2222fcfe91f12062477e41e587be0f041bb86e30a51065e2ae8d450afe0164248802f08be116c2cf85a5042a065c96b817903ca025c3e24e17a3320e226f9ce0b235537a64f8866c9b8f2d0c5958b2707e24c226ddd017203e0e147c24db58eba1d326d8c1891c992dd623d85e88a47148c5ba4dad80b23c142494d9f805a00c48f78cef0925359e02c886c987b0fb41fe8c3c9a8f0a9c9704d298bf21682668c3b719a1346e03d81ae926f0d7449b92689a33327414685e29a13359c1be4cd18e2e0abc8e081730dde1692646c6950cee11625c1cb6d170516d66358d28870f16d41c34c8981021a241724c4f8da61b747024c4987864a5a61acc9d0bcd30c69bf90c5193a11c48f64c138e2a14d25f9cfed232a3aaa5f7c3e525d20df214bc487052d20e61ef881f00ae20e25c3c3e903cd212e157884a875f0d741d792e096f30f9413f897887570f7c1ae881f07564c6c2214b7588b64ad25b8c21122510e8e37086ef0745199e250866696cf1d741f18d1894f7252c25e8f2e862f19e45ae4109862e0422532c105228129567d78ffa94a715748ac4a338df24df2516d2f7081d28ae36f8d0894470f9c6094a19842e181a4fcc4730b0527de060905d02061fac28049f18dda1b7c1d049198506275227bc4f72285234e469891907ea0ff453249dd87c6111a4d5c743266926961ef8838933701547b24995931e38142a5499397920652410c50b095e20824c7c5470b9a152a275c4b91b590a6e1c2829a85ff4ad427585c70b75000e0c481f300060bfa4c2c26705f125f6279921c92eb084c0c0496b823e4bba4b4c8111b610426045810892c313cc750495d9a3625b20b6c16d266e371a4acc3e9014207b24a5c94b1e5212dc871494b895e12cc79b4943988a0fc4607493f97e630c41f68bde92632f6c63183ed185924b64968b8907fa2fc2496c3f507e22dca494cbf307ea0fc45ba491991a6334453d48d391a6298a488cb791869243e5c383fd17dd24162e492fa9207081c0bd40618116018247fcee11d6a197c71e48fb80aa1bd437b845b22fd23de47b86590cb63ae247bce410cae38ba469ca5314a923161f883f516e1230607f9384916f0fd45b348b3976630441f68c48915f30645de83ed189d094e11282530c2122ae25b84af1e55217e25d90ee9003006c01884928fcf157485446af9b164522226c1550899005e50c801711ed170615782e2802f0a0c4ea80170cf2288a226c3e70ba646fa1e9c147237d0e2e14389d48633023c049896085d71744242930285d30254047850083f31d0c3a291ac81bf023c04987450611018618c923c802f005c33b806112f62862042c6e30dda19aa030c017011e) (q (ReplayFast.packedGroup 6 0x106a3dfce0113f9176e1f6923a8b1b22dc60143d984ce0c120eec58d0835022e1f68359223e373c4848879110606140fb810b25a61fec3cc925922360f6420c87bf01160c3c41d80ed03ba176c1154b439b4e4b4a59dcddb2322086c3f4862922464a0a59bc08f06092cc620d9163133d2cae136865c964f09cc1408032964315746bd4aef8836202c40691b710f6315a093c127093129ee1f683d894a30ee46f7497b8d1a219a4bbc1651d75252e37185a492630c3c176492d925a24c2490c1651d351b6e37186db0dd21bbc4c2432f8dda1b8c37486ef04ce4c34197866c923f3d6c26f8f3c923b0ff4984491b8e061bf45de48ab98d63472453c13d029a00ca439c22500f10a6e18e829a90a71c1c6a64843896a22aa3f3c6f70fcd0dae344836a904b082c4bb469d805a1a72411c44d26992086375932e902f041475e47ff8eba39e23efc5cd189d0eee1dd8c128893487c22447d7878637e23eac0e91fe11f1e0cc8d6e8f771c5c92f479f8a4a49aa2f9c71f0be51e4e2ae9060841b08348f4478f8d1a25ea3bac6dd0dca19c40e7476f8b96161a3b6c3e725d91ce61b292f28d8b0f849b84515863e145234ec01925fd1a6e3a08fd08d33173c97a46818ba63de233fc0e91769194637c8e308be71bf42f945fb8e3617ea2fac3632225156e63c8c830bbe32022aac057235100f60d188c0800f093401e87cd0eca155c2aa800704e1155e35d906e8aab197c3e387d510461f743dd84b51e260b5c859452f8a3a3832252c76504e1108e211842f0e990ed618f87de87131b8439c433b929629ec86e43178b961d6431241e582a6050424c411d8eb6079203cd30522c646aa007cf4b00f22cac08e8b530ab6086c18b821f0676089c007433b823a2d4c03c8b2b07122d841da8b371c6a21fc3ba833b0d361b145ac852b0a622af47738b30862f04745a9838916c20c5c59d83b5166e38d4440879510fe1e3c37f852f0d32183c55e851707d202ac33186cb18a1003e48d891f08a21db494388170f3e4a041c48b61076a04745a9807916560c5c59d8e3511021e54252800f166214c430b8b37157a089452885f507d202ac5a181358aa23142007c38916c20ed408e8b5300f22cac18b8b3b0dfe12b42ad82250aae11ac0078555026a37c22abc38916c20c5c59d83b5095a38d443f878f10f21d8c37f80451be2364c36588730cfd12961c48b61076a04745a9807916560c5c59d8e3510fe1e3c43c87630af245bc2b986cb0aae155432884a50cff126c5b1465191021e5443f87890a62131c30b8037044a04d22fac3b507122d8408e8b5300f22cac18b8b3b1c6a2cc455e83e910f21bfc8ba85d70b1221dc8918763166e366c055812918a227f42a78d0d0bea0cf4590455b823a2d4c03c8b2b07122d841da8e3511021e5430b86ff0d823b4a1dac3891e8a2d8218bc38916c20ed418b91cb114e2d621dac3b516862cdc5298b58876b2cdc1c48b610e020ed45ae838916c21c844408795023a2d4c03c8b2b0ab6185c55e821b044a366c0a48a508ab704745a985310ca22cc21dac11d16a62cdc1da852b0a622cc423c84c315790ed659b838916c21c04390887f0f122af41da9115166211e47c843b587122d84380811d16a61c8455e8879108e119c95684db222e35c45a6438996b22af42ad891916ba073c33d8b630d2e1a3488843438bbe3a220dec3ed1b0d057e3d4838880f304745a9807916862d8c2ef815f16c22cdc0de845904471acc840415f966e1a04528807916860d0c5a6855902be0ed41118b2082bf19fc03c8b43023a2d4c5b187070bbe057c5ae81cf1ecd1a0603c8b4316c604745a985df0ffe002c5984343868646bc59043438b8e01e45a18b630e0e04745a985df02be0e040b182230a9e16ec6d58fb6844701e45a18163023a2d4c5b185df0fae0ff45934079966e01e45b08223037b06f418b4223957a01e45b0822307c62cdc5b1899f10f21d8c42388810f2a0d0c5a68565120a4ac427385d50b7617f448e892101560d2c421926e86871bf42ea811d16a61774308917504362cc42d883428ab7156c598443b87c60d3411f844a80f3002c34e875b0de62cdc2ea83e30b1204745a98b31247e2cec03c846716b21d3421d873b16ba073c5b18b4d0e0a1a5c2ee86811dbd01e608e8b530a621d6c37985d507c61dbc41284c700f22bba3b7c763048a35ac5a6469d8eb619dc12546858bba3a22328cb591c922cda2adcb590d1e2af47358b3684a71544380872521f621e443b88810ec620fc3ca8d9322de16542ad860f008a07cc0c2813501de1e7c9ba42238bae2d8c37e815e8433450428f80c30c0d06f67d391ca82bf08645988681023a2d4c328815f22ea2d820afcb31023a2d4c2988a510b1217fc2d58b631236247c1298607018607bc105821504224d2c8a0900f1f663f74885822302be06f434e869f2425094e598811d16a614c4293851f21e62d746e18b588433194408e86810b1217fc5b1821916c2094c70e8b3a84a7154408e8b5314a21624129860f10ae214c3d89123230248145908b5d0d0a3b246e34253823a2d4c39d8b370b8e1b0455e82531ea62caa328c11d0d0216242ff8b630f262cc43288b61043304745a9912111021e54307811d16a6448443b883f04721a7c34b869d17da246c48f8b371ae62cec2a8876f21f6) (ReplayFast.packedGroup 6 0x1a4890887911021d8c3ca922d128235844978938806b09fc16d4001932e01a40c68075006a0004269853d117500060c68075132e000419088bc806b06340008075117a00d4070815512ed00d6067807501820924503818d000222f401a88cd130e22fc0b3912106d221e405787fb115a174c0aa83e703ce06cc53d88b080eb01d44b28a070002374c04589d32242220c3cc88810f2a261c0c6806d00d601a40d790a11f363c4c81c821b0b1e185407588190835022e4b28dd3140e01d4000899700da01ac03485a11bf2210c2eb821b0252051c48581650b4a0e2449c870306a646448dd87ef0cee1e5426c852b0c2501d600080351ba6276a000c035000201d4491818d1b9e2332000c18d130e01b403580010116087c1f5839f115a0fd4468421f843e22fc89088830f3221dc8918c1f112e01b4035805f044e23448de8ffd045617b42f5938d10820c7c4c142278bae222c468421f80d637440ae85d711a232348cd86791195022e0008965140d000603a818d0002022c10d8df9015f01ac036839f07d64e441c483d51152194445f8bed11a1022e30580cf0182022c1248ffa811701ac0368001073e0fac03a8987015e1e9c60f890c8003261c1c18001011602bc6d2893d0e4a220c3cc896707da106a057c06b0b42210c2eb8129197d022e00083830c16261c0c680cf018201b40358069112e09244568f811fee3fa47798703223e0e1487d88830a2e08043cc87b7083900061c18987031a086c113821f1bf222b4381911f10f221dc3b191230fe60004458808b015d00060c688ad132e12b44c380d1019e01a42ba86cf11a210442208eab0bc20fd48b88f09063e00048434383831a0344067806b00d244842a888790ec615d409483830436069c4568f9b0812117a1c1d12110f21d8c8b7846711021e544cb806921ca185a03ac18d132e00d44c3806b00d224ac0948075035a0da40b288cd02ce0e0c2eb80af0dfa2342057c72510ee448c05788d0870701ac3bb85a9070622b42b28f99118609b48e18467072901d6099812900e9260e81d8f88845701ac0348eeb0b1e3c32057c06d00d6222c22083eb015d01d630584ad00da01ac42188cd00ea22fc6e8815d0bae234464688cb0cf2466c1f583f5015f0e7c456407580d601a438091211f363c4c4418799015e07cc0738075045502be036806b00d23b4c20d833907d602ba495c6c7125525960358069100924ae01a8997031a12b40358069119a06bc0d681d71e26137c7a64805847a06ba0c6c06b00d2295406880cf00da01ac0c68381082212a62548f9a831b01ac03493790252086c4c3818d253e23f44ab898112551eb60c1806b00d2008400a815926f106360358069031a29523bbc06d00d60e246ac418d8df2060c01a83d5019e030412483e70b9e1ddc0c6880513d9063601a8e010eee276c4c181290436261c036806b031a058c4a9839f07d646843c88d92831b086c0c692570f591dde60d87770702033c10d898701a210444b2816313de01e44b34c1b819e03040c182490b9e0f9c37c83d510091dde06780c1030609242e783e70df20f543bb8805900a37423bbc9830252086c700898700da01ac3bb839f1cb20fac37d8c1a8eef369449e89390eee1c924c1c06b00d24de24b2c06b12ca3e541fa89829c0301ac60ac06902aa4de23bbc7771b25265e60a89969bf301ac8ef4c15806a3d1c60a89869be305541f385830dde0de260ac21b001a30546f88932982b01b4035839f27220fac006806d08363054406867710f647dc39286ff137137c60068f43137d376e0948d929ba70524421499780d601a40d78a5523c118860358069034e18848f0445fa11601b41c29038816b19dc89b4035806a3a0c00680b4806b00d4346845f12e700344da445f8d2200d64c380d1019e0304036806b00d21044350897f140e3a744b989971f520924112845f006a0e147c04997932e373e03580692625265e350897f02cd26260368dd2930f261c03489970d1e135c23d89889b9701ac6e3d0f90b1e3eea6b5cd6b1f493236036857d191a3dfa6e1c23f2535369e02c92009b4b1c04381893c8b5f16bc79c90b721e1210e034806b03590cb619686da8b5f16bc4218f3097f714c45fd4d778d1611fc2f887431aed35be31d82590c952d26017802116c21f644bc4b3f8d6e1b0c84248f3812223ca59ecb3d167e2d223d1c5c90f45217e00480968f4744a40f144b18962217a3b3d0e921ee12bc8844061821601822b7c71b0b4a057437386ef0add11ae3d1876708d5246e380891a9a0344742c2456f9a0215ba6b5d0d10b1e430a6a6d30d060d34f639d86f10ad715b42b54d1d9c2a159c7384d0d847a173c5c3456b8ad600ca2abc5572169049e375812680c307fc03046258c5e082c31249f38d1a402214dc3e513e505ae0ff838502d60a6a3c5c0930f152d5606180d70a952cfe5aa85e5167d320e87e8d2498ff17742ec8c7e9903382c39048898dee222263cc13903c5315e2b285a2989f0e1c34990b29827442c35c907e9807300c0f1420f83c607b42e4820e80e700dc073818b00e5300e6e5820c976b04142a54007a16a408485590a1000e40e25b1cf031a792d861d68da496bb1bbc2b0856324c6288a409c81312892d4e37186ed0cd92d360558f6a83bb06cc0ee49098e0a17743aa483b9c2e)))) (q (q (ReplayFast.packedGroup 6 0xef4295806b1ca615d42a6860f0c2e175c10d8faf1ba247747d4408b87aa172c18d403586de02d4045800100d2134c26c8467077a1a3c2ba803508f2271a01ac6890d1e00041de80350cee15cc472806b00d21c8443c87630af204a49bc88c88aeb1bec72c84968ae700041de867700d601a40d6812913ae15e43c888811c6a284228bc00100da01a41de82e2892f1c0c37f868912910dbe045836f00d23ef426c436f816a022c1b7800100da01ac034849707623d5c17183eb0cee1a3c3448a1f1faa284224bc49700da01a445a82df0506251a24bc001092e0ec446c449780da01a400a802305c60b6c347829286df02d4045806909b21a3c1b789c6883b00041ea8e0503190dbe03484d90d12134c381836f10f246dc1a9800100da00540118479092e0a4c16d83c9083a275a24bc06d06424b7424182cf0daa284422cd0a12072197c85a441da4a223221b7c0690e4619dc26c40b59436022c034868f09aa11ec4e6408b816a022c2e5800105ef1d748c5408b816a0004045800d1e8e0ec41de893302ce226c381855d06a6457c0068bc50b05022e05a806d00d601a41b7841d0116157422c81650b520b8c16d8621019e0304012801500463a3c2e985831dee191c24880ab05ee4b7222cc00107be0dfc1438972883b0dbc05a800100d601a401280151086059c9bc83df06fe0de445c86ef050e0cec2c085d109210dbe7a3841d001a04a4036806905c60b6c33b826d08b224cc88f8879236e0dbc2b9889a883b02d40aa8166816b3d1c22f841d0252125c006806d00d226bc4d882e30e0202d46c944979e8e117c20e806d00d2125c28b82db0ae70a1c4da451780023d1c22f841d092e0f7c03580690676077c40d83770dde252a24bc45f000201ac0348021002a056411d81ae88bf0004006885d07920ec41de91e11266241c38181311386257a20ec06b00d206b420e4459800201b40358f570eee0fac9ca89be883b01b4035806926f222e417182db10360cea204c75d07c64a62070c1311385022e04580e0815f02bc1be43c782aa288c3778582872b055451186ef0b0100d6000806d00d20d1c01a41e38f7a1b8430c40af8dde161203ac0ad03c5004613f8a2280030034000801100ea26d40068001002201d43448a1080eb1a0c34789b880230044068806d0cde034c35540118002003403489b909b2004429e89c8802301a400689b909b2135c06980c10a9211ec5084001878e01d41ca86530002261c06980d1019e1ab44648a1f0022251c20883f510263e2c0c480ae80eb0e5403a8a1a880325dc0b343c7872a01d450d869112e60e5603a83950d1e1a347a3439580ea01a44dd84d708f627344dd80690182136426b847b01a615243de86df10ce2bca1c1c353203908b686c90470cb6432203ac9bb045a1a3c33c865301a6034450f86ad1d221a5c03a85d71ba22792116c6790ca6034c06886a9131102be03680691d863c02038c1e71ad2078a000c001076e01c203acdcb08b101c64dd807500e202bc1c18001079e0f0c1368395045a1a544c3891317e6287a1caca1b142219e48eb891287070004167828311ca01a446e422b8cf22842057c001079e01c405789db0292174c6a78a1a815f08ac0388075130e034c060806b00d21c0c1c180af072a052491b81a9043608f42a484d90cee30a21cac70312160e54391867913ae24644ec4395930e01ac0348879110646dc3cc9191083e04a4427438380e2239491b88e0845701c40c1800d01a6033c060806b00d208ac472814926821fb48929237035223a46f1823d140e180448f85d911d908ae19c832100da01a416f868f138d01c6036806900e20ce411582df0d1e0ce447889c706430fa424b422b80020f0c136822b11aa0a0c489422b84563e6403a422b80020f3c05789bd00e200041e7833900da23e48a88283143506360b2806b02ce3a6c2d0414f87ea3642038c001078601c403a814f140e00041e7855100d601a40c6912110f222043b187951b2615cc09484670352308c269418d937a034c060806909b2135c2a4847b1435053e00083cf00d601a411e81a90252053c1158a250d12136429e818c84571544034912110f246dc3b191910aee245c233821f8d12135a0a7c06900d606a40948001079e15440c6853d09b2134c33b82d508ce1004329814f1469063650289cc80e3087c038818d00ea261c03585a10bae39f451a407180e2000210fc07513d61c0c4c3806b00d216840ae85d7043e08f40d48129028e08ac39186770afa19e44c38e7d145108ae43c8877236e448c8c88441124d087e2eb806b00d2281c49090fb028e213a075c06d00d2136416f853d05064a42057c3c3000101d600080eb015e175c424807500d2087a057c07500d202bc49e818d12a6087e10f822b09b1087e38086770e46087c115c53d1269087e43c876300d2134c233916f127211e449a418d879e00020a7c0d301a21a5c3569084815f00044ab80eb00d605746468e91129101d603a806b00d206a409480af029224e2057c0af0002364c3c88881224203ae1e78952815f01d40358069127a21242eb81a91d3a04a44a9808b12721b1c0a388fc8117053c4bb4075940e01ac10d8075127a21240ae85d71d3a254c87d86ff0c22252442b857d10f638aa03ac0010342086c503858900ea254c1e3816680eb) (q (ReplayFast.packedGroup 6 0x37f42f687fe8b1b16345be858d187a2f922c6c58d07da22dc5cd47dd9f4a3c840c490048fb715742bc47d9819e16023dbc70107cb1afc76940af87ca161405785630ac20a2c13c803286930d041a480d28f5b081c0bf47a58ba635842c08563006b00d40f547a384da1db23cdcfed232209b43c5c1290ed91dde7c18ff28bb70d542ed476d9b36406419041ad836206b4118818081170fa4045474b85c20b7402786d981fa020a36aca0914151a669938a0a8c43174c092c1550c421602038c5d30d3230140a4823d239218bc314805509f604940384471869a11c2000c0011a011aa6000878a8d470004479456f800215ba340c0011a7915ae000856a824f00040934651800234722aac0010aa918860008b5c8c2b000459346018002229a0f2c00103c917b6000887c8bc300045f745b1800234622bec0011b3d126600084988af300049364575800226622b9c001126d1536000925a8a7700044cd4517800225a227cc0010fd513d60008b8e892f000464e447180021e6a22fc001114110fe0008c66869700041a5443980021d2a219c00112c5109e0008c30883b00043b6440180023d921eac0011b5d0e1600092e286ef0004974436f80023e7218dc00124e50bde0008e2285e70004893422b8002498a0c6c00119dd061e000868082cf0004238416580021f6209bc0010fb502ce00080b281d7000435140db800244ca069c00101b50346000853a8067000401940cf80024472060c1471b3502d611e8bf6811b0d1c190408b81560c22036c41905ce0ce4241406b800249f2034d1a30c2d017e0008c34806b342c0f6402588e626b2011c00102a24baa010c02d1a15005608a817a801b25ac0bd4001801a008400083d51ee5003600080210eb63a742eb8dd1004600d40108e9d0bae00546e88023001a00043ad83df06ee1b8c5e1401580420034000811d12e60594010868d004238a4000400d800200841e58021002a01a400687ab1139003600680211d3a175c5038069002a01ac4d887130b5215944d985dd137d005600a805f00d630542c48025004201b40c38a0680db0004010875b002a022c02f40158b1200040b382430029017e02f80698042002c000405f8042017c006878f1369017e012800d0f5a22e201ac1650a51009601089651d3a281c00087a50c9e00d401285df143d00d60108e9d140e01a4759868b0c8e0cec7d14025800200843d289e48047008400083c102cd005600080210eb61a8400a8023004a0b2c346844b07c20a4a012c00100421d6c1ef91da8043017c00a80b5004a01b424a85d5000203ac010808d02b20ef4751803507aa01ac034822b086e2952036c001002a03ac05a8021011a05641de818d00da01a4143868f05c1023600083e3006a0d1c06780c100420054068808d015a1e8c0f6408d81a60234000803507aa175421940d381a2000401a834701d63a5445240d18002090c01a808d00be0634069806901a21a3c23d8ddf09b10346000803500be02d41ea8025002a12542ea8436811b1bd450a405f816a063400083e3006a03ac20a83d500da01a4010801501a20ef416a8439084e0ec4163815909aa0bcc8e885d50bd204dc4a384f50866017c04683851bd6352c70480391b610236000803501a210e4213801501d602d401083bd02b2063403482d509aa0bcc8e883e3026e13d42ea83d50866017c20a8df51b2a39b46aa405f80da01ac034805f1b7a368c6c68db91a8236cc046851101ce00dc0c581f5248a0c746d442f3831a01a401a80d105aa135400a80eb016a008400083bd02b20d1c060853d083903460c6803500d20bdc18d822b01a20b2c26b40d180020f8c01a8347082a0344036806b00d2008c1bf8f85202e3be4179818920363f9421681cb203e36ec0ce8fc08637000417b826d045601a41f1837f0df200d41ea806b14aa10b421f8d9c85ef005407580b50042056401a8001068e01ac0349379114902d60c6800107c60f5403486f70ba602d44d482f71be2059c26991390ffd0bde05a818d006a01a416a84d6816b174c37b8001006a0f54219818d08f211fc2e9803500020d1c0368069002a008c05a829305c2132417b8400816b00d40008347002a030405685d307c601b40aa89a506fe34fc0f682cb0ee210b449a89cd006a0b2c036806b016a40f2115c0eb006a00041a388a4844f113c3ee418d806a0004006834711bd03ae000806b00d23dc205ac287045500d60c68035000201b403483c905c500d60c68227016a00d407580c102ce1b6403484d700da0b7c0698549004611ec27c831a81d700040608021002a14f41b7815901d610760568ba086df01a426b806d05be008c37b847f0b960c6e20e898c844f063405a800100da01a416f82e304da0ec40068f4711363e64499418d800201ac0348f710cee02d401a836f0636117c2648497031a1c8c43c88470ec6000406980cf0eba090c3ff89dd0bae0fac8cd8517044e35c4304422780021ffc121806b00d2008400a81591dd2089a28bc0010ffe175c2e7824307c62c842fb89df0b6227fa22fc31b00020f8c01a83d50a2e117c37b85d31b6a394a28bc00101a60304204854a86df00041d8840903190c6e4de8f46816b00d405a800107be0ef43ae844b07aa1be489d40b580d200041de806d05b60a1c01a8a1b140e145c33b80690002) (ReplayFast.packedGroup 6 0x12146ba91588c9311d4324418d8bd211d40c6463f8bb2349a31ac46f0709170e2e1874c8c0315742d445f59906341a1a8c351074917ae06192248b2b1bdc378873f0b01026604c84488aef0dac01945758096161227acd5d111d1356233916e86a30d741c9817b022a0de20abc15706a1114e2e883f90b0215fc239860087f317442b080cf0c02121c2c342118c0e08442df418f8ba6063a1b5d05b0b010ca637e85dd22e5094e3c98491164108e65169318831f1bac0f2858082cb05d42b740538472063c029867918be19e41298d2e80a71c7c11c80530cfa0dac1948c8f15060abc37e8165165e0fe463a80e117fd0fe633b87bb0e36005c37b855d1c221e4c0f284f50eea19b2194c0530e36005c33b82af24c24d5c42591fb26de397401992d900fa0ca426b805b05bd0fde2fb902286d705cc6688387076e02044024351828600ca1a7c36526b9014e02982390cf234bc1a783e30eba090c1d8844b068e2c3a1a7c67918be094e12986a480a708e40c7867d00a6323c1a78c3880a7014c1578719002e19dc930836b1896318c622912106a221dc1fc8c5286d74984029836b07ee0abc38c86772356094c43b8c17183a0fe63b88ec087ef005c1a88253181d0dae11c805319c232ec23c853d09862c521a8c6f70e76157c1b585f501a3054c1c240538472014c068818f876217b2068c16501a22ca43c08c4a81a30594157871901a2094c8d588830f3222043d78877107e21e43b186fd0cfa25bc5928c170262268c2a8889d22f619cc2bb835107d60fdc1fc80470752056c2ca818f0bd61cd2129c3f11139034681b8b5a80a719f411c801704a60ec45b38409064e101c1a68053150603443bd81371095014e11c83b108120d1c0b2867d00a62b9a129c67d0472114c61c825314e9114e2298aad113a0fc453544538cfa08e41298c8f069f22741f88bfe84a70edc11e82af0e32005c930808103620514179834f0ed508e633b82390cf2347c157816516a2114c9ab82530dda33548fc90371545114e11c86791a3e05945a8884f24c21c6415780170cee33c4380845318b20ec40298d25184a2a8c1aa912101c238646f9887719aa04a4136836b05c2341c03e82f31d81114e11c8d25113a0fc461243e596f22c420b2c7190f4e0f9c1ae80170cee2d845a483ad12f20abc0b283a1074a1eec98a436b8dee1cec2af85f50b06120423c846f0d3a00ca129c5d3002e19dc44b423984721e9c1f386790cfa005c5b08b4916f225e40b28b0f075a0d7433b8719055e49841d087bb074a21cc203817a8473094c33c82390d4a2d5c6978aa906aa1bf48c288a101c204a46878cdb0b9235143588cf684730f941d882530cfa19dc157823906d62ffc6478b2f15060d5437e91851be60384094826d18ea1d2c410858286d719dc15787bb0e32005c1b5935710961b94376863f13e241349b385211a76455c03e82e10a2e135211cc2af07ca0ec4129867d0cee114c647823918f9114e2298a9719fa2d0460b86fd13862284070812919d23584664445388a61ac45ad42398e3208e2229c2af0e320ec433b8453185a08e62ef823911161a541f58de888a71c0493082af0e32005c1d886770e4a21e48db930704da4034170834700fa0bcc1d083eb17da2c52129c3e504760ecc33c871f04a60e1c69780810d62267467b425384760ecc20a857504a5014e157871907c608ec1d9867701021704170834708a61bac37286ed0dae18fc4f883a5105a014c0b78145041d114e33b935684a719f42298b5b168222842ef8253114a2d2a2bac2af0e32005c33b81731a3615d2229c2af0e3219dc31a826d05c20204647845318f918d631a8cfd1be6305a31ac2af0e32448443c91b7260e30b4229cbed10920fac34a8b530ed510a6021912110f21d8c3808551025a45bc437845304a218d21f2c67907ca1a945ab8c5f08522aa411287b719ee21741f7812902621f2466d485d844a46dc405937a88531c7c1c3867910ba10a467b485d8fda2ac47f38cda88531c7c33c9121085221e44418129236e1e64983826d161e1db48b44857828200021f2c67d10ae0edc4398d330dfa22841f28bf1165229d462980e113863114094855f0b0611e461f43e58dfa21f41f883e514d5215e33e888710e6229c1f5885d10ae21f443d8b5a90e72ffc6478c3910e62a0a453c7190cee3cca443c2af0e32229c3b5839f25b640d433b82af16a61a5433e888717fe323c61c83f11ff9221e33b82af16a61a540ad801724c2020460282f305c20a044438b151ffa21241f88c16910f221c63148a78cfa0fac1a78c8f113a30e21a7c2af002e19dc93080810b820d3c17048a5a6822ce2443cc4b188a177c9a3434f90a20c9c9069267069e221c63c861491431bf42ee82390d6e45ca44bc89726ad0f9611283e490f70894577841b025204c44068ce110f6174c8908d4519f921f643e822510ad22768d588830f323ff444dc6b90831225e0f28d4490fb3ff48d586b92685215e42b8aac90bb318c42bc84b0d2a3ff239cc739262d1ac635e86b11d0d213e33e8c849093177c11c45798ace15e22abc55721551fae1e487ea8d7f1afc3589164908f464400748438ab617742f28c7a90830fa440dc0ab0baa07a20b4c16302d11886226862090330d1c4e88a0c8fff1d7412189dc8fd71d7447745ed8486))) (q (ReplayFast.packedGroup 6 0x18cc1b98c01094223521b9c55915e50a7614382f7251a31944d08633094230ec1f38167078d02be039808d05ee1bfc3908877224602bc12bccff189a0cf468140af802201cc17b808d0dfe1c8443b91230cf20a1c35f88790ec6135405786bd14f102be2a8808d0e4221dc41f836902c618cc057837305aa0b6416191f50b2e3bb47c38f931f1a03a401c831104ae13c43e1876524461dfc14e84a100ed135626a88988d7f311c671833d19cd19e667c807305ee023437f872118c221dc89186790d7b2abc19e8ab48cf301cc17b808d0dfe1c8463088770fe606f461540738022003c33c800f00e61c7c1e88011011a1c0c3908879236e1af435f9253148d1afe54880af19951af60078073011a1c0c3908879236e3fb413686bf0d1e21ba039c00f002219e404686bf12321bfc39088830f3221e48db8283001e1c7c1e8801106a61af47f6919100860fa427e81c321660ce416b82bf083e3c4c81c878300e51afe00886bf17ad19e65d7903714bd166627682da883b1ee420e459782fa05fc01680d505f11566347828716e913f634790b2878f376c1be437785ae105a1b9cfb902fe27044f382071efa3cfc0c59012815f02bc4f3928480eb05fc6d589a70186081c03a40afa50a05fc4d382070d29004605780110d1e036c33c40af97ae0044057868f08fe036c44c83c7157902be6308b1106e600441bb86ff011a1c84441879910f246dc1f48823015e22a400740af87d202ba1b9c01109fa32da008c71f002218841e8837706e62b344a88291090a2e921b9c71f189d0a4614180d18ba6178c9c48b4f0c720342008c01115d600441bb871f05220f4458b938116010a4606d8b1080230044645922118e100461bb80110dfe02343908877107e4a346268c650942165c2cc854f0ab2175c62a890524fe05ec7d641c386060c2c27689d080230fa41bb86ff011a1c84441879910f246dc38f801107a2003c7f6919104da04a43b68cbd194a12840e18163151d070e2e98877107e165c2a78f9702fa05fc08f81c2802311340aa801104fe0a6c1488373196d235667f8aaf037a30ba0abc6ef02ad0dee347837a82cf1a3c0b348b58d124d5a2bec3e11b850cb6014857c85230cb4226829081b7113406d40b58b9e02d21cac5d307291a2e3458a2a904b040c412469d805e1a7234dc73f0d35192631c86489163028c4fb45738df215ca2bec01b0af922960748ed08f3b0c7c3ce48738d12395a2d8c7b90b610f561ea88ba8d7b311c4d18a788cf31c7c1e885a9811a42ca1bbc37717ae1a0c1e1c91911610dde17b800f011a1c9c441879906ee280c7cc8cb7162204a4136876d18c10dde3418b2b1f310dbe84d90a5095e42ba197c9a702fa0d8469f432d889a0dba177c3c31afe0a6c13f834705de4c3419682db033e065217bc32f0b5209fc17b835f86ee09fc6bf835f0cc90d06185834106111996045832106830d0417c437785aa0c821b9c6ef06e60dda32ec05909290cbe2d4832f0b522de448c840b011a24b486942f785ee16a61c58b1084570d7438c83ad055e0e9437c817524ba08aa291c0970a4616a2142c28500b20dfa1bbc9f902ad0496226812482af0d7c0ab829706ed10ce1e18377086518b627182ac8ac70ef41ef86ef0ac61584035453d967e304a0b8c1490ba62e1a046c8a50cee19e432e808d00a62f5a046c873011a05c4381872511021af465b8b1116b234843ca861707d202ac8f38a028853072c31641718cee22940b888730a7905c645a808d10e6337443986650cf222945ac8a1714260d4c7cc8a03196e10a40b88cf8916b023443986bf95562d6444b8cdc811b21cc0468c610d7e34ca439c679114a19dc32ec8731c9219741418af290e721cc65e47eb868e2bca219c433005a01aa213c74506050dee143816707860dec09d84268bcf08149a743c794063e64094826d0b061bac2f3429182aa0f1c2c182911169023665b8b1104fe02320b3c6ed06be0d840b3920a8f43058c98743018602368229eccb70a7a11e4268432f877a0f7c37c827f068e35fc19783028ca306bc46a897488fb0d641ee446d87c20d1c3f541718e2e005c33b87a123f611b423e803302e2194246cc47f113123560d88115035d23465568a5b07ea29d217bc919196d02be2e98155015e1204237827f05ed22de494893e8dff1bfc45b48cd8262298a465c7ed1193052460285630359230e62183ed181922fe45d828504ea008a45ec6ef06c2223245dc3e714620dfc0a8837680470f9c011837706f1084e10b82130b4122e61e48c88883b107432586ed240d22de38087031771229633e8679114a324245ac27d019d036e2e98155267a0e542c0856301b522c631b935b15e522b61438c4891533fb48c8826d02521db465b47db8dee1f6a296ca270a5a3c9425d8f2c914f34542ec8cfc914b44d448c867d15d522869a58412913b1fa43f99170912f1c0c1a98e20911711dc1c2488780fe136243ec3e9184121ee2b486a48f03158c3c0486f96ea2bca3dbc2e71e51014e4378679197a1edc33c805310e738ec58b486f80a619dc42ec719055e3952427c5cf0eba45f2424c56b0b71201614389788f6f19e433e8c908f030a2413b80328857031406c854888431084215476b8aba17ea04cc099012d1d2e81b8b2c8d4b1c6c9b646959e263db40c58ffa8ce7) (q (ReplayFast.packedGroup 6 0x4cc4955912903d210dc17240db807e0ef42f685630b5231ca01fc847077a17b401f85d501b6191c23a89551175036e4348aab108e0ef4434803f0d260d441978a01028622fc22e845b01b60ae43e586f91f5e29549bc81cb03ae04a45e082f70baa17b421288d7095214ac5f18bc71762414c5e840db81b629543e58869022606ec15f842f09520bdc53041bb991617b4434841506d2065416d83210ab60e3c2fb889705ee21bc2988aa481b70f7c1bf81d7141a0bdc589403f90d20ef42f683df108e19dc2a1812501b6191c8b6881f06fe05f40948683007e06ec5428a7f0b622a020ddc4150bee1ee479b8fb3007236c480781d703763d6201fc84707be036c434881f22da05f41bf91ef0bda150c3e584150df20da452a81db03ae10dc43182db056213b4186803f15ca4a14562403f8bee225c437803f0fe23b92092c843024a123244bcf0720fe12dc83d486f9e6e093c8354847908e0ef41ef82871cb5211e42386611915211e4238869828e2d12423c869108e1a4c1de8351140222fc31e832f0eba21bc15c82f70ab612a45ec486f8eba1d0c1ef916b0dde1194271cb550a8600bc2738ecf09c644a4754486990d21f2c08947a3870e1e8a434c3df0df21f2c3a685cf0a86211e64583bd173d210e2e985d5091920be78e84af1e3d13c627893608fe312dc7aa47b98a622a221a8c2af06a11e8e0e7879b8b2244423c1c5d10a051db616b82bd0ee11bfe85087f11e251afe1ef83c10eb6112a35ed15d06fd19e68098f3f03123ee2319c3c11bf61b8c46d45f79df6409c25b90248983016424943bf877e130432745e18f1e2c422d8cb97271516be28288308ac7150c0ef455b88522d54434854a85ef1c7c17b869286a30f7c1ae87190742101c1ae871906a109f627c845b04fa124a2acc3351141154e421855b18fe321a296c52d0b5d1306168811c8977147c314437d86fa154c26084bb1e15154e78b84bd213513c667d8d130bca34d20abc47309e1050e2e883df0ac626b42c084730286055c035453d890a150a05ec24d017a460a27ec543067510ce29e911121061aec88443f387e6425a214c0d9256d0fe65b1825687e73c4c25990a086fb42bc78884bf21290bc638883c5229d053639d85c91841052e24b82f30f8904ee7088b2115a620bc2fb8961085103062af84d508b616fa008c32101160c8c4c240018002004409d82f102960304566414b8002004409d814b029a2ebc178823d001e2b347f38d9a85e300045d2413b80022b340a58001174a00441f4813b00022e945e7801105e22eec3f68baf171a023400787271de21b1c44186cf02521e643d18ddc85e300045e7808d0e021c845d2801102962b341f480ab07f204d45d7414d8fda156209ec2eb0c4e34e409e814d092d052e5eb8001800213f417840018002003c0468ae302962b6a178c00116210a3675586b524f5052e381872311061e6443c87fb23ae0d4c8dd804307da446c498841880031c0c008808d07d200043918879110646dc3fd879907e6052c2ea80ab0f3607ac00781b306fa29ec615414b80220004381808d0e4621e48db83f30ff6052c68681b314f6302a0a5c01100021c0c046872310f2220c3cc87630ff60fa438f814b196e0a3400791d704da3f5c605428d8fda326c1f4828d05e218cc65443f38252051c423414b80021c0c046872310ee448c6578cc322323292000c703002202341f9808d002200043f68c4718b61c0c3908c4107d202ac6288c610aa6052c62a40018e0600440468c4d0002316c1f9c23d188203041f98d9a800326841f48703002202343908c410baa02ac09a8c47029231843138485246a0a3c000414b87d2175439d8c210e3e1d7a09dc7b906fa052c09d85b108ea10ca1bec28d06fa178437691ea8bc30a343dc837d0bc21bb44f1463393fa091409484671a110bc614683e9028e0df437486f50b920bc2060c23d0181165e3eb8b1087f30bac91a83f922b115662ac874500e115666b685cf047a30140a481ed03ce47246d5848b090a06a40678049211e4d2227ec8ad002113c60ab837889ab157c980849c87e7003c0949146878f09ec2f143738c4e34e41afc1530282125a17ec4c308024b7214ec91905060c0c27681c30d1e0b72008c011011a1c9c43b9123053a0bdc5ee8b8d17c24a845bb429d80222b340088bd7171a1c7c1e8808d0e4e220c3cc83e90506246427e81c3067210645f083f116ed00461af808d0e061c8443b912305fa004417b8adb07da2c5c4a28b1a80230bf404687030e4221e48db8011001e464409487c905390bf61af808d0e061c84441879910ee448c43c87fb07d20bf417b827f1fae30bc19e8c3285fb0fa41af808d0e061c84441879910f246dc38f83d1001e3fb48c8826d008604a41b9891909fa070c19c841f0832086c1f982ed2166419c16b82fd0d2a4b521b9c08d0e061c8443c91b706be003c441879911510d7e1af82f718ca31a44808bf486bf004453c808d0e061c8443c91b7001e31848c88897188204a46ad8c46853b291c9298af884af073c85a40af8a6232b2039c8c109663c5a008c073002202bc5668287083a0d7c5d240af97ae004603982f70dfe023439088772246095c05780730cf2023417b86ff0e4221dc41f88790ec6004457c829d148e023437f872110ee20fc3f98163037a) (ReplayFast.packedGroup 6 0x140a011c0850f1e008c6bf8b108047008c04286e9258d021604281cf01ee00042058350810b03dc0118085012b00042058911211502163ac82f080d703647af402381ee008c45f806b0baa0252011c1c30062008c08980850bc2076a0a1cd7d19cd044e13f8664810b008c08980f70002102c0a189110cde021451882b320ee435435c90d2828718f40a3411381ee008c0e180010d0e24441c5868919161d7c205814308b6025c08941438d0e18f400e802b0062050c07284650ad60ef20a1c6890d0e175400e802f0056139c27183bd02860b140a841e18cb2195c81f41db81ee0004205891116c643520e1c1c30f1e32da0e1c0f7000233020a3c6871b01025618c88e280d70f4c8d6402380d603dc2058095012e008c3af8112812b008c07b8095117e000429286ab039e0ccc0a386870e220eaa0a3c0f7081624443af81130dd21dd419b82d1146101d66138c5d07da2f4a011c02300d7452c0e7404b818a031c3564023828e03dc5798d7f0dde0d84371888d05361bb413f840b00ea025c3af802310ce012c03581c307ca0c2a0e1c6ef0eda3664955837e80d7136403582e480472bcc6bf86ed0dde09fc03a81c30636133416b84651bfe008a0e1c67701ee1d7c3108d7f0dde0d84371888d0536269c094840b012e070c10f84ad1466076c0f08a5511a60efa10fc4670816150c165848d065e24641e041c38546070c1fd404b81ee150c165804b03bd070e2698521043d012e5b2804a80eb051c03a8d7f0dc60c24924807504fe149420485a70385102603a8d7f0dc60c242928e390d0e0ab2184c0751afe1ba4184829a87f713f4645430984fe03dc3cf875f06120f960f08a3282cf0f94457407580ea059c5184125803a00c404a8681106101d604a88bf08b6149403a8125043f1524215807f043e1ab2092c095117e116c2688689039d01d604a88bf003a1b8c45e807508b603dc20582cb0a860492165c40b0595049607b833b07aa049416b82c5082e12a4561415f8e121d4c0af889087cb2e0c1fe8b6d17d50f7e66c8ccf1a2e334a1eac7670962438c25a90dc878324447ba83ae877f3d4426f8f20877b17fc13a90d0875f22cc5c083f107ea2daa1d5c63d0c590e566588c7286ff04fc858437b80022c621bcc5cd1b910dd639d85c286a324445b19090865f433479084b721850c6e02585b305df03f418542cb8b1a422a07bc0f710b20f9207bc0f705de00fc07b8a0106f62c4213cc5ff04f10b260e7929d05960b24192430d857242ca180c6911d910bde0298b1285171a9c2d04285a3ca16ea13cc275216103de07b827f02cf0a1c588413f8bea3d7445340f781ee0ef41ef8167027e0b74986830284eb31ac2da88ab0bb234120b3c3bd007e236c40f8a0102cd04fe01f83bd027e01f434482c5086a08ae0e7800682cf059c588413f807e0ef446d881f1402059c1ef80f705ca0b6c34484ed16bd03de01f83bd11b6207c5008167263d01ae2908dde807f01ac01f404b9baa020c025837e80d71ba439e80f707be0ef48b58379059245741ba403f877a03dc01f858907be1be409f8381103e269441c835d0e360b2415b915d032a1afc1d783a501060b444608175100a09d405f80c700d6145c115882b1c8e0e1c13c828521fe1aec83e4285850a12bc6454285a096438428a90ea84f3443482b91010a2a43c209fc13f028f22b42cb413f940222fc00e80f707be049404180c501860d34209819481ef00fc1ef86f9077a051c40f8839027e090c6fe85cf0eba10245b38407080a48e407b830101a60c6c2fc877a827f1f2c0a38859028e00fc1de895b06ba20e437c813f0e3621b405f80cd0a960cec4db413f828e20e41ae803f0e360ef44ad86f910da269409f881f045609e43ad8ec907560b2c35f827d83b6109213cc1cf04fa0e1c330879a828f28040a387d7050a051a011c8bb04f20a2c0114285877a00fc45f8d7f005e159c371888c828f2c441fd8b11007e051c8e786e3117909f637c86930af222fa10bc73f0e76025c87685ae8377023c04a84fe8357085c2094157839e164485c41518e2e126433a4143828620bc25984bd2181050e85e8f1b096e42ea08ec02f092500fe1ef803f077a04741df81250d7e0b2416b8632824b20cc35e411d877a00fc0a18147027e05540a8915d118204942d980830baa0314061834d032a1414280827d0239050e1de803f07be26941bf837905920d840a1844b032a26ac4ba81ab0b65050e11d8832824b0ef401f814702a245744608083018a030c1a68195023a0b44143812502860d441c387670f45050e01f91d50105047640f841281b7164477f403f807e1d6c1e085290dba193c08e82cb0d7e0f7c371837903b61be42128442807f211c06d85d5077a17b401f847512aa0f5201fc3df108e036c1de81570f96050c02d8493005600bc22e803f0ae6313a01fc3bd10d20cbc01f828526f100fe423814300b60f7c06d83bd02ae124c22d845d10d217b401f8c8b03be2d540dd42858286211c1ef80db077a055c43485ed065e016c249845b08ba00fc52a81cb178242cc64585ff0cfa13c20ddd33126c24aac5494157889a05540ab414381b6175401f83df077a17b41bf813f028625540c6414387be211c1de8285072a00fc196837f027e100451886ef0bda1f2c06d85d50df2322c0ef84fb16aa))))) (q (q (q (ReplayFast.packedGroup 6 0x15d22cec68d13d116661598306850f348c6968d35050e33ec6cb883483cf28240f34003800648a22cbd34900660a3c0c643c78c760f1a111c223100d16361028e6689eb1c6c27a457985063ca498688188ae71c5479545618d1e1bd42b0456b8eba27cc58c456395da15240298ae5102a2ba22b0c71910e60abc31b91790eea1ce209ec13d0299156629d8af28a931a0c42e453b804a3f1c3c091588a2b177c282c60f1b1636da1afc64306bd079e00a81e68a071a5c6994445873e064c2224085810a150a27fc015180513f68f88b3289eb0d949b243a382ee082c1d18d5889db13b420444f18ba6054c6d3858289db054c4a644e38dd64e3c504828489bf1c54379847d8dd61bbc39c42159412085423e44d58d2225fa232c025070a121c0a9858683b71c6415781db08ca1dc498b44bb90c212442c1446586ca045423244b180320dac377931682df14c40b7449789ea214a249c5d70fa511f62e2847c891f1a242e0447d8abe0a12232c2af20510a4e02b8292889b0d8c6a342dd854e09cc16e434f869e00ca221d31d261a0e82212c2d705a20c8220ec2af0e3206547e292bd1205024e0498b3680bb0294140807d0902054c02e4413805a0d8c1539316881318d422f43bd877a0c0a1fdc04f09250fde8db87fb077d0f6e05583e90baa366c1ed81e887cf09cc14088570c290d762ef835c87bb4c9c2d143db822e331a0a2cf05198e3daa053c145014d0f4e1f183c9232d0efe1f78fd912d90ece863865f20890e4e1e48081068e0f8418188b90b310e2e0118b348687020418cc0ff0a8d03062e280c085e3171426a405f8036017a012c56100490a8e3458d76801328b406b840b055e20ac00482bd2462027a123c023105907562ea88b080bf00a402f416f8e0e0d0a0aecaab206e33720a6c0d112322bca09cc3e90299037e200884881a304e41c980df0e3e1d7c0ae85d3039e2bcc1f48a6f029a37dc77a86e50dd2025c068838b253a4bdc18c8803077d057601183db0e3e04e41c9808d00461d7c57983e9029a1c9c43c87631bee037c0078c9b0d8e057409484670bc60f4c37586e50dda18ec123887d03aa0d020aecc9b048a32a209cc13905e2037c09c839315e60fa46fb80d102ba05bc661808d0be61c8c43b883f07b905be1c9808d01be04e457983e90b9e37dc068815d0be61c8c43c87fb091611dc17980230d3a157c1d9803303660a9c8dc82e7001e2ff4605415d88ee122c2ae871b0ed64c4435284770546052a09cc13900460f6a09cc08d01be0f04347802307b62bcc1f480df047a35b40ae85e30bd20f4c37686df076e04e40b791e307490f4e1f483e682bb05742f9808d0e4621e43b1846707a5057606f85cf00462bcc1f483f70bc61bac31d863902ba0d0493c80a50d4a00ca1fbc3f707d21c6c2e791ef22da0fec6638035014a16cc247845d0bf644a45c385cf0f96167c30f887c87f70fa437a81731ada0d04052856e87cf178c31d8497014a0d021f2c4bb0c5d0f766388cbd195246d465243c1876e42ca1afc6eb06be160a1c9c39301be1a3c1d88af307823ca21edcc9b001e40dc54743d3993645bc65243c5891611dc0a543938fd60e4a1d9d2b913c216ea1c9c0df07260ecc3418fee8727037c046839307c6174c579830306160b9c98683b105b616cc3f68149107a08ec0f383eb036617cc39088790ff60f6c60543c1a61a192c9a4931d13e10efe15391b88727037c1f18af306060c2c1d88393107a16cc1ded30d05b50e4e202839287670ec406f415d82e605721d6c3b3032a06647ab43758bfe42c485090ab1e2612dc2a94215842a12721a8c23310b505c61f48f29068e0a7411d899302e1037e5d2808d06ea2bcc06f870306a10e4e12d82f90d1e47bc5a743518e4621dc8918919195e32a465e913d1985037e579869d00020fa40a680df0726178c2e48351018206cc04687030e4621e43fd8f2905ce11f4605435195e61a7400083e9029a037c1c9864b0d1e2bcc34e800107d2053406f83930bc6192c04687030e4621e43fd86f50b92008c8f786c50a760d9c05283510ad616fc2dc81b303a207341d683590f6e0f721d6c71f12323ca41a381cf09da1c7498e81950b3a0b641e48ee905ca29b434b8a708717264444543758b9e1bd41c5837500023bd470280970ab20eae1a3929c86eb0e2c1f486f506ea00021c5c38b00010e4e31d8497014a1b121c5c24307c61bd442783750dca3bd42f180970d3647546f1437f82ce163425088b686f71c6c37885a50726025a1bac75d06e90dbe061921086c3028474c432f90220cba1aec70111d50d4624b8680866f00a40158640865f455454f41278dda049a18dc5d51699015602a834080e7429484d807306dd0b2e15b82cb01050c6679a92b303d10c266668ce5094231da178c47f10890a1e67d8d9319bd008e1438b7900450a6e3dc8a7c850f2c441438023075a0a6a172d01520be3d047dd9085093e4352165c85107410a8e516809685370d74518427f9e6a4d442dd421f81fe0b6a07bc4cd0afd01d603a88c5121d01a61128068804703dc10f828700460f14000837b083a0b541908cc0843f03dc01183c5000234c20edc8210b01070e027808280470f9c011417f840e21c20a8ce7502fe081c3144147a5ce2e12089c11307fa0fd45f3411396d20fc45bf40859f1e) (ReplayFast.packedGroup 6 0x27ec8ae92a4818327a438a8413015a42846d69097089e40e41c083f3076a095a056c7150a521d143a184b10afe11940a09317018202b42d9915d0aea07a40618dbe8183085406f91b1073d02b62a183748113022413c80ad2141022638a84df0a521d0c3a280890b660382044c5811eda022436a80d1073e41bc193827e815b35847b6830909fa2a842508a9880772c441578c4f13d2038c2a182af189e003416282bf05720fa4073803b21560a6c185922703ae045452a403b801a0aac1578c4f01c60b1415f82b901ce0fa42a182a70ba6054c06780ad042a09fc18581d703a2073c0608b9f0b223c6483a909120023bfc84e803b15bd02b6153800d055e313c07182c5057e0ae4073814102a600cc056810908be1c54379881107322952084c3e903ae0c2a073c3e90e2a14a4837874301a1038e1578c4f13d20afc15c832081c31d143a189ab03d608144fa40d18daa3e6c0fe81ef03e607fc7fd9339211502b62ff854305362a4c856407f8a421ab200ac5d108c900360018015001900de7e480d0802b0ec4717868f2166014c2b083f8801b0ec42f6801500a60ec40068415216600dc2d982d7021100de1d88003001a0054029803721661a0c789807f01a2150c14186472156375c14d8c6d0ac61d2a03fc3b100fe0a0c40c407f87623c4c02990b300fe0b6c8378647212e00ec85083f3089e3b3422b407f8dea10541f1912d085e06740908f6c806f42cc341853b01a20a0c2ac4015800638bc1d8854907f1003600182af001a0adc00a8fc901a200da00ac2c5056e0abc71783b10b66218c00a90b300a62afc5818add1492380c57d401590c638bc03f8b18801b003415780030dea0ec420a83e31e2600dc02990b3057e0ae41a8906f01a2408400a912d00723e6c6d88ffb0862075c84580e31e9901fe068807d890a17a2006c2af00060ec4006868f00fa014c859407d9c5e02b2006c2af00060ec420a800d1e2600dc02990b3057e0ae483780d1204203a419085f3071e419c187824f046e073c45280e1028642d201bce2f055e02b2006c2af054e000c00685cb006e012414487d88093189c068403780060ec400685790ad500361578e2f076214ec6b0827900a60c340684003876217b4073830107620e040018037001a04a44fd83650236045408b8f9b1f9e01f41cf83a5080e1bec02485ff04f242c40298b3d25524d7c0b6407d87620af416283512166014c13c80498b920a12006c3b101ce0c0401b8f6d000601f4024800d068e0b5c17b90b280930ec40448e7f0e32498415783ff08260bcc20386810b92138a006c3b101ce0c0401b8f6d1cfe000c0378049041e003418083b1080e022403f840501a601f420a80ad00a642cc16884350ff2001c2558525255502b61d883f8811317fc8588a93167a04c46628cd325ca3362006ce7f041e06dc0ca839f13e2086c0ad8a09040e0a1400685ff04f21bec85880530e422a4c44087af032101261d880e70602000c16290b300a60fe201bc6f701ce000c1d885d3006e02241a382bd041e0124211839e809328240c98f690fee0122044c3b101ce000c2e980890dee083c07b807d16220b74204408981ce000c153807d081100de37b807d0fb20a9c10785808007039c25683b100061c64157848f0d12104c1a382e1052600da001c0e7095a0ec420a838101120d1c08680ad1e2600dc0ce8407085a00547fd80031f3506761f1839f088a28240c981150e8648aa01bcf13082a3db401b8121085a3fec34a81f12595048681c8381073e422c5048fcf033a13848338ffb2326081c41340ad8762043404480e70dee083c93880ad085e1422056c3b1069a0d1c1cf8a0903260f8c0a985d303d21fdc056410d8112039c18083b1057e043409481212166014c1434121821a0a9c0f380e6821b022415f8345068e039c18083b1082a0e0473f90b31eda014c524869526f210b41198a09073a05ec8458fcf024204347b190668113039c25683b10702022420381db047e005410092f8847f0ec4789906f082a3db401b845726e616a2107c6e108f9076e04483b1082a0e041988f131f36076c10080031ff5080673f827c83b741bc7cd81fd040242c450c851f0a4e155a044c0e706020ec40ca81b7011240d41cf82db05c628240c9820702f609b433b82850b024af42ff86fb21623db413a8a93167a04c46408c0e81130ec40ca80e7095a0aac0ed908b20de3c4c7cd80e9062607fc0fe823f03963f3c1a880d303ae022428387e31e9907f67cd8f1307024de47b681fd021637920f3c1530811076e1d881b7032a12b45048193040e05ec09082850bfe076c858908b20de3c4c7e78f6d04062a4c59e80e90626022401b81310e6a3314289850d07bd076e1d881b7032a081c0bd812103261602073d1af076210541f185a7080e313c3298719055e104c15080e70b6613fc8148365041e27ec0a985d30106076c1a6810985a21fe2073c3b11ff607c481c8f1303ce039c1a3919308e2419c283810883e307cc0f88f9b14123f3a0f3c3e30702112c97c874303cd0a861d89039082a0e04216906f06220a8496687e50b5216cc41987f88b5340e483783111e2603a419f45a787620ffc627441d80a610321ffc3b1055e40e438c84130ca610541c0908b1f8a10748208a09068e464c3e88fcf07fe419a2bac083010e)) (q (ReplayFast.packedGroup 6 0xd361a68e6482fb43bc885865f20a9002e0b781910eb64514346800b02fa37bc645830919f106463ad91450d1a34ca0bec00b02fa0fcc0c88c8a82fb1d6c8a2804505ae0e8c1ce843b02f90e8e022914d235e0e8c8ae8f6c87470654214882a873b06440b786970bda34920becf6f07a64e120b7c75b228a1a348a68d2f0eb637bc8a691450bda1a4468f8b0f19ee322c5fc83eb02dd0116022875b0a521b8c0948d3f229a05f48a2868d16ad05f614380450eb614a436e914d0de605f48978b1682fb0e94022914d193204c454640458eb637bc022839d0a5204a48a286e124e21a3466440458eb645143468691073a04a429486e10bda01144308cd719160c246734045825246bc3ad8def0a521b84022839d228a1a4434685ed050e0e8c6b085831cca05f49c085ff0622154c70343a399ae31b41848ce0873b0e8c098839d0eb64514346828715590e8e1ce875b228a1a340ed439d8bda1d6c29486e3025234fc1ce83a30eb645146f7868d16810e8e1ce875b228a37bc098868d050e2a5a1cec75b0a521b8c0948d3f001e1d6c8a28131050e1a44346831106122a8a022c3a7074a0e743ad8def235e17b40228ba919ae0c240058b94808b17b414383a707460e743ad8def235e04c452b804514b10e9e1d283a3229a46bc5d68131050e29721d2c75b0a521b840949270874704a48d7875b0a521b8c69f91450d1a2c721cec75b0a521b8c0948d3f235e2c8c3709271050e23345d9428787c61d6c8a28def235e0a1c11d918d0ca1011634b830900890e6637390ed1af50e3e1f7828486eb008c00743738cb63eb21b0c55d1c990d569838284869b00b4013845301110d161c38591039e1a4c888400d8e2a1c7c6bc89e907721a34006873d0a510cc601183d08647299c535801d14750c466458a7d003a28fa187cd450e861cc2186c5cf10f90c26298851486031efc8c842118e1608420b2c01902c90bde10483a285c30fa41b042018206080201bc9d5006d0b76175853a85970edc226405f805a017a026c04d059501ce256807282d305a43679264850f0f3414342b982622602155d2891a890a860a68cc0851f322c14782938b3a0a4a024d30707de09b4094804885270a4c649404993aa0122149c11915d50a3e6458b93003a2b12036c3f100d901e603c82848513157427642878eb6379a142cc25180e007456c427f9aca3ad42598ea484fb1a3c33942799a72053213aca0d0ebd096e72890da84af2934527801d146d093e31c85e2847f00942bb423797920c1a08cc01d0231088e1f0823b0baa02ac0f483c9068e264c241415d80460574007418d8baa0fa4055818d01150856029899f11061e647bb841c8423128c3188662841f175c2d1420d87ea39ea0b2c027005a0592100c61d20e107fe3c384dc83bb08442ff41c78b564ad20e2c5ab09d106be1a9889d232106360f582e71e4d05161aa8727119e37740ee888282730fb403641198506053208bc7e9232102ce38885f0806b0bcc1d340098dca1cec3a089190506219c0e785e30012025c27b830b05ae0b5404f40098dd21b741d5929d145a102c00482d52615007637a80ab003a00d489786e50d36227a01ad293006a1cf400e8d9b07d2206c08b809101561bd4059811508ea3bf49568e451d2636fa059c32107d2007440d80911b36045c0c6837301560b5c16a80230402060c96a4035803a0fa440d80910dc24a4c1418321064600d40e280b309ca0d22059c5d525ba02cc2dc403587d2007440d80911b36045c1418321031a0b5c1b9820d00460b540d78200803b02ac1f48035003a0a0c2129349068100d6141808b06420c8c16a825a803b00740c180ab25a900861418340803b02ac2ea83e900460084017801d08ea3bf4956846100690086011811901560fa437a80210a7244ec41b931880430a0c010802d0cc9008605588d70232231c2ea82e902721394261848507d2455c0a2802103d504e6120823507d21bd45df8e410c3e49fc08a8b6e82333b8c95f81c70baa02ac1f486f50232008c3af912f027244c499d933f091243b401780358f1a00d208ccee3257e071c34686490231071e96e810303fd04662ea8955038e3b8c95f92b5267e04620e3c68d0b2d046677192bf015617541f486f5038e15b493f81eb2576209410581190e26130c73386f10c8a0c82100c3e901560f6c1e3834083ff4b74956847b0a95077613687990f1502863a183e90142456c4ac406d83ba04a41f787e9236e4b04405806d10c907762ea80ab07d2366c0f5821b03b907f61d88d8283e313cc274852f109a12347328e431ac107be2ef86b10445079e4478eaa83b7008c5ad41c18b5617fa0dbce9707dd06760b189250e9e1ea42eb880d1daa18a20c8c75b0d1a45120b6c35307ea48ea091c2251f6104868db876306da1b3c824411d8382120a08dc58f1f710456147827b0065043612e8ea082131bc48aa812309f1039e2d285a10aca458202ac05b00a902e67878f150b5a3bba022c5510e0a177c429849724ee223c44888930ec61ec43ca8d930b26184402280b9094611aa071c40b012d037e95f804b14d21ab2068caa714b20fd453940c1a57e1fd2056c1ed0b1a07aa044c019023900ee95f8de0801b00348a58d30801b00ec0068089189e00ec006871509be27a429484130e861d1405680c10b66) (q (ReplayFast.packedGroup 6 0x13c40a08021139e00cc03182f10bfa02ac1a5802a80c7008403184290515018e38b85a1039e15741f4802f09e2050401089cf0066174c2be8ceb004e1fb40268041006a16248a9914103924b74283884d14de4d2413d814d068e05c45b18395058610f47ef8f3b1f6a433c82c87d5036901460558085098501368ae808301e607a2020c7ed0042157436e8e4c806b1fb42e980210aba1c4c7268d44805f1fb4010855d264e00bc38985a4805f1f240aa81d10282054c04887ed004e00842ae86f7005e00d438b849900821b6404f87e706ce0974047404187d200843e481d1039600bc01a80410002102c02689111ced013604887c902a6050424c871702aa0744010855d0dee1f9c1b3825d07b1010611b8194806b00bc3e481cb03a2054c3f68021264e024401383e9039e00d4039804d00a21b6414e838721723e7c7a790731ffe426c857806303e60c540204051806a013401787c903961fb40109327004e02a4028404d964200bc3e481cb03a205042e9802700420fa45aa8543009a4734241888917920c22054c027012200d4039802f06f901ce148869280a3073c06d8310809b04140424035805e009c62787c9028202445298477022a0a82017c7ed00420cc43e481d1068e0fa418387ed00420cc43e481d110c60d1c0e583e91792111c39e8a0d00560b3416780270dee0be464580c501b226540ef402ba65a0c2a013d24b10ea11fc65b40218276009c010814b04e60a2400b82c88043009c01080510276492c237805b0e36157437b9155065e38540ba851722ae032c355884a804f1fb409d8051006a008438d855d0dee009c015802f065e160c1d88693009900be39e83b103fa20cc04f402b804e04ec028803500421c6c2ae86f7005e0b3c072802f027600d40288027059e00ac2e9871b0042014409d87ed005e0b3c05483e9004628bc1f382cd0dee391495680730dee174c38d802102761fb401782cf01520fa40118a2f07ce39149568b210a8502a6013813b00a200d4010871b0aba1bdc05480e5865e00ae1c3802a815300bc2e980270fda04ec028803500421c6c1f4855d0dee2c842c188231b9a4afc0eb83e7058e02a47228463023a0492054c2cd255a1fd4296834480e714b4637402f827601442ae85d3211a1bdc38d80210fda00bc8aa8027065e1f1419b845e809b01cc0ab402f809a027a015ce85059a0c92013c13b05020084015802f004e04fc010802b0dee1c6c0b783e9111200bc15781750752174427a8421006a38443af402f80560fa40b788890ba200843f687db05d2066c3118023145d00ae09d87ed0aba1cfc84680a9005600bc072809f056a04ec3f6855d0e7e4234054802b005e039404f82cf0f75039616882b7087d02a62ae86e50e361bdc054818726323adc0b2839b02ee03920c3c73b0dca1c6c0638dd5013e061c1c883970a4502a639f86e50e36157459085850152031c9c2809f056a061e167867081531cec372871b26324cfc3538d3b0c020e6c054817785a219c209dc7ed027621d40b7c051196d052e37288b48277174c2ae858102761c6c75b413f83ca1f1209dc3e91bee0144010871b0aba1bdc0ba924b00b206dc0728811092200cc133808a81cb1cec054845b0ff902a604f92d7012d023e133888480a3002401a83e90aba0a0c047848b0f2602a4610858500a209d2054c0350ba20464660408f87d20a0c6fb802100121f1431c887b029500d6881855d02de008438d80350e7a1b9439d8731011e11cc05587fd24121a6a047c55d0dee450c1bd40358ba60ee4010871b0dee05bc40887c51a8a15741b583e90046050400587ab032246b412f826704ca00d4181938f064e05dc20740218dda008444f808e80e70e1c039408f996e008409f836506c61bb42ae85d1260602a401980e51082139c1434021830e0d8c1b28021011e00cc23986e9078a32da010c13f0aba00842fd813b0fc100861b18365032e32dc1b183e90041065e2ae88750ba2066c11f418786c60fa402a413f86c604fc0c380a987d21574054829700ae0d020c3c13f0dda264465b4157870e1a4c0ab413f8dd229bc2ae813f0c3e389a09fc7430aba16040cb86f70e861ba409f843706a20d8c38d83e90aba075c0e58307130a03647e18187039104fe881819707d20c8c17781d7027e03540bb82090db616641cf42ef8e86440c0cb83e90aba0bbc17b81cd027f092473380c5027d0c8e3a1836322060fa42ae8322832f0d941b183e9087a208c0cb803286470d040eb81cd05dd065e1b1802b0e860a241b286e90e360c8c23983c5032d0c8e3a189a8861306543af42ef99da4b3c8d3428786ca2dc49679128836f16cc177808283234714019416f93521d0c528413f8db60c1a08fcaf9206e291a043cd311982007458c400b8796002a00cc55d111a00642d2404584ae06dc1914019823e15a401780191aa6165432184ba8017008c007828700161d6c8a28def008a175c348868d1916210c04385ed027d021e3ad91450d221a3429486e10b7207c437f843b010d0116184816f032236dc44791b7008a1d6c8a28def0d1a0fbc60b430982de06446db88910f661ec418486970eb6451433b85290df64534348868d1916199c250829509361b2c2cd8dd9214e21ac8514309832205bc3ad91451bde46bc348868d0bda0a3c5db83091795) (ReplayFast.packedGroup 6 0x3a442498b00823b031c08e420d8cc205f2101c05d017907fe11e8d4883fb16e403b41f7893a01da0c6c3810226230a06dc8e700f308ec000823d00f2086c11d807280f3086c3f6823b0f4e01e402688830f3222043ca88790ff646dc02983810c2e3b6c28681f716b6287463186c7083e106c09480f10626080c06d934508064c1c1368cbb031a2c520fbc21b009a22043ca80531db6175c0b9871b1ac6315c03b407980a6311c6708943166101ce62c80791a4900260048073196d0456128811483e715ec26041eda132424c2d68fca83d30cec269817c80c74c1c1f7826d00c50016002825a8213001408441e1800a091a0e8c0050add07260028d668373001489741b7800a21b20dac005258506760028262832f00148954195800a44ea0c8c0050e9905569568b1082872574142413f8816052c0b38075116e176474640ed8e1e0e3202ec27d00ba35cc03b405d8ba211e498185ab16220c6c02e8031081103a6141807c817b004408c8af3002201f41368023003a055a03ec011029a02f413c807d05d60d7a05ec011029a175400e808d00461c9c43c800107c6003c58d8adb023e08ec99283f6807f171c03b401180022c4405e80e907c20d1c07680ab04460c846ff802b04da0a0409f8df31a4202ac1f0803f002214ac26192dd05fa116c1c28088802346ac44087950dfa0ca48b9861700ee177c10d81550022305a09fcf9917b503b665d808d01d2150c0be80e9068e02bc0768cad027e1ad483f413f900e3284008815c81db10540c1823b079206547fc906d07d603b48cd840d03ee1a7c1148769067d03a60468d3300e6173c121875d01d204a44ac83470ffe0fac214919b0bae151c31540e9811a34cc05e8269185501ce00282430eba0f84039912f0156210490192df23a60d0205ec03f16b101c63ac8070817719ec0be403381da00ca03bcd11160e0074654405b8fd246dc891880b11361d4a002c1b51cfe023400282d91dad00160028ecb0d82016a002c0bd000a01dc33b84d6800b01dc00280bb01d2050c09f8ebe828723ec2798142827f02f42568d5f032239a40028e1b0072115c3be92171d5e02ec03b84550cfe13ac329813f1db1050e3a386f50e921bdc22d819d0cba369c21c81ec817b01dc002817d028606dc74f84fb0179050e03b86770dea05f437b848d0cc102f60c8874906161bd437980bc827f0ccc03f40e98de61bd40c8874906560c0c05ec08d162502ee03b8677000a050a03bc13f000a02f403b86891c3d01de09f80bd095a194c0c88ed71abe39a475784c9007203a474f8077089e1df490b9223094e146476c86691c6e093405d40bd827e194c00281910dea1bdc0be8e1b1dae357c7348eaf09663a7c24684fb1b0a39fc05e82c31c6d04fe09f86f5196d04fe00281910dea1d24379819706160c0c27d813f02fa1a4c13f413f839e00140c884ad1abe4c3409f80e91ce6064472f8e611c1e089c712414383220b7a09fc4ad039e3b64757879d1c6d016e0c88e68800b39fc16782b50de61b4c36b8671000a34dc0e788f711fd001673f81b9056a1b4c16786d700b619c40ce846703221bd437b808d039e3ad47628d651cde38f477091870a221154074865f02860014256813f091a21e427d87631b1209140ff8dc4837306e426b82cf1cfd06e673f82cf02fa09fc74f817d036f12fc6af419d8dea1bdc22d84f3092906460c8819c836b1bd43798d30833b1bd43798d31011a3b5a0cbc6f51621064616a8e7e82fb322c149817d03224934645819715c2007461b4197992a2e640c8817d032e322c56b826d033a008c55c419d97e61ad483c4197832224646454191992206441c0828e832332543828aeb0ca62e64011800f02fa16440c8800b187506465f9820d04da0ce41908c70830f0fd40ce417d95d605f464540e5867a03920bec119192500263ae8009061905de2ea80a320ba07a20bac00f10ca0a12009c61b002505c6882910f0b5a3f820b7c11f001d05b61428d8719e1059659a8f991745055e0078f99159905562e48cf482a71abc484414b9ad604ec092c1250459037695f80dc828303240668606827f01348ec413d86aa003a072ceab0882146c1fa83530f321e5c3bc841908363fb48b880ed03ee039209dccf715fe0074651412583c20eca090c3eb077d04764288216806700cc2f741158066483a072c0331db9036e0198450802700cc00940cb80664b12054cbfb0509027e19a807e80d701ac50c4095850600da048c2830279023e098812080e702ac5d0406382520632026c0530e4d0106098816c806b04c466b403391ea272c00e8a16805f0e3c007402594aa1bfc18840118aba49c43f680350042004419880948023157467583e9004e174c3f6802f09e201340208155028200d401086f70afa00440128e5108ee1c5c645869303be3ac44ca854302f234a2008c021139e00bc2ae8ceb008205540a083e909e2009c37b803300c6155413380111e52096a031c0410ba6009c03181b90fbe094a031c717039e15741f4802f09e2050401089cf006633ac01387ed006a018c17d881d10822d54426934904f605340b88d37072a0b0c0be40638e2e073c2ae83e9005e13c40a08021139e00cc67580270ba61fb4026803500c608cc4208213109a4d2413d814d068e05c45b182c305c9018e2ae83e9005e)))) (q (q (ReplayFast.packedGroup 6 0x76e04e80ff010900d601a800e837746942a140b9817207b2005c00b000505d60ba8be9154d05d62f28174836f04ec5e685df17bd069e01f808c82bf42fc861811b1e4102e605c811b02bd05f62e989a7243616020bac5dd152905be343800282db0b640f4416980060a8c2a140f78cf2234c86940cf80061d645fb8eb1019d01f603e803701ed016e01b805a82cb01dc17f816480ab01540db4165817204640afd0a31f9a16b484f415d8276179431f414d811a47f403b4019a1b615fa000c00300020c3c1e780011a8a1d0c917801880031c4c00087ed06c102be10580ae81d324b4010c03921a90066155871300320006074859d00420002074c0211621033e31483e5017902c687a910702323cf200bc5cb0b0e18bc314809d1e923ba2004c00901d2033c33b8011002e02c4290814d1b0102c607480cf0022005c058814d83ca49c2058c00901d2033c33b80110e2205343de80170cd619c4058838508de11cc2a140b1806206741308259267e02c413740cf8022002438880170cee47ec067415792c2180a0a6d247013903a633b800900221c443de8481090e150a004c00900222464000405b80fa07f2008c05b01d202ec008838681db177c1fa8168817711fc29e405b8cee016c05d805d08fe27a45d140bb80b603a433b80bb0a8612144f48bd480b703a429580ed0176150c2428473090e347c05d802316ae002c6978c5f0e120fd402d9191025212ec342803681db03a423f80ec828704a408bc03700fa1602075d07701d64342076c00b00ba0e2c61f805d196a017433b842b00fe0e041b7800b08220d4c65d869707ea057c14a812481d303a423f814301da01741c540ed802219dc0f1812900161d642e58157022e19dc0f1800b0eb2092c89180ed067a36dc62685d70bca05347b040ed870219dc0f186a1138233f47d080ed1559055e62f8b3b1a5d03b60b183530fe60dcc07641438cee03a423f814313d2004602e8010828701745d140e98cee050c7d08143001619dc350898b0046078c3de8715138200f437d9177017604ec0ae80e917be055c55940e9825203a412b8a5d23220fd402d40e9827603a40b18bd512f62b2a0aeca771716055e0b180e99f5a03a4776414d8c3a05160e581f6828719dc1c384770916005c8628384827b082c1174135898a05f2099c4c702f904b6257817c824312d40be411f8a6605f208dc4b302f9046625b817c822312f40be40e9897205f206ec53102f9036e250817c817b16ac30440af8b56181204ac5ab09dd024e2d5912880ef16ec03b40918b7a01da046c5bf00ed021e2db807680fb171403b407b8aca01da03cc73b00ed01ce6e680dc80ab006c02a406f88ba07ca031cdc700c6195c08d4063a09e196487b405389a20f540be404d83be05f2024c143001d011e24690968003000458c4011800232e2004c0011a61000e0438001800600040088009017a014c0118c61001e2c440a28c2a8073140c69540378abe01da000c01105ba0002008ccb702322bca004c00100ba002446c8cb68013009c0004003801200440268879236e000c00080230091009e02e8af280230024001807c80132c44001c001000602f404a8203004e246c00880090e4a21dc89187f3151600dc6048ca1197624745d14037914605b45e540118006000405e802707920204464400387c20d1c011804d076221e43fd800308da0044136837506060ef4173930d075a0fac432803702e90046001846d0022013443c91b700020084011813d006e4c1c5a081ef03b500de00880010042305c0f78c2c80070044000802100a6008c01b826d000625c448a92a71441000e1d880010042008c7408002806f0ec41f083470046024c00186dd0dd20c0c209844280230ec400088d9012215e2000c001023200da000c15d006e046403d803706ea0fa4000804d10f246dc3fd801101d204a401c80ab1b36018c10d823b00f201cc09a8c16807301ec000804d10f21d8c01c80db008e45bc650404799760004008803900f603a40948047076e02040d38d2102b615c406d805306ba3282023c0010072036c008804d11021e5410d804680730044000804d11021e5401c821b00f2011e6508cad1aa232ea01cc07b000200440be803901d204a4026887f0f1221dc1db8053036201bc04680470dfa32ea046c17d015e131a023cc0906ea04cc09684690ae227143b08251002500e60268879236e0dd49838c08802300040268879236e00dc1ba823d00220dc40948d9b196d004600083b7009a21e48db801100a60e0401b83750e3e0f043498653055e40e412a829f0f9a1d941388039008e3c4c84b84250919004611e818306ea12b404081ff1ff63c4c094936b06e20d5c3bf8039094900060008011006e008c111839304da059203dc0370232337201bc08d02ae013443c803704da46dc1ba930715b500de0888b11029a178c36f8037024206ec12785e9169e05f4011816f076e0fcc03d82c5069d044657c8b1113aa2c6c090802308ce044408f807682af2c4403ec07d04da008c0ab4121963602345888375024201f413692a715b5048656d821307622c6c046899f10f20dd42e787fb236e0f8c121812116cd084e58d8ae315b60fc410a407d806e01f2074c6c706e9025604a80e880932b6c024800e823f013443b9123001e2c2c58b811f240a) (q (ReplayFast.packedGroup 6 0x91c37080310056008410b84d7003e10ac1b780b700fe06040d680250f0a197200fc2af0416000c13a830704e61d0c12386e1006200ac010821709ae040c29b84fb0462082c13981cf0e8a2dbc00f82b31a99007e183827503820abc10582e3027e007c1a44021809a150c5aa933102063784031805101b21484602834d10020ac4010402b84ea0abc1118307000603ec040805f0056070406982dd21a100ae12386e104e61d0c157830704ea000c03190ab05ba00aa02fc27504e6091c3708743060e000c678805f00c60374855406396aa4cc42a5851d03f9017e18382af02ce082c09d825704ea00c4111821b004600ac85581530a862ef45a38139183100c60018b108057434c09090c28007077c001820b039e00ac111908a80570b2485a90a10cae42ca012c2230049006600c802a805b43347908119218500ae0f4805305a207a402982d9058a08aa014c2dd2186433409690be8037006c08b81490052000400580ff016a174c14e8023001a031c18b80c3006e15fc06286070d5a475402d918901d100960a582c902ce018c746401b8036077c862401b80362134063800b01fe174c01880f3038e1402010c181027d006e00580ff0ba603cc07e80530afe1b8416c82450e8a00ac588401980be2002005c019004202d4061800b06220552005c317003200840268023041a0a4405a80c3005a00a40bd801b10022134008853f001a002a00dc04d041a006c02f80110015006e0188029003609841798d6f0751008600c820d00020cb413b88008033006400d803100520bcc13080b9054e0a441d04019806202d400d81df004200042e98025092200640f480cf0a85009605a81df0042174c012853f0539009605180c3016a077c010800102aa00b40c0811d0226041c16a80248227077c0f88112823b028c2e9811d0a0105561178b84823b030c00085d32662016c04982e11621044e29580a303be00842e9800101860314128815f0afe00dc3c1807502ce136c68b4021900207a401080870a8503e60c68113174d03d606e820281a717642f28202816b040c07d8031018e02d400081e9003601340ef84910ba603d406982690a024aec06385d30062071c08b8037039601da069c0f5006202d4063800101f6040c02681e90036077c24880d30ba6047412092bb01f2091485586e10b02072c0b240f98ba60b3c1618e4b0b0203560ec819081a7040c07a811d018a06e417a40b5820603ec02f880103d1008602f88010036173c069826104460b740af8021016a0a7412080828043006c06982610446017c40082dd02be035407f808300420d0a06ac5cf04d2031c1f2823d0105034e13482450172088c13782d900be200418d40218626017c043826904fe175440086dd0dc61b7c0dc802101aa08d431481ab05ba057c16882c505ea09aa010c31300be021c29f81550052034c15286df0dc605bc02f826904fe200400d822305ba057c04182d104fa09ac3548020810f0c4c02f815510022d542a580c501fe021c13f8322810f152c07c803116aa08e45da85d50e8a09b413181bb005605dc043821f06b60672043c031003607840e380868627017c0aa880106320c4c2a580ff04190c4e00d83130a7e020c10643198632083202fc1df04ee017a0aac51f01ae031c06c801b100205542a1826904fa09fc041832384a20c6e16e815e82ab14744008154862f09740b791fa843f152c5da821e81ef088c16e90cc8017002c07b40e9801603a2001c59d00050476005811c831b002c0c6407180e2000a09fc00b027d0c56005837e80e7002c03943139f42000a188c3bb0005030600580c080d7002c035430f80163732056c00b0159038e00580e2801b0034001430d86f2000a185c00b26750c2600592148077002c01d430792fe000a06fc00b01bd034600580d081c3002c07043038016234217fc57300050bf626a800285ef002c57142f1801630fa03ac00b00e9059e00581668227002c0894239801608e2177c00b227d0bae005869885d3002c95940b5816a000a0f1c1e300050a8e151800285cb48bc00142df862e000a16ec00b12590b2600588b6856f002c46942b580160eba157c9e9000507e600581f88557002c41242a180161f1a14fc00b13e90a765fb8002852f195400142958f7a000a149c98b00050a460058850851f002c95f428ba58e000a144d1c700050a1e8b38002850b370400142839b92000a140c7ab000509fe364800284fb1f04001427b9bde000a13cc733000509d6350800284e74514001426f8be2000a136c72f000509a63ac800284cf1cb400142658e56000a131c7290005098638a800284bf1c4c001425d8e22000a12dc00b18c109660058b8c84af002c62642558016311a129c00b18b1094600584108493002c124424f801629d2125c00b1711091e29a8002848b14a40014243801628f211fc00b172108ee0058c62846f3b1c0014233803a2a3a117c3cf000508b65d58b9d003a2b1a114c00b020201ca113c00b15a1088e005840a8033174c01b8019022d085e0018691231d08560058c5e842735e4001420ba296000a101cd25161a007465941ff9e56000a0f9c0030d22150444340b380061d6405941ef8eae1acc309406981ba01a205cc3b90005024605c809083db1c14383813a83cb1a4400141df8d1a000a02fc32d00bd) (ReplayFast.packedGroup 6 0x9a40fc873d00b2012c013808a809f0974137826903f20a3c187800d0e8a1d0c39e803b0612040c02e80ab0d4607ac01192331e0a012c17c808a804f1cf412e802702b1012e001825d058e185424180279d7206d2006c0030172003412e826f04d2011c000828f2576009c018c145022d009e12e826f04d20034023807f00020a3c95d8027007600e40404027804e003612e826f04d200ac023828f006200a4006804b14822bf412a8ac701da2bd2025c25d04de09a4023828f005600a400680230062086c025804f149628e40a78a42809f013c0288ac902462ada028c14f00822aea027cacf160a0e0c560404b84ba09bc1348047051e00ac014800d006201fc10d894f00963e9412b81631b2208fa014c2690e8a1d0c014404b808e090a018c25d04de09a40188af11c922c22023c22f000500c6001825d04de09a4018822f007500e613485b322ba0382018c00304ba09bc134822f061e0bbc12e826f04d20a3c18786ab086500ae05c8002803f023c405801b90aa002e8f986c11955001e5d68131163d000e00182130446000c10980468007001c855801f05fe2d5401593310006082c005813b216234bc2ef8d1e801700ac001800b003633f2005c031000e42ac00f82ff0416002c34b90b5013e205c20b40318056095c10580032142036c10a402b8006082c01582150056007c17f80030416347c015801f05fe000c105827f0e86001c855854303361d140058ffb044a2aa416580388057007c17f8031040600ac000800304fe1d0c00390ab0a86066c3a2800b1ff608945568087007305cc05381d08063001c00f82ff000600c4690402b803e0bfc00380030072000c11d401f800e000c105801f00560a0410a823b0073094c018c25f0a0a175c2ee807b0b3d00ae00f820b0006085400f801b04ad007e11180072156002c001820b0046007c000825f050209ec5aa873d00620224400802b02f200e42cf914114ca031407f82b103620b6c08681c88073000400580030ace01bc1fd81b08063007c183800b00060b741bb815e8057097c07391410b4100861348628803f002c20b8003196e001c85581050672082c001801f05ae0af4139824704ea0a5c3a186e116aa205c06680d900c60b74092815d01d5007e00f800b000e42ac5aa8b850e6e2954010401f8016000c13485cd0c52051c0a88a550606422a00dc0db2141001e001801b000e0a0400f88a3000e0bf406e401fa116006c1114007800e079410581cf21661adc85a40078016082c00f8ffb01de006c29580032142019c090850b00a242cc16b804f05a20b148379021000e40e4126804b0106060c1a6802b10561b34845841720ce07d4709402b81ae149c21481812162422c7cd858f02d5007e84b812d2141006e157820b0426006c16282d10a5608aa005c01f03ca002c06c805705fe00ac00d8003003e079401c805704c209fc39e87430e8a002c17f80d90056018402f90ab0c9a1474018805509f6022414780d705d2024c6ab81eb03261ed415f8d4c80ab07f4377805480bf031c02f90ab0c9a147404281cd0121018600f800b01b2015c17f802b007207940018543091a42ac02fd09702223c4a015c2c5054200aa02bc00b0852011e00182dd211500e6850800b003e079401c827f05fe1d141478047180a449402b90ab00a20b14150838880af150c27d87a480a30464789404782920a3a01cc00b0852428400f81e50416000418a908a8033174c000817e801b097c2d285a1015e01ea005c00b003e0794006823d1bc100360058183003e0794855801b0332067c16b82d1058a41bc7b680f11f3642ac1058007214220ac366850b211612a403090668017007c0f2800d00020a0413d8de103f242ac00c887b00160b1400dcf1302324282005c30f003e079401582a100e6002c00d402b85d20e7a00dc01f03ca000c11482a100e60b6c78981d50222011a00cc01f03ca00341408de1215609ec3a28743061e082c06f80010b120064158801b00530bec175401b80fe006c845805f01ba034200dd03921163f3c85a8f9b09520c740fd810f0a1e032c08f8074801b007c0f2820b004600e400d802901be0c3c95d802b01920824103800d00320ac425490b108b206da015c01f03ca008c124829f017e00343d680508053006c01c801f03ca000c01182ff0f5a090411180291b5a070c0169379056d006e2e98039003e0794001801b04d20b7c0ff8625017a1b8436e81170afe072c0ec808d032e437a00dc023003609fc0fc800c80370c2c95d830f0ba600e4105801f03ca000c3d680a30036040407d82b105b607a4015808100ae15ec0fe80bf002a399420040a386164aec18785d30d4607dc04081c3270a161a040c02d0162034c0b3407fa3aa089a02fc20503960a7c9bc4039803e07940818de1037e263c13482450dc21b7401c858103b20c3201cc039003e0794081898f1bc20bfc13481510c9a086c001802304460b746b5825714862b5457a8abb05722c12028c2230006008c0158dad063500e600f81e51bc209a412286dd037206fa015d37900430adc845401f841609d400f80df000600e485a401f8062091c37082730e860abc18382750006082c0158021042e040c465801f00a214dc95d81fd09e6135a028c42b06de1f3c2a681fc803f0c1c13a81c1055e082c00182730e86))) (q (ReplayFast.packedGroup 6 0x95c0b3813b002a011c54340158fba089403e8087200e400c32d8fea8013001400182230012079400b40098012174c00880030002059c2ec80790052045a004c0050006088c0008015030605f4012860d00121f72012c0050033017407c401584460054868401780a61832004c5d30022133c265928b04dd0016001860b002200042e9800504de1b8412e8581011200240268085010e4e1406280c70bd61ab4012400980220014137825d0ba61b842bf822300020024869831521ed001600080030c16088c00b8019005a07043068049000a011c000817d013a3ba405d8a96800b005c001860b0032088c000802d038218340e280e300de0124044807f0af61f740028485180a2a5a002c02302d20012016c5d30006182c1118011000201e401b811700fe00b402a80298322074c0fb40198002006408b808900fe00ea00cc07f000600040b385d90c16070400b901100323dec2e982231e7a062c15b81a91b5621c406180d70102398c2a240198002022403f8fb71e7a062400a40178ba6000c3058223000215fc01b807f0382057c0b385d91e7a439c08d90f4800700040018075003200e40148017011200f4017803b82ce011c0b7806100960adc16483150eee02448058fad093e413a017c00300ea006401c80290002005c01e8089002209bc3708d7b001219e403882b68053000c03a80190072004400081e504de078c37080891af6002426586790029006600180750b96004400c804f0afe1b840f2826e8033000c03a8011003209bc0f186e1005235ea00cc00303be0b7200ac047056d000e1118003003200542e5803b0c3a00bc08b85870c3207142f390cb21a216b47e9402f805200ba00cc0030446006400a8017005e002402890d2802f005c0f1401980720056000801519e5000e000801500ba00640018039193d000e2e98011009e15fc370800304dd006611181e500a5005611180110002005400c805b0ba6017c04485870b021324143405f80ba00043e78d6a80b7012400a40558a3e4cc44be81dc80a700442e9826f0dc215fc00490d28093000400c8223008e05f410c8d6a8033088c00c80490012434c02880178022011c0ef80171555014600084c9004601bc11180110b960f941cc8129011200f43ee804703be018402c8045000a0b9c27d83051489012611180110ede35ec370826f03ca00be01e815e8033187400c8d6a802b088c00a802f007701540f1805300a200a2017c0150446000400c802f009e35ac01685eb0106070a017c5d3000215fc01b81c11ad500561ba803904460da40178015040617948684015807207dc08b81b30252005201cc011270d00be00081c10bae0da410187070eaa223c8db8143005d009e3ee805f01150046008805d054632da00ac60d009100463a18269008e00442d981db0022011c0438001005605f4039826900a6070c06280c70bd61aac013802480230004015804702fa00e4011873d00c60044049803b002a07a402d80051dd1016e0f4826900020a6c03580b100b605d486f811680d70004015826900d60adc016405b84d2000402d8175220d00561348743033600440398063002900ee008874300e609a40318543033600568fd801480230004015804702fa00e40398269009a156c2a18673041a004433c830321a500e60398269008e00ec01c804c812701cc1e1409181b63cba046c353111e224444a91b70f521e641b69393261d022e86690d30d8641da02ac1e500fe00b2027c047009e003402880df0002045c147805d06120154103813d001a00ac0f284d9010e04fa02ac05d06120a7c11b4051809e174c2c086e103ca0a52027c05d08de075c0278001032601542bd85d3001a014426584cd010e00ac0e5808b03b2023416f80df027d023600082830381022e2e9805d0299000e0b68002807b00f400140899382000a043c2c1000502160d1800281070694001407f85b2000a039c26d000501be133800280c70994001406185aa000a02fc2d300050166167800280af0b3400140558342000a028c02900ba11bc0eb804f0546079471f80030342017418481d90515013e39e86dd00f20254137809726a613342244029801a4574014848508ee075c0278079012a073c04c935310bd013e00181cb005212140ec915d0342174c0278051009a08040e2800902e10146001826d0321013e00185d303ee0aac0c8826d009900a6001915d009e013413680290f960764444404f800600a48ae857b0342174c27980090556072c0d381710c0609b406a4029800645742bd81a10ba6437c0ec81cb011a00a41008157032a0302014d15d009a00a4025c2c3000500a600185d322ba013413681d921be075c04c8190801b05bc006402784ba3a2a006c003045e09741378269001a0a3c0fc818f05590036001800d004609741378269061e1d1401381d724660be46a18340804f0974137826903f200ac014830f051e003403f804f004e012c05086a30e8a1d0c0f580a5024e01441548f2280a309741378269061e0a3c006802b00fe00a402780270096028435187430e8a07ac05281f9024e000c12e86ab05f219b415d84268097000c48c825d04de09a416684d901ee0a6c05480f5153a0ff45d1402784d20c3c3a287430e7a097405584c325ba116c01380ad03d60c84241820506b63ae408440278046) (q (ReplayFast.packedGroup 5 0x2fca005c1df0005001e1fa869701362514032824d111e22448db87a90f6646449878043021609c400987c304222d0a001c0470006291c00380030465001e5558003804600ac0008003001e04c467380010022003c001813104aa04ac097800b001a0a4c003818503160874110801506a602347558709261e467c3a880e50d3e146c3d48829101a106435c86bb026a04cc00b80670b16113c08a86d0802f000466540078002000c007813104aa0044005800d0526204c20d880d0f5202cc000813104aa001c3d0813a801b00040348034801700040088183001e000c0988255002e00d48ce82251012203c40991230f2a4c240f785d70bba002c006813b12322bd200bc0010022003c001813104aa09a4149828903e6005c1a9808d067a04ec2e78186802f00041348255030624ec00385cf0d2e204c0a8821b030a00847d281371f750046000800f000604c415a400380060dd2006c00104aa2eac0768cc880070034001802b04b10036006800300562b32006c00d002201b400e8c2a8023005c0088e03181500460088ca4802f000c015801580022eba008c2930022000c0158bce8023000c000802b0022202c047822c80230004015822d011e006a006c00100060044149800d00562ecc00f8bd280230004001801100562eca008c003002200ac7018b7a8023000c0158bbc801b000c015823e801701ec17287430011000e000800304aa0d4c815846705ee0a1412d4003a32246dc40587e922460a340008003001a46448db880b0fde1e5466782930016335a006c00123221fa43f98163037a4c3c6084005a32246dc40587e90fe6448c98781af08823aac1fa81610a360c7c20c80330835000e8c887ef0f2246dc40587e92246393c00191910fd2448c3f787950f2227f41a9902b2092153c23387f303060e0412f829304de1d0c00280090bae3efc69282851615002612f83dd00ed001612f930f0882056c1074003851a329c67e801d1609000601580010006182c0028009008e0a3c95d8011001a00040f6821b006217746c74011800a000c305804700020a3c95d87ad0012088c6b58003000a008c02380010012003410d825702762a6c5de8c19168e46741ac870d1076176c4058773053204bc3fd82ed07ad002616e81df0ce603e2002c0050032005400080050006182c00481c1022e0224151822300be011c008824f0fba01f401340118006088c008822520090046001800500120004111860b0382045c044801500be011c09485d3006e0dac0a0801100460794022826f09b20b9c37186df00ae021c1358408802b001400080030c1600240e081170112004413c805d0446) (ReplayFast.packedGroup 3 0x230016000c00380010056011c0078009000e00345078aa917aa04c40208301000900360038d2e8003000466d40059bda0012004c007042a000e0b78002800f000c005802b008e002452d8009001a1a5c33b800b0056011c007824f0606001a004c009002200040058c968023002c004800d0d2e003c178800b0056023c0f38ba28013000402c8061001600241908af68013003c006869700160024015808f111e4a847558b7280130004005802b04aa092c0989253060200fc0008255026200ac02387e90fde448c3c88db71c9e41244fe85d704ae153c004400d801634ca003c813000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39494 : (runProg 6 (evenMask 217) (s39494,get4 s39494 0) p39494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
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
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s39494 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R Z7452 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),(R Z4648 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1578,(R (R (R Z5528 u53 53) u93 93) u117 117),Z1578,Z1578⟩,⟨Z2449,(R (R Z6336 u44 44) u108 108),Z2449,Z2449⟩⟩,⟨⟨(R u84 Z187 84),Z3863,(R (R Z7727 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z902 84),Z4840,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1753,Z5680,Z1753,Z1753⟩,⟨Z2695,(R (R (R Z6556 u28 28) u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z368 71),(R Z4258 u93 93),Z7835,(R u71 Z368 71)⟩,⟨Z1114,(R (R (R Z5281 u22 22) u53 53) u117 117),Z1114,Z1114⟩,⟨(R Z1974 u118 118),(R Z5810 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3021 57),(R (R Z6814 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z545,(R Z4416 u93 93),Z545,Z545⟩,⟨Z1341,Z5433,Z1341,Z1341⟩,⟨(R Z2185 u108 108),Z6080,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3353,(R Z7192 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z775,(R (R Z4692 u50 50) u127 127),Z775,Z775⟩,⟨Z1633,(R (R (R Z5562 u53 53) u93 93) u117 117),Z1633,Z1633⟩,⟨Z2495,Z6400,Z2495,Z2495⟩⟩,⟨⟨(R u78 Z287 78),Z3967,(R (R (R (R Z7750 u28 28) u44 44) u99 99) u108 108),(R u78 Z287 78)⟩,⟨(R Z942 u20 20),(R Z4882 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1773,(R (R Z5719 u38 38) u50 50),Z1773,Z1773⟩,⟨Z2842,(R (R Z6616 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4300 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),(R (R Z5323 u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6852 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z584,(R (R Z4456 u53 53) u117 117),Z584,Z584⟩,⟨Z1389,(R Z5456 u38 38),Z1389,Z1389⟩,⟨(R (R Z2237 u99 99) u108 108),Z6172,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3422,(R Z7256 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R (R Z7601 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u78 Z799 78),(R Z4774 u22 22),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1653,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1653,Z1653⟩,⟨(R Z2556 u117 117),Z6446,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4016,(R Z7777 u99 99),(R u71 Z319 71)⟩,⟨(R u84 Z1004 84),(R (R Z5207 u22 22) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1837,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1837,Z1837⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z6660 u44 44) u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u78 Z473 78),Z4338,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1209 84),(R Z5384 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2074,Z5962,Z2074,Z2074⟩,⟨(R u126 Z3199 126),(R (R Z6880 u44 44) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,(R Z4518 u38 38),Z625,Z625⟩,⟨Z1433,(R Z5482 u50 50),Z1433,Z1433⟩,⟨Z2347,Z6216,Z2347,Z2347⟩,⟨Z3472,(R Z7310 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,Z7630,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),Z4811,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,(R Z6506 u99 99),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4210 u22 22) u38 38),Z7806,(R u7 Z336 7)⟩,⟨(R u84 Z1020 84),(R Z5235 u22 22),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1897 u53 53),(R (R Z5778 u50 50) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2956 121),Z6710,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z499,(R (R Z4380 u38 38) u93 93),Z499,Z499⟩,⟨(R u121 Z1271 121),(R (R Z5413 u53 53) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R (R Z6016 u44 44) u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R (R Z7049 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z696 78),Z4590,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u126 Z1541 126),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,(R (R Z6280 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3545,(R (R Z7393 u44 44) u108 108),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R (R Z7464 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u71 Z739 71),Z4666,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u93 93),(R (R (R Z5536 u38 38) u50 50) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2453 u127 127),Z6350,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7735 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z906 84),(R Z4852 u38 38),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1757,(R Z5693 u50 50),Z1757,Z1757⟩,⟨(R u84 Z2702 84),Z6572,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z387,(R Z4272 u38 38),(R (R Z7844 u44 44) u108 108),Z387⟩,⟨(R Z1127 u118 118),(R (R Z5292 u22 22) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z551,(R Z4426 u38 38),Z551,Z551⟩,⟨(R Z1363 u28 28),(R Z5437 u50 50),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3660,(R (R Z7561 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R Z779 u14 14),(R Z4706 u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1638,(R (R Z5572 u50 50) u93 93),Z1638,Z1638⟩,⟨(R Z2503 u108 108),(R Z6412 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z292,Z3986,(R (R (R Z7755 u28 28) u44 44) u108 108),Z292⟩,⟨(R u84 Z947 84),(R Z4889 u50 50),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1790,Z1790⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6632 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z440,(R Z4312 u127 127),Z440,Z440⟩,⟨(R u71 Z1165 71),(R Z5346 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u99 99),(R Z5852 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3102,(R (R Z6859 u44 44) u108 108),Z3102,Z3102⟩⟩,⟨⟨(R Z594 u108 108),(R Z4467 u127 127),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1393,Z5464,Z1393,Z1393⟩,⟨(R Z2241 u99 99),Z6182,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3428,Z7264,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R (R Z7608 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z809,(R Z4782 u22 22),Z809,Z809⟩,⟨Z1657,(R Z5616 u127 127),Z1657,Z1657⟩,⟨(R Z2607 u118 118),Z6460,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4026 u50 50),(R Z7781 u99 99),(R u71 Z324 71)⟩,⟨(R u84 Z1008 84),(R Z5213 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1856,(R Z5755 u50 50),Z1856,Z1856⟩,⟨(R u57 Z2941 57),Z6672,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4350,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2080 u120 120),Z5976,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3206 126),(R (R Z6955 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4534 u38 38),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1437 84),(R Z5487 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6232,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3495,(R Z7353 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R Z7672 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z4818 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1714,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1714,Z1714⟩,⟨Z2646,(R (R Z6518 u44 44) u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z340 7),(R Z4218 u22 22),(R (R Z7813 u44 44) u108 108),(R u7 Z340 7)⟩,⟨Z1034,(R Z5253 u22 22),Z1034,Z1034⟩,⟨Z1919,(R Z5790 u50 50),Z1919,Z1919⟩,⟨(R u121 Z2960 121),(R (R Z6744 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z515,(R Z4388 u93 93),Z515,Z515⟩,⟨Z1288,(R (R Z5420 u38 38) u93 93),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6028,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,(R (R Z7103 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z702 78),Z4604,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5511 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2417,Z6296,Z2417,Z2417⟩,⟨Z3563,(R Z7413 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3619,(R (R Z7483 u44 44) u108 108),(R u1 Z17 1)⟩,⟨(R u71 Z746 71),(R Z4674 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1604 u127 127),(R (R Z5550 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6360,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3883,(R Z7740 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z910,(R (R Z4864 u53 53) u117 117),Z910,Z910⟩,⟨Z1761,(R (R Z5698 u53 53) u117 117),Z1761,Z1761⟩,⟨(R u84 Z2712 84),(R (R Z6588 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z401 1),Z4284,(R (R Z7851 u44 44) u108 108),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6843 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4437,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1372,(R Z5442 u127 127),Z1372,Z1372⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z3382,Z7235,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7577,(R u65 Z33 65)⟩,⟨(R u78 Z785 78),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1642,(R (R Z5580 u93 93) u127 127),Z1642,Z1642⟩,⟨(R u57 Z2521 57),(R Z6424 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3994 u93 93),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u7 Z304 7)⟩,⟨Z969,Z4896,Z969,Z969⟩,⟨Z1821,(R Z5736 u38 38),Z1821,Z1821⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R (R Z6640 u44 44) u99 99) u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z456,Z4320,Z456,Z456⟩,⟨(R u71 Z1172 71),(R (R Z5359 u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u56 Z2047 56),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3118 u108 108),(R Z6867 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z598 u108 108),Z4478,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1425 84),Z5471,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6196 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R (R Z7279 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3757,(R Z7615 u99 99),(R u65 Z66 65)⟩,⟨(R u1 Z821 1),(R (R Z4795 u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1666 1),Z5625,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u118 118),Z6476,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4046 u127 127),(R (R Z7791 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u84 Z1012 84),(R (R Z5222 u22 22) u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5761,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6684,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4356 u53 53) u117 117),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1235,(R Z5397 u50 50),Z1235,Z1235⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7005 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4550 u38 38) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1443,Z5492,Z1443,Z1443⟩,⟨(R u126 Z2391 126),Z6248,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3503,(R Z7359 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z156,Z3837,(R Z7694 u28 28),Z156⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4825 u93 93) u127 127),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1741,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1741,Z1741⟩,⟨(R Z2663 u99 99),Z6528,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4230 u22 22) u50 50),(R Z7825 u99 99),(R u7 Z344 7)⟩,⟨(R Z1049 u53 53),(R (R Z5261 u22 22) u38 38),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1923 u117 117),(R Z5796 u50 50),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2964 121),(R (R Z6775 u44 44) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z523,(R (R Z4400 u50 50) u93 93),Z523,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5424 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨Z3326,(R Z7138 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4620 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1557,(R (R Z5515 u50 50) u93 93),Z1557,Z1557⟩,⟨Z2425,Z6308,Z2425,Z2425⟩,⟨Z3570,Z7439,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7497 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z754,(R (R (R Z4680 u50 50) u53 53) u117 117),Z754,Z754⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5558 u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6380,Z2482,Z2482⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3915,(R Z7745 u28 28),(R (R Z268 u14 14) u22 22)⟩,⟨Z935,Z4874,Z935,Z935⟩,⟨Z1767,(R Z5712 u38 38),Z1767,Z1767⟩,⟨(R u56 Z2831 56),(R Z6602 u99 99),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4296,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5831 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z6847 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,Z4450,Z577,Z577⟩,⟨Z1381,(R (R Z5450 u53 53) u117 117),Z1381,Z1381⟩,⟨(R Z2214 u44 44),Z6148,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3388,(R Z7252 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z794,(R Z4769 u22 22),Z794,Z794⟩,⟨Z1649,(R Z5592 u50 50),Z1649,Z1649⟩,⟨(R u121 Z2541 121),(R (R Z6436 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4002,(R Z7768 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1000 84),(R Z5196 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1828,(R (R Z5741 u38 38) u50 50),Z1828,Z1828⟩,⟨(R u56 Z2885 56),(R Z6650 u99 99),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u78 Z467 78),Z4330,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1182,(R Z5376 u50 50),Z1182,Z1182⟩,⟨Z2058,(R (R (R Z5865 u53 53) u117 117) u127 127),Z2058,Z2058⟩,⟨(R Z3123 u108 108),Z6876,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R u84 Z1429 84),Z5476,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2342,(R Z6206 u99 99),Z2342,Z2342⟩,⟨Z3447,(R (R Z7288 u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,Z7626,(R u65 Z70 65)⟩,⟨(R u65 Z840 65),Z4806,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),(R Z5632 u50 50),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2620,Z6492,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),(R Z4194 u22 22),Z7796,(R u71 Z332 71)⟩,⟨(R u84 Z1016 84),(R (R Z5228 u22 22) u93 93),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5773 u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u121 Z2952 121),(R (R Z6698 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z490,(R Z4368 u127 127),Z490,Z490⟩,⟨(R u57 Z1248 57),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),(R Z6004 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R (R Z7027 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4570,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5497 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z6264,Z2402,Z2402⟩,⟨Z3519,(R Z7382 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3859,(R (R Z7708 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z895,(R (R Z4834 u53 53) u117 117),Z895,Z895⟩,⟨Z1749,Z5672,Z1749,Z1749⟩,⟨(R u56 Z2671 56),(R (R Z6544 u28 28) u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4246 u22 22),(R (R (R Z7829 u44 44) u99 99) u108 108),(R u71 Z364 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5273 u22 22) u53 53) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1961,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1961,Z1961⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6796 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z540,(R (R (R Z4406 u53 53) u93 93) u117 117),Z540,Z540⟩,⟨Z1337,(R Z5429 u93 93),Z1337,Z1337⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6064 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3339,(R (R Z7163 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4636 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,(R (R Z5520 u93 93) u127 127),Z1563,Z1563⟩,⟨Z2432,Z6320,Z2432,Z2432⟩,⟨Z3589,(R Z7448 u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7454 u99 99),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),(R Z4650 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R (R Z5531 u93 93) u127 127),Z1579,Z1579⟩,⟨(R Z2450 u127 127),Z6340,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨Z189,Z3864,(R (R Z7728 u44 44) u108 108),Z189⟩,⟨(R u84 Z903 84),(R Z4843 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1754,(R Z5686 u127 127),Z1754,Z1754⟩,⟨(R u84 Z2696 84),(R Z6560 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4260 u93 93),(R (R Z7837 u44 44) u108 108),(R u71 Z369 71)⟩,⟨(R Z1124 u118 118),(R Z5283 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1975 u118 118),(R (R (R Z5813 u53 53) u117 117) u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3022 57),Z6817,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z546,(R (R Z4418 u93 93) u127 127),Z546,Z546⟩,⟨Z1355,Z5434,Z1355,Z1355⟩,⟨(R Z2186 u108 108),Z6084,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3355,(R (R Z7198 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R (R Z7542 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z776,(R (R Z4696 u53 53) u117 117),Z776,Z776⟩,⟨Z1634,(R (R Z5565 u93 93) u127 127),Z1634,Z1634⟩,⟨Z2500,Z6404,Z2500,Z2500⟩⟩,⟨⟨(R u78 Z288 78),(R Z3971 u127 127),(R (R Z7751 u28 28) u99 99),(R u78 Z288 78)⟩,⟨Z943,(R Z4883 u50 50),Z943,Z943⟩,⟨Z1779,(R Z5720 u38 38),Z1779,Z1779⟩,⟨(R Z2851 u53 53),Z6620,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4306,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1158 71),(R Z5326 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5841 u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6853,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z586,Z4462,Z586,Z586⟩,⟨Z1390,(R (R Z5458 u38 38) u50 50),Z1390,Z1390⟩,⟨(R Z2238 u108 108),Z6174,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3424,(R Z7258 u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7602,(R u1 Z43 1)⟩,⟨(R u78 Z800 78),(R Z4775 u22 22),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1654,(R (R Z5607 u38 38) u127 127),Z1654,Z1654⟩,⟨Z2589,Z6448,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z320 71),Z4018,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u71 Z320 71)⟩,⟨(R u84 Z1005 84),(R Z5209 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1839 u44 44),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2897 56),Z6664,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z476,Z4340,Z476,Z476⟩,⟨Z1210,(R (R Z5386 u53 53) u117 117),Z1210,Z1210⟩,⟨(R Z2077 u120 120),Z5964,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R (R Z6913 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4526 u38 38),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1434 84),Z5483,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2377 126),(R (R Z6218 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,(R Z7325 u99 99),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,Z7631,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R Z4812 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5642 u50 50) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6508 u99 99),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4212 u22 22) u38 38),(R (R Z7808 u44 44) u108 108),(R u7 Z337 7)⟩,⟨(R u84 Z1021 84),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1898,(R (R Z5779 u53 53) u117 117),Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z6712,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,(R Z4382 u93 93),Z503,Z503⟩,⟨(R u121 Z1276 121),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2119 121),Z6020,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7072 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z699 78),Z4594,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5508 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2412,Z6284,Z2412,Z2412⟩,⟨Z3546,Z7396,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R (R (R Z7470 u44 44) u99 99) u108 108),(R u1 Z14 1)⟩,⟨(R u71 Z740 71),(R Z4670 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2454,Z6352,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z907,(R (R Z4853 u38 38) u50 50),Z907,Z907⟩,⟨Z1758,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1758,Z1758⟩,⟨Z2706,(R Z6576 u99 99),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R (R Z7845 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R Z1128 u118 118),(R (R (R Z5294 u22 22) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),Z5821,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨(R Z1364 u28 28),Z5438,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,Z6100,Z2200,Z2200⟩,⟨Z3375,Z7218,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7562 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R Z780 u14 14),(R Z4708 u127 127),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1639,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z1639,Z1639⟩,⟨Z2504,Z6416,Z2504,Z2504⟩⟩,⟨⟨(R u78 Z293 78),Z3988,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u78 Z293 78)⟩,⟨(R u84 Z948 84),(R (R (R Z4890 u50 50) u53 53) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R (R Z5731 u38 38) u127 127),Z1791,Z1791⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6634 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z443,(R Z4314 u93 93),Z443,Z443⟩,⟨(R u71 Z1167 71),(R (R Z5348 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2030,Z2030⟩,⟨Z3104,Z6861,Z3104,Z3104⟩⟩,⟨⟨(R Z595 u108 108),(R Z4468 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1421,(R Z5467 u50 50),Z1421,Z1421⟩,⟨Z2295,Z6184,Z2295,Z2295⟩,⟨Z3430,(R (R Z7268 u44 44) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,Z7610,(R u65 Z63 65)⟩,⟨Z811,(R (R Z4783 u22 22) u127 127),Z811,Z811⟩,⟨Z1658,(R Z5619 u50 50),Z1658,Z1658⟩,⟨(R Z2608 u118 118),Z6464,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R (R Z7783 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u84 Z1009 84),(R Z5217 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1857,(R (R Z5757 u53 53) u117 117),Z1857,Z1857⟩,⟨(R u57 Z2945 57),(R (R Z6674 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,Z4352,Z480,Z480⟩,⟨Z1222,(R Z5391 u50 50),Z1222,Z1222⟩,⟨(R Z2081 u120 120),Z5978,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),(R Z6992 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1438 84),(R Z5488 u50 50),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),Z6236,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z7354 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R (R Z7678 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R (R Z4820 u50 50) u93 93),Z859,Z859⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5652 u127 127),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R Z2660 u99 99),(R (R Z6520 u44 44) u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4220 u22 22),Z7817,(R u7 Z341 7)⟩,⟨(R Z1044 u22 22),(R (R (R Z5254 u22 22) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1920 u117 117),(R (R Z5792 u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2961 121),(R Z6754 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z518,(R Z4392 u93 93),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5421 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6036,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z7124 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4606 u53 53) u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1553,(R Z5512 u93 93),Z1553,Z1553⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨Z3564,Z7414,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R (R Z7484 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z748 71),(R (R (R Z4677 u50 50) u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5551 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6364 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3885,(R Z7742 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z915,Z4868,Z915,Z915⟩,⟨Z1762,(R (R Z5703 u53 53) u117 117),Z1762,Z1762⟩,⟨(R Z2713 u120 120),Z6592,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4290 u50 50),Z7852,(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R (R Z5301 u22 22) u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R Z5826 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z573,Z4440,Z573,Z573⟩,⟨Z1373,(R Z5443 u38 38),Z1373,Z1373⟩,⟨(R Z2210 u44 44),Z6120,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3384,(R (R Z7244 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7588 u28 28),(R u65 Z34 65)⟩,⟨(R u78 Z787 78),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1643,(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),Z1643,Z1643⟩,⟨(R u57 Z2522 57),Z6428,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3996 u93 93),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u7 Z305 7)⟩,⟨(R u84 Z997 84),(R Z4897 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R (R Z5737 u38 38) u127 127),Z1822,Z1822⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6644 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z460,Z4322,Z460,Z460⟩,⟨(R u71 Z1174 71),Z5361,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2048,(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),Z2048,Z2048⟩,⟨Z3119,(R Z6868 u99 99),Z3119,Z3119⟩⟩,⟨⟨Z599,Z4482,Z599,Z599⟩,⟨Z1426,(R Z5472 u127 127),Z1426,Z1426⟩,⟨Z2334,Z6198,Z2334,Z2334⟩,⟨Z3443,(R (R Z7283 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,Z7622,(R u65 Z67 65)⟩,⟨(R u1 Z823 1),(R Z4799 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1669 1),(R Z5626 u50 50),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2613,(R (R Z6480 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z329 71),(R Z4048 u127 127),(R (R Z7792 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5767 u127 127),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u121 Z2949 121),Z6688,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z484 78),Z4362,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u57 Z1239 57),(R (R Z5399 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2089 57),(R Z5992 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7012 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4554,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1461,(R Z5493 u127 127),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6252,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,(R (R Z7366 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3841,(R Z7695 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z891 84),Z4831,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1743,(R Z5661 u38 38),Z1743,Z1743⟩,⟨(R Z2664 u99 99),Z6530,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4238 u22 22) u53 53) u117 117),(R Z7826 u99 99),(R u71 Z361 71)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1951,(R (R Z5798 u53 53) u117 117),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6783 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z529,(R Z4402 u93 93),Z529,Z529⟩,⟨Z1317,(R (R Z5425 u50 50) u93 93),Z1317,Z1317⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6052,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3333,(R (R Z7141 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),Z4624,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,(R Z5516 u93 93),Z1558,Z1558⟩,⟨Z2426,(R Z6312 u28 28),Z2426,Z2426⟩,⟨Z3572,(R (R Z7440 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7502 u28 28),(R u65 Z22 65)⟩,⟨Z758,(R Z4686 u50 50),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5559 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R (R Z6386 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3923,(R Z7746 u28 28),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z938 u20 20),(R Z4875 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1768,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1768,Z1768⟩,⟨(R u56 Z2832 56),(R Z6604 u99 99),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4297 u53 53) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z6848,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨Z1384,(R Z5453 u127 127),Z1384,Z1384⟩,⟨Z2215,Z6152,Z2215,Z2215⟩,⟨Z3390,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3713,(R Z7594 u28 28),(R u1 Z39 1)⟩,⟨(R u78 Z796 78),(R (R Z4770 u22 22) u93 93),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1650,(R (R Z5594 u53 53) u117 117),Z1650,Z1650⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4006 u38 38),(R Z7769 u99 99),(R u7 Z316 7)⟩,⟨(R u84 Z1001 84),(R Z5199 u22 22),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1830,(R (R (R Z5742 u38 38) u50 50) u127 127),Z1830,Z1830⟩,⟨(R u56 Z2888 56),(R Z6652 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z469,Z4332,Z469,Z469⟩,⟨(R u56 Z1191 56),(R (R Z5378 u53 53) u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2061,(R Z5868 u127 127),Z2061,Z2061⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6877,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4498 u53 53) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1430,(R (R Z5477 u53 53) u117 117),Z1430,Z1430⟩,⟨Z2344,(R Z6208 u99 99),Z2344,Z2344⟩,⟨Z3469,(R (R Z7289 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7627 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R Z4807 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R (R Z5634 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R Z6496 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z333 71),(R Z4196 u22 22),(R Z7798 u99 99),(R u71 Z333 71)⟩,⟨(R u84 Z1017 84),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R Z5774 u50 50),Z1871,Z1871⟩,⟨(R u121 Z2953 121),(R (R Z6700 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,(R Z4370 u93 93),Z493,Z493⟩,⟨(R u57 Z1253 57),(R (R Z5407 u50 50) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2099 57),Z6008,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R (R Z7031 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4582,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5498 u50 50) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z6268 u99 99),Z2403,Z2403⟩,⟨Z3521,Z7387,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3860,(R (R (R Z7714 u44 44) u99 99) u108 108),(R u84 Z181 84)⟩,⟨Z897,(R Z4837 u127 127),Z897,Z897⟩,⟨Z1750,Z5673,Z1750,Z1750⟩,⟨(R u56 Z2672 56),(R Z6548 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4248 u22 22),(R Z7830 u99 99),(R u71 Z365 71)⟩,⟨Z1103,(R Z5275 u22 22),Z1103,Z1103⟩,⟨Z1963,(R Z5805 u50 50),Z1963,Z1963⟩,⟨Z3018,(R (R Z6802 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z541,(R (R (R Z4407 u53 53) u93 93) u117 117),Z541,Z541⟩,⟨Z1338,(R (R Z5430 u93 93) u127 127),Z1338,Z1338⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨Z3341,(R (R Z7167 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4642,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1564,(R (R Z5521 u38 38) u93 93),Z1564,Z1564⟩,⟨Z2434,(R Z6324 u99 99),Z2434,Z2434⟩,⟨Z3591,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R (R Z7457 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u71 Z733 71),Z4654,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R Z5534 u38 38) u93 93),Z1584,Z1584⟩,⟨(R Z2451 u127 127),Z6344,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z194,Z3866,(R (R Z7729 u44 44) u108 108),Z194⟩,⟨(R u84 Z904 84),Z4847,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,(R Z5687 u50 50),Z1755,Z1755⟩,⟨Z2700,(R Z6564 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z370 71),Z4264,(R (R Z7838 u44 44) u108 108),(R u71 Z370 71)⟩,⟨(R Z1125 u118 118),(R (R Z5284 u22 22) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1976 u118 118),(R Z5816 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3029 57),(R (R Z6825 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z547,(R (R Z4420 u93 93) u127 127),Z547,Z547⟩,⟨Z1358,Z5435,Z1358,Z1358⟩,⟨Z2187,(R (R Z6086 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R (R (R Z7548 u44 44) u99 99) u108 108),(R u65 Z27 65)⟩,⟨Z777,Z4702,Z777,Z777⟩,⟨Z1635,(R (R Z5566 u50 50) u93 93),Z1635,Z1635⟩,⟨(R Z2501 u108 108),Z6406,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u78 Z290 78),(R Z3982 u22 22),(R (R Z7752 u28 28) u99 99),(R u78 Z290 78)⟩,⟨(R u84 Z944 84),Z4887,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1787,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1787,Z1787⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6622,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4308,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1161 71),(R (R Z5334 u50 50) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R Z5842 u50 50) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6856 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z589,Z4464,Z589,Z589⟩,⟨Z1391,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1391,Z1391⟩,⟨(R (R Z2239 u99 99) u108 108),Z6176,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3425,(R (R Z7261 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,Z7603,(R u1 Z44 1)⟩,⟨Z803,(R (R Z4778 u22 22) u50 50),Z803,Z803⟩,⟨Z1655,(R Z5611 u50 50),Z1655,Z1655⟩,⟨Z2596,Z6452,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z321 71),Z4020,(R Z7779 u99 99),(R u71 Z321 71)⟩,⟨(R u84 Z1006 84),(R Z5210 u22 22),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1843 u44 44),Z5753,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6666,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4342,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1213 84),Z5388,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2078,Z5968,Z2078,Z2078⟩,⟨(R u126 Z3203 126),Z6931,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4529 u38 38) u50 50),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1435 84),(R (R Z5484 u53 53) u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2380 126),(R (R Z6220 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7329,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R Z7643 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z4813 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1706 u99 99),(R (R Z5643 u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2635,Z6512,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),(R Z4214 u22 22),Z7810,(R u7 Z338 7)⟩,⟨(R u84 Z1022 84),(R Z5249 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1899,Z5781,Z1899,Z1899⟩,⟨(R u121 Z2958 121),(R (R Z6727 u44 44) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z512,(R Z4384 u93 93),Z512,Z512⟩,⟨(R u121 Z1277 121),(R Z5418 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2121 121),Z6022,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R (R Z7078 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z700 78),(R Z4598 u50 50),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u126 Z1544 126),(R Z5509 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6288,Z2413,Z2413⟩,⟨Z3547,(R Z7401 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R Z7471 u99 99),(R u1 Z15 1)⟩,⟨(R u71 Z742 71),(R Z4672 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5541 u38 38) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2463,Z6356,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R Z7738 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z908,(R Z4854 u38 38),Z908,Z908⟩,⟨Z1759,(R Z5696 u50 50),Z1759,Z1759⟩,⟨(R u84 Z2707 84),Z6580,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,Z7848,(R u1 Z392 1)⟩,⟨Z1129,(R (R Z5297 u22 22) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5822 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R (R Z6841 u28 28) u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4434,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),(R (R Z5439 u53 53) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z6102,Z2204,Z2204⟩,⟨Z3376,(R (R Z7223 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R Z7571 u99 99),(R u65 Z31 65)⟩,⟨(R Z782 u14 14),(R (R Z4716 u53 53) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1640,(R (R (R Z5576 u50 50) u93 93) u127 127),Z1640,Z1640⟩,⟨(R Z2505 u108 108),Z6420,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z296,Z3990,(R Z7760 u28 28),Z296⟩,⟨(R u84 Z950 84),(R (R Z4893 u50 50) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,(R (R Z5732 u38 38) u50 50),Z1818,Z1818⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6636 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z450,(R Z4316 u93 93),Z450,Z450⟩,⟨(R u71 Z1169 71),Z5356,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2036 56),(R Z5855 u50 50),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3106,(R Z6864 u99 99),Z3106,Z3106⟩⟩,⟨⟨(R Z596 u108 108),(R Z4470 u38 38),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1422 84),Z5468,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2310,Z6188,Z2310,Z2310⟩,⟨Z3433,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3755,(R Z7612 u99 99),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R Z4788 u38 38),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R (R Z5621 u53 53) u117 117),Z1659,Z1659⟩,⟨Z2610,(R Z6468 u99 99),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z326 71),Z4042,(R (R Z7787 u44 44) u108 108),(R u71 Z326 71)⟩,⟨(R u84 Z1010 84),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1860,Z5759,Z1860,Z1860⟩,⟨(R u57 Z2946 57),(R (R Z6676 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z481,(R (R Z4354 u53 53) u117 117),Z481,Z481⟩,⟨(R u84 Z1225 84),(R (R Z5393 u53 53) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2082 u120 120),Z5980,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4546 u38 38),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1439,Z5489,Z1439,Z1439⟩,⟨(R u126 Z2388 126),Z6240,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z7355 u28 28) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3833,(R Z7692 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z4821 u93 93),Z864,Z864⟩,⟨Z1739,(R Z5653 u38 38),Z1739,Z1739⟩,⟨Z2661,Z6524,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z342 7),(R Z4222 u22 22),(R Z7822 u99 99),(R u7 Z342 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5257 u22 22) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1921 u117 117),Z5794,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6760 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,(R Z4394 u93 93),Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5422 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6040,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z704 78),Z4614,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1554,(R Z5513 u93 93),Z1554,Z1554⟩,⟨Z2420,Z6300,Z2420,Z2420⟩,⟨Z3566,(R (R Z7419 u44 44) u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7485 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u71 Z749 71),(R (R (R Z4678 u50 50) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R Z5552 u93 93),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),Z6368,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3886,(R Z7743 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z917,Z4869,Z917,Z917⟩,⟨Z1763,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1763,Z1763⟩,⟨Z2825,Z6596,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4292 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5827 u50 50) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),(R Z6845 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,Z4444,Z574,Z574⟩,⟨Z1374,Z5444,Z1374,Z1374⟩,⟨(R Z2212 u44 44),Z6134,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3385,(R Z7248 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R (R Z7590 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R u78 Z788 78),(R Z4730 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1644,(R (R Z5586 u93 93) u127 127),Z1644,Z1644⟩,⟨(R (R Z2530 u50 50) u53 53),Z6432,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩⟩,⟨⟨(R u7 Z306 7),Z3998,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z998 84),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1824,(R (R Z5738 u38 38) u50 50),Z1824,Z1824⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6646 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4326 u38 38),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1175 71),(R (R Z5367 u38 38) u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u38 38),(R (R Z5862 u50 50) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3120 u108 108),(R (R Z6870 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z612,(R Z4490 u50 50),Z612,Z612⟩,⟨Z1427,Z5473,Z1427,Z1427⟩,⟨Z2336,Z6200,Z2336,Z2336⟩,⟨Z3445,Z7286,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R (R Z7623 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u1 Z825 1),Z4800,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),(R (R Z5628 u53 53) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2616,Z6484,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z330 71),(R Z4190 u22 22),(R (R Z7793 u44 44) u108 108),(R u71 Z330 71)⟩,⟨(R u84 Z1014 84),(R (R Z5226 u22 22) u93 93),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1867 u99 99),(R Z5768 u50 50),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2950 121),(R (R Z6692 u44 44) u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z485 78),Z4364,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1242 57),(R Z5402 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2091 57),Z5994,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7018 u44 44) u99 99) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4562,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1464,(R Z5494 u50 50),Z1464,Z1464⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6256 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3506,Z7369,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z163,Z3854,(R Z7696 u28 28),Z163⟩,⟨(R u84 Z892 84),(R Z4832 u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1744,(R Z5666 u50 50),Z1744,Z1744⟩,⟨(R Z2665 u99 99),Z6532,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4239 u22 22) u53 53) u117 117),(R (R (R Z7827 u44 44) u99 99) u108 108),(R u71 Z362 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5268 u22 22),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6789 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z535,(R Z4404 u93 93),Z535,Z535⟩,⟨Z1328,(R Z5426 u93 93),Z1328,Z1328⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6056,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3335,(R (R Z7148 u44 44) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),Z4630,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1560,(R (R (R Z5517 u53 53) u93 93) u117 117),Z1560,Z1560⟩,⟨Z2427,Z6314,Z2427,Z2427⟩,⟨Z3575,(R Z7444 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7518 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z764,(R (R Z4689 u50 50) u127 127),Z764,Z764⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5560 u50 50) u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2489,Z6392,Z2489,Z2489⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3939,(R Z7747 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z940 u20 20),Z4876,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1770,(R Z5717 u38 38),Z1770,Z1770⟩,⟨(R u56 Z2833 56),Z6612,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4298 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5321 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5837 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),(R Z6849 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z580,(R (R Z4454 u53 53) u117 117),Z580,Z580⟩,⟨Z1387,(R Z5454 u38 38),Z1387,Z1387⟩,⟨Z2234,Z6160,Z2234,Z2234⟩,⟨Z3413,(R Z7254 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨(R u78 Z797 78),(R Z4771 u22 22),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1651,(R Z5597 u127 127),Z1651,Z1651⟩,⟨(R u121 Z2547 121),Z6442,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4010,Z7771,(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1831,Z1831⟩,⟨(R u56 (R u54 Z2890 54) 56),Z6656,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z470,Z4334,Z470,Z470⟩,⟨(R u56 Z1202 56),Z5382,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2067,(R (R (R Z5871 u53 53) u117 117) u127 127),Z2067,Z2067⟩,⟨(R u126 Z3195 126),(R (R Z6878 u44 44) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4506,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1431 84),(R Z5480 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3470,Z7290,Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z87,Z3764,(R (R Z7628 u44 44) u108 108),Z87⟩,⟨(R u65 Z845 65),Z4808,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5637 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,Z6500,Z2629,Z2629⟩⟩,⟨⟨Z334,(R (R Z4200 u22 22) u93 93),(R (R (R Z7799 u44 44) u99 99) u108 108),Z334⟩,⟨(R u84 Z1018 84),(R (R Z5233 u22 22) u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1893 u38 38),(R (R (R Z5775 u50 50) u53 53) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2954 121),Z6704,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z496,(R Z4372 u93 93),Z496,Z496⟩,⟨(R u121 Z1265 121),(R (R Z5408 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),Z6012,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3306 126),(R (R Z7032 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z692 78),Z4584,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5499 u53 53) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z6272,Z2404,Z2404⟩,⟨Z3522,(R (R Z7388 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3861,(R Z7716 u99 99),(R u84 Z183 84)⟩,⟨Z899,(R Z4838 u38 38),Z899,Z899⟩,⟨Z1751,(R Z5674 u50 50),Z1751,Z1751⟩,⟨(R u56 Z2683 56),(R Z6552 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4254,(R Z7831 u99 99),(R u71 Z366 71)⟩,⟨Z1105,(R (R Z5276 u22 22) u127 127),Z1105,Z1105⟩,⟨(R Z1971 u118 118),(R (R Z5806 u50 50) u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3019 57),(R Z6808 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z543,(R (R (R Z4408 u53 53) u93 93) u117 117),Z543,Z543⟩,⟨Z1339,Z5431,Z1339,Z1339⟩,⟨Z2180,Z6072,Z2180,Z2180⟩,⟨Z3351,(R (R Z7168 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4644,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1566,(R Z5524 u93 93),Z1566,Z1566⟩,⟨Z2438,Z6328,Z2438,Z2438⟩,⟨Z3593,(R Z7450 u28 28),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7459,(R u1 Z7 1)⟩,⟨(R u71 Z736 71),(R (R Z4658 u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R (R Z5535 u38 38) u93 93),Z1585,Z1585⟩,⟨(R Z2452 u127 127),Z6348,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z905 84),(R Z4850 u38 38),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,(R Z5692 u127 127),Z1756,Z1756⟩,⟨(R u84 Z2701 84),(R Z6568 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z386,Z4266,(R (R Z7843 u44 44) u108 108),Z386⟩,⟨(R Z1126 u118 118),(R (R (R Z5288 u22 22) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,(R Z5817 u50 50),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R (R Z6835 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨Z1361,Z5436,Z1361,Z1361⟩,⟨(R Z2188 u108 108),Z6092,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3372,(R (R Z7211 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R (R Z7557 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z778,Z4704,Z778,Z778⟩,⟨Z1637,(R (R Z5571 u93 93) u127 127),Z1637,Z1637⟩,⟨(R Z2502 u108 108),Z6408,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u78 Z291 78),(R Z3984 u22 22),(R (R Z7753 u28 28) u99 99),(R u78 Z291 78)⟩,⟨(R u84 Z945 84),(R Z4888 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,(R (R Z5724 u38 38) u127 127),Z1788,Z1788⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6628,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z436,(R Z4310 u127 127),Z436,Z436⟩,⟨(R u71 Z1163 71),(R (R (R Z5336 u53 53) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),(R Z5846 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6858,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z593,(R Z4466 u127 127),Z593,Z593⟩,⟨Z1392,(R (R Z5463 u38 38) u127 127),Z1392,Z1392⟩,⟨(R (R Z2240 u99 99) u108 108),Z6180,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3427,Z7262,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7604,(R u1 Z45 1)⟩,⟨Z804,(R (R (R Z4780 u22 22) u53 53) u117 117),Z804,Z804⟩,⟨Z1656,(R (R Z5613 u53 53) u117 117),Z1656,Z1656⟩,⟨Z2602,(R Z6456 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z322 71),Z4022,(R Z7780 u99 99),(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),(R Z5212 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1844 u44 44),Z5754,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z2940 57),Z6668,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4346 u50 50),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1219 84),(R Z5389 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2079 u120 120),Z5972,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3205 126),(R (R Z6942 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4530 u38 38) u50 50),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1436,Z5486,Z1436,Z1436⟩,⟨(R u126 Z2382 126),Z6224,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,Z7342,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4815 u38 38) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5646 u127 127),Z1712,Z1712⟩,⟨Z2638,Z6516,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z339 7),(R Z4216 u22 22),(R (R Z7812 u44 44) u108 108),(R u7 Z339 7)⟩,⟨Z1023,(R (R Z5252 u22 22) u50 50),Z1023,Z1023⟩,⟨Z1902,(R (R (R Z5785 u53 53) u117 117) u127 127),Z1902,Z1902⟩,⟨(R u121 Z2959 121),(R Z6738 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,(R Z4386 u93 93),Z514,Z514⟩,⟨(R Z1282 u93 93),(R Z5419 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2123 121),Z6024,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z701 78),Z4602,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5510 u38 38) u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2415,Z6292,Z2415,Z2415⟩,⟨Z3548,(R (R Z7407 u44 44) u108 108),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3618,(R (R Z7479 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R u71 Z745 71),(R Z4673 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5545 u50 50) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6358,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3882,(R Z7739 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z909,(R (R (R Z4855 u38 38) u53 53) u117 117),Z909,Z909⟩,⟨Z1760,(R (R Z5697 u50 50) u127 127),Z1760,Z1760⟩,⟨(R u84 Z2708 84),Z6584,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4280,(R (R Z7849 u44 44) u108 108),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R (R Z5298 u22 22) u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5823 u50 50),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6842 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4436,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨Z2207,Z6104,Z2207,Z2207⟩,⟨Z3378,(R (R Z7234 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z7575,(R u65 Z32 65)⟩,⟨Z783,(R (R (R Z4718 u53 53) u117 117) u127 127),Z783,Z783⟩,⟨Z1641,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1641,Z1641⟩,⟨(R Z2506 u108 108),(R Z6422 u99 99),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z303 7),Z3992,(R Z7761 u28 28),(R u7 Z303 7)⟩,⟨(R u84 Z952 84),(R (R Z4894 u53 53) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1819,Z1819⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6638 u44 44) u99 99) u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z454,Z4318,Z454,Z454⟩,⟨(R u71 Z1171 71),(R Z5357 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2038 56),(R (R Z5856 u50 50) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3115,(R (R (R Z6865 u44 44) u99 99) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z597 u108 108),Z4474,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1423,(R (R Z5469 u53 53) u117 117),Z1423,Z1423⟩,⟨(R (R Z2316 u46 46) u61 61),Z6192,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3437,(R Z7275 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R (R (R Z7614 u44 44) u99 99) u108 108),(R u65 Z65 65)⟩,⟨(R u1 Z817 1),(R Z4793 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),(R Z5624 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6472,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z4044,Z7790,(R u71 Z327 71)⟩,⟨(R u84 Z1011 84),(R (R Z5221 u22 22) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1863,(R Z5760 u127 127),Z1863,Z1863⟩,⟨(R u57 Z2947 57),Z6680,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,(R (R Z4355 u53 53) u117 117),Z482,Z482⟩,⟨(R Z1232 u120 120),(R Z5396 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨Z3231,(R Z6999 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z681 78),(R Z4548 u38 38),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u84 Z1440 84),(R (R Z5490 u53 53) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6244,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3835,(R (R (R Z7693 u28 28) u44 44) u108 108),Z141⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z4822 u53 53) u93 93) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1740,(R (R Z5657 u38 38) u50 50),Z1740,Z1740⟩,⟨(R Z2662 u99 99),Z6526,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4224 u22 22),(R (R (R Z7823 u44 44) u99 99) u108 108),(R u7 Z343 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5260 u22 22) u38 38),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1922 u117 117),(R Z5795 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2963 121),(R Z6769 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z522,(R (R Z4399 u50 50) u93 93),Z522,Z522⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5423 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2136,Z6044,Z2136,Z2136⟩,⟨Z3325,(R Z7136 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z705,(R Z4618 u127 127),Z705,Z705⟩,⟨Z1556,(R Z5514 u93 93),Z1556,Z1556⟩,⟨Z2423,Z6304,Z2423,Z2423⟩,⟨Z3569,Z7420,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R Z7491 u28 28),(R u65 Z20 65)⟩,⟨(R u71 Z751 71),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1614,(R (R Z5553 u50 50) u93 93),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6376 u99 99),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3895,(R (R (R Z7744 u28 28) u44 44) u108 108),Z247⟩,⟨Z928,(R Z4870 u50 50),Z928,Z928⟩,⟨Z1764,(R (R Z5711 u38 38) u50 50),Z1764,Z1764⟩,⟨(R u56 Z2830 56),Z6600,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R (R Z5828 u53 53) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R Z6846 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z575,(R Z4446 u50 50),Z575,Z575⟩,⟨Z1375,Z5445,Z1375,Z1375⟩,⟨(R Z2213 u44 44),Z6136,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3386,(R (R Z7250 u28 28) u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7592 u28 28),(R u1 Z37 1)⟩,⟨Z790,(R Z4768 u22 22),Z790,Z790⟩,⟨Z1646,(R Z5587 u38 38),Z1646,Z1646⟩,⟨(R u121 Z2535 121),(R (R Z6434 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4000,(R Z7767 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),(R Z5193 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1825,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1825,Z1825⟩,⟨(R u56 Z2884 56),(R Z6648 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4328 u38 38),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1177,(R (R (R Z5369 u38 38) u53 53) u117 117),Z1177,Z1177⟩,⟨Z2057,(R (R Z5864 u53 53) u117 117),Z2057,Z2057⟩,⟨(R Z3121 u108 108),(R (R Z6874 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z615,(R Z4492 u50 50),Z615,Z615⟩,⟨(R u84 Z1428 84),(R Z5475 u50 50),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2339,Z6204,Z2339,Z2339⟩,⟨Z3446,(R (R Z7287 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3760,Z7625,(R u65 Z69 65)⟩,⟨(R u1 Z827 1),Z4804,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),(R Z5631 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z6488,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z331 71),(R Z4192 u22 22),Z7795,(R u71 Z331 71)⟩,⟨(R u84 Z1015 84),(R (R Z5227 u22 22) u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5770 u53 53) u117 117),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u121 Z2951 121),(R (R Z6694 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z486,(R Z4366 u127 127),Z486,Z486⟩,⟨(R u57 Z1244 57),(R Z5403 u50 50),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2093 57),Z5996,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7023 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4566 u50 50),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5495 u50 50) u53 53) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3517,(R (R (R Z7379 u44 44) u99 99) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3858,(R (R Z7701 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z894 84),Z4833,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z5670,Z1746,Z1746⟩,⟨Z2666,(R Z6536 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R (R Z7828 u44 44) u99 99) u108 108),(R u71 Z363 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5271 u22 22) u50 50),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,(R Z5802 u50 50),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6790,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z538,(R (R (R Z4405 u53 53) u93 93) u117 117),Z538,Z538⟩,⟨Z1336,(R (R (R Z5427 u53 53) u93 93) u117 117),Z1336,Z1336⟩,⟨(R (R Z2160 u44 44) u58 58),Z6060,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3337,(R (R (R Z7154 u44 44) u99 99) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),Z4632,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1562,(R Z5519 u93 93),Z1562,Z1562⟩,⟨Z2428,Z6316,Z2428,Z2428⟩,⟨Z3579,(R (R Z7446 u28 28) u99 99),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3647,(R Z7522 u28 28),(R u65 Z24 65)⟩,⟨Z768,(R (R Z4690 u50 50) u127 127),Z768,Z768⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5561 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6394,Z2490,Z2490⟩⟩,⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),Z3947,(R (R Z7748 u28 28) u99 99),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨(R Z941 u20 20),(R (R Z4879 u53 53) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1771,(R Z5718 u38 38),Z1771,Z1771⟩,⟨(R u56 Z2834 56),(R (R Z6614 u44 44) u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4299 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R Z5838 u50 50),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z6851,Z3071,Z3071⟩⟩,⟨⟨Z583,(R (R Z4455 u53 53) u117 117),Z583,Z583⟩,⟨Z1388,(R Z5455 u38 38),Z1388,Z1388⟩,⟨(R (R Z2236 u99 99) u108 108),Z6168,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3415,(R Z7255 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R Z7598 u99 99),(R u1 Z41 1)⟩,⟨(R u78 Z798 78),(R Z4772 u22 22),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1652,(R (R Z5602 u38 38) u50 50),Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6444,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4014,(R (R Z7772 u44 44) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z1003 84),(R Z5206 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1834,(R (R Z5746 u38 38) u127 127),Z1834,Z1834⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z6658 u44 44) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u78 Z472 78),Z4336,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5383,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2071,Z5956,Z2071,Z2071⟩,⟨(R u126 Z3198 126),(R (R Z6879 u44 44) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z623 u14 14),(R Z4510 u127 127),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1432,Z5481,Z1432,Z1432⟩,⟨Z2346,Z6212,Z2346,Z2346⟩,⟨Z3471,Z7292,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R (R Z7629 u44 44) u108 108),Z88⟩,⟨(R u65 Z847 65),(R (R Z4809 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z5638 u50 50),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6502,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),(R Z4206 u22 22),(R Z7801 u99 99),(R u7 Z335 7)⟩,⟨(R u84 Z1019 84),(R (R (R Z5234 u22 22) u93 93) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1895 u38 38) u53 53),(R Z5777 u50 50),(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2955 121),Z6708,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z497,(R Z4374 u93 93),Z497,Z497⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),(R (R Z6014 u44 44) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7043 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4586 u127 127),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u126 Z1539 126),(R Z5502 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2407,Z6276,Z2407,Z2407⟩,⟨Z3524,Z7391,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3862,(R (R Z7723 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R u84 Z901 84),Z4839,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1752,(R Z5679 u127 127),Z1752,Z1752⟩,⟨Z2694,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z367 71),Z4256,(R Z7832 u99 99),(R u71 Z367 71)⟩,⟨Z1108,(R Z5280 u22 22),Z1108,Z1108⟩,⟨(R Z1973 u118 118),(R (R Z5807 u53 53) u117 117),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3020 57),(R Z6811 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z544,(R Z4414 u93 93),Z544,Z544⟩,⟨Z1340,(R Z5432 u38 38),Z1340,Z1340⟩,⟨(R Z2183 u108 108),(R Z6076 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3352,(R (R Z7184 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4646 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,(R (R Z5526 u50 50) u93 93),Z1574,Z1574⟩,⟨(R Z2448 u127 127),Z6332,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3608,(R Z7451 u28 28),Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39494 ok39494)
