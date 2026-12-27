import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s37595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457383) (lf 882806692369694746) (lf 155653)) (node (lf 123158188507280) (lf 1144050653250650136) (lf 123158188507280) (lf 123158188507280)) (node (lf 141300197744817) (lf 981902372551442490) (lf 141300197744817) (lf 141300197744817)) (node (lf 1957999) (lf 1130500274902138922) (lf 1957999) (lf 1957999))) (node (node (lf 9740205143287027277830) (lf 1116978477548142603) (lf 107764488323140) (lf 9740205143287027277830)) (node (lf 12416508041) (lf 125356406571060) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1867848) (lf 1663051) (lf 1663051)) (node (lf 17114783975) (lf 1130531063778312272) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187977) (lf 1035944471588290644) (lf 1187977) (lf 1187977)) (node (lf 4362477615) (lf 954862082686664756) (lf 4362477615) (lf 4362477615)) (node (lf 14430134467) (lf 9371981937213971415130) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 792708307516522504) (lf 3293449) (lf 3293449))) (node (node (lf 153933305774088) (lf 125356405587992) (lf 153933305774088) (lf 153933305774088)) (node (lf 9076653869361651826838) (lf 9150449851752004452406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 1130534357749841932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 828752501322055700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138823) (lf 3539321) (lf 936838887815823396) (lf 1138823)) (node (lf 12013887651) (lf 9150395794262824747036) (lf 12013887651) (lf 12013887651)) (node (lf 97322144410151951708749891) (lf 17046683706) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7449944113) (lf 1103496269726875696) (lf 7449944113) (lf 7449944113))) (node (node (lf 1206980094371930122) (lf 125356406300724) (lf 7674728344649111994430) (lf 1206980094371930122)) (node (lf 1044936279761125512) (lf 119858310889530) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 112713566560397) (lf 14631403610) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445854497302812360888) (lf 630578720930889736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10403111059) (lf 1144034161180262490) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 13691682868) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9372063008604333998182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277077) (lf 882780300064096264) (lf 3277077) (lf 3277077))) (node (node (lf 981870491076804746) (lf 475160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414164371814563866) (lf 9371900852629469298742) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821457) (lf 1103489670912180246) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 1071957876316946452) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 85763786211339) (lf 909818389160575014) (lf 1409392645)) (node (lf 11611185285) (lf 1026926278626246684) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 119859653066816) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007251) (lf 138004280049768) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 105557411708939) (lf 111056983244870) (lf 647185)) (node (lf 103915460059277) (lf 1671340) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989323) (lf 1026940576035717204) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640382) (lf 8781316786604770230280) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 117110136283283) (lf 16643981323) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 9150566944242804670516) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354475983060) (lf 134702523547656) (lf 136354475983060) (lf 136354475983060)) (node (lf 3293467) (lf 828743704692031500) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 123158993305624) (lf 10537312397) (lf 10537312397)) (node (lf 34638576148511) (lf 1144039661892517942) (lf 34638576148511) (lf 34638576148511)) (node (lf 1099004218327990436) (lf 1130514567479771162) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162443) (lf 1044916484390502420) (lf 3162443) (lf 3162443)))) (node (node (node (lf 7231862348606289805445) (lf 123154362794008) (lf 855780690921766960) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 117658213859356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 126457528238152) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007221) (lf 134703730999366) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 139647305891898) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 136354744074360) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 123159664394326) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195139) (lf 738665111987978248) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 1144000075715018776) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 981884780365168694) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 1103463281961631756) (lf 15101305051) (lf 15101305051)) (node (lf 3326247) (lf 7453250294686092181516) (lf 3326247) (lf 3326247))) (node (node (lf 1302679) (lf 1144031961552699416) (lf 1302679) (lf 1302679)) (node (lf 1144019871287591070) (lf 1116998268757737530) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108016365787996386) (lf 1130534359360454692) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3424599) (lf 101165136855062) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3482023) (lf 882790194058133530) (lf 548871)) (node (lf 2885984291) (lf 981879287236476956) (lf 2885984291) (lf 2885984291)) (node (lf 12953559217) (lf 1035947767908483130) (lf 12953559217) (lf 12953559217)) (node (lf 140203773452495) (lf 138000118366250) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 106507) (lf 11543199755) (lf 114361557975110) (lf 106507)) (node (lf 11879620745) (lf 1144013272942362676) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 17046683720) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781943) (lf 1103512766159634536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1712273) (lf 981902375571374166) (lf 1712273) (lf 1712273)) (node (lf 106114751783085) (lf 1144013269854797876) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1035953273654001760) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 909828288926007304) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 1144013269854748696) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 1144014369366540342) (lf 136901614297269) (lf 136901614297269)) (node (lf 105785658228184424664186910) (lf 138001058529300) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3391803) (lf 747678906701889556) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1204363) (lf 3359103) (lf 855785095410728998) (lf 1204363)) (node (lf 1315079680977813508) (lf 7822239228152575868956) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 14161633475) (lf 1116998268757803072) (lf 14161633475) (lf 14161633475)) (node (lf 7047094321) (lf 1130531061630828592) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552868493) (lf 12080734260) (lf 104459913445438) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 139649520484410) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793800333) (lf 15034056800) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056413) (lf 6051198663690790535176) (lf 2056413) (lf 2056413))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 1026937275353301044) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1103463281693196296) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227927) (lf 1044909887320539144) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 981890277923356696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953559197) (lf 9371909859828724056118) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130514567211335702) (lf 15504023779) (lf 15504023779)) (node (lf 3359043) (lf 8781505944386189901844) (lf 3359043) (lf 3359043)))) (node (node (node (lf 4630683653) (lf 100064618266648) (lf 936839988267057190) (lf 4630683653)) (node (lf 15369281669) (lf 954848888547246108) (lf 15369281669) (lf 15369281669)) (node (lf 954875284410613892) (lf 9371954901322555981888) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2023635) (lf 138001460543550) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 116553870163979) (lf 1071984262045827142) (lf 647215)) (node (lf 846773498580123812) (lf 14228488276) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 123159530176596) (lf 7449862223) (lf 7449862223)) (node (lf 9445881521099734106302) (lf 828744803935240200) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136283269) (lf 17046790270) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 1035953270701211700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1130511267736879112) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 7453151215494289850380) (lf 3440925) (lf 3440925))) (node (node (lf 14832345229) (lf 136353133035544) (lf 14832345229) (lf 14832345229)) (node (lf 96114251527134608588390430) (lf 136351656640566) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 1130534358689366042) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 7674584207470803320854) (lf 3293515) (lf 3293515)))) (node (node (node (lf 319495) (lf 1105944) (lf 96763332050992) (lf 319495)) (node (lf 15503515811) (lf 119857237147676) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 14227767368) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 16442441798) (lf 8121147479) (lf 8121147479))) (node (node (lf 7600842271574581133446) (lf 116557561364552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1144040760733057126) (lf 11879702699) (lf 11879702699)) (node (lf 123159329751184) (lf 1144039664040001622) (lf 123159329751184) (lf 123159329751184)) (node (lf 3285391) (lf 7674593206973476683784) (lf 3285391) (lf 3285391))) (node (node (lf 100615985488019) (lf 119858310889496) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 12214288438) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 1130496974353940492) (lf 15101305045) (lf 15101305045)) (node (lf 3260715) (lf 101164465569804) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 14630469656) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028272) (lf 589882) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365787996326) (lf 138001058676774) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539291) (lf 8560145016600784257046) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 828755800930730020) (lf 548883)) (node (lf 6644129827) (lf 6715425576528734748700) (lf 6644129827) (lf 6644129827)) (node (lf 17248559281) (lf 15033172026) (lf 17248559281) (lf 17248559281)) (node (lf 131407076245678) (lf 1130531061228175402) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155211) (lf 136350985551883) (lf 936859785516154954) (lf 1155211)) (node (lf 15637717129) (lf 981884785868357686) (lf 15637717129) (lf 15637717129)) (node (lf 8043708269824413548682) (lf 14228750420) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 5682227753418909384712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 105565196386356) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 139653010145376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 981884780365135896) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953526453) (lf 125358017265718) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 792714902975676436) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597587) (lf 3506559) (lf 936849888703545382) (lf 1597587)) (node (lf 160532187619332) (lf 864776894657544220) (lf 160532187619332) (lf 160532187619332)) (node (lf 46734143692867) (lf 8043735284817523802176) (lf 46734143692867) (lf 46734143692867)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 100064618414134) (lf 1044939574134685758) (lf 112711552966797)) (node (lf 96218878664867) (lf 116559775957064) (lf 96218878664867) (lf 96218878664867)) (node (lf 990904631520952460) (lf 1867980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105533) (lf 828743704423596040) (lf 2105533) (lf 2105533))) (node (node (lf 29139004497941) (lf 1867915) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856932) (lf 9371900851529957670964) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 1130488177992351752) (lf 14430134423) (lf 14430134423)) (node (lf 3375385) (lf 1044909887320735752) (lf 3375385) (lf 3375385))) (node (node (lf 1279038238836817932) (lf 12885426200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864795044384964764) (lf 119858981978166) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007331) (lf 1130534358420930582) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 909808493555925012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 105557411430411) (lf 1044936280029069354) (lf 11074084997)) (node (lf 125906229436549) (lf 13691486236) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 1144039662563606592) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056371) (lf 1130531062570352702) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 15301959738) (lf 8781695128555888640080) (lf 1302673)) (node (lf 846773498580074636) (lf 14362706006) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130855844045002) (lf 126458065109076) (lf 130855844045002) (lf 130855844045002)) (node (lf 17249067233) (lf 7674521149379438624776) (lf 17249067233) (lf 17249067233))) (node (node (lf 954862087049461892) (lf 864776894657298456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 30239992635415) (lf 126455917625396) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 1130514566271811592) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 8781316788803793485836) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 125358553333784) (lf 1302559) (lf 1302559)) (node (lf 140200686117047) (lf 112163071459386) (lf 140200686117047) (lf 140200686117047)) (node (lf 65427854647335) (lf 134702523777060) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 8560036930209727168534) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1368199) (lf 810733698323546123) (lf 882809992917844030) (lf 1368199)) (node (lf 8486322024707295297670) (lf 15302098972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 14362001480) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800631) (lf 138004682096710) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 126453166161992) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 819754092120686644) (lf 11745452199) (lf 11745452199)) (node (lf 6107603027) (lf 139652339056726) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 828755799051681800) (lf 3482023) (lf 3482023))) (node (node (lf 963857191810515078) (lf 136350985551896) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105015642742935) (lf 918839889314185270) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7674728317161321299980) (lf 3244337) (lf 3244337))) (node (node (lf 12953297041) (lf 1035951066443415576) (lf 12953297041) (lf 12953297041)) (node (lf 21475369008) (lf 1671226) (lf 21475369008) (lf 21475369008)) (node (lf 7047274569) (lf 137999849930790) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 909809593067552790) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1044936279626416164) (lf 1138821)) (node (lf 15235063971) (lf 8043591149838238384156) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 139653278580794) (lf 5033730115) (lf 5033730115)) (node (lf 909417) (lf 1130507971886301232) (lf 909417) (lf 909417))) (node (node (lf 1155085) (lf 98965375221812) (lf 127555697705054) (lf 1155085)) (node (lf 15637880969) (lf 1116992774689718326) (lf 15637880969) (lf 15637880969)) (node (lf 981897982089117834) (lf 14362968150) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130745) (lf 828739306377019400) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 12080185396) (lf 3691421747) (lf 3691421747)) (node (lf 117112149942421) (lf 16644866168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293455) (lf 855758702299824136) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 1144014369366392856) (lf 120407060603027) (lf 120407060603027)) (node (lf 1116998273120780468) (lf 8043735279319965663286) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 23623114832) (lf 1130496975025029142) (lf 23623114832) (lf 23623114832)) (node (lf 3309887) (lf 101165002440724) (lf 3309887) (lf 3309887)))) (node (node (node (lf 872488965) (lf 100064618266635) (lf 855775193363628070) (lf 872488965)) (node (lf 99517413499043) (lf 1116978477548388380) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289283) (lf 1026938375670251584) (lf 117111747289283) (lf 117111747289283)) (node (lf 1666396739890462770) (lf 134704134553680) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046286980775231620) (lf 12214919222) (lf 1044942872669372484) (lf 7527046286980775231620)) (node (lf 95668988559498) (lf 136350985551944) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465223) (lf 17047322750) (lf 5436465223) (lf 5436465223)) (node (lf 1153058959936684220) (lf 7453151213295266594824) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 9371909858729212428340) (lf 103915996995733) (lf 103915996995733)) (node (lf 16711950551) (lf 1130494775062216712) (lf 16711950551) (lf 16711950551)) (node (lf 3162395) (lf 6051198665889813790732) (lf 3162395) (lf 3162395))) (node (node (lf 12684861595) (lf 116553870278680) (lf 12684861595) (lf 12684861595)) (node (lf 69823350956091) (lf 9371954895824997842998) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108474179749) (lf 138001058578458) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 7674755343157132083220) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 116557292929048) (lf 101166881488944) (lf 13221601413)) (node (lf 56628540203047) (lf 116558702215196) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151028807) (lf 136352327729216) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224480056518695862450) (lf 1130517868833275972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 1138746) (lf 1433739) (lf 1433739)) (node (lf 4228259887) (lf 14631141466) (lf 4228259887) (lf 4228259887)) (node (lf 53331750363153) (lf 1026940576169934934) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248821441) (lf 693629114103578632) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238247673875) (lf 125354794778648) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 100060390441014) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020867820241050) (lf 137997836861448) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211559) (lf 828752500785184780) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 1144030862041055256) (lf 4228112407) (lf 4228112407)) (node (lf 140200551833759) (lf 1008911876090232890) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726957799) (lf 1130514568150859812) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 855785094336987158) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 954848888546885643) (lf 1071961177267748926) (lf 9739988966106397196292)) (node (lf 15637733541) (lf 139648446742556) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 1144034160575987784) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114800375) (lf 1130531063375659082) (lf 17114800375) (lf 17114800375))) (node (node (lf 9731940489) (lf 117661435486294) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 8486322028001467220020) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1035953273251348570) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 13745439023113) (lf 864790088797028376) (lf 13745439023113) (lf 13745439023113)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 1103496267310956556) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 675621312663830548) (lf 3506485) (lf 3506485))) (node (node (lf 105563720745104) (lf 136354743648280) (lf 105563720745104) (lf 105563720745104)) (node (lf 106115691389105) (lf 1035944469373550650) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257893) (lf 137999850127398) (lf 15638257893) (lf 15638257893)) (node (lf 3440993) (lf 8560226081394077073430) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 101165405093914) (lf 286725)) (node (lf 123158188490896) (lf 810742501396086812) (lf 123158188490896) (lf 123158188490896)) (node (lf 17248559295) (lf 125358687567930) (lf 17248559295) (lf 17248559295)) (node (lf 8523735143) (lf 138001058709546) (lf 8523735143) (lf 8523735143))) (node (node (lf 9731907717) (lf 1116978478823964700) (lf 1044942878038360132) (lf 9731907717)) (node (lf 15637880999) (lf 1035926881885274164) (lf 15637880999) (lf 15637880999)) (node (lf 12175256455500754599946) (lf 136354743648328) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783959) (lf 1130534362313244752) (lf 17114783959) (lf 17114783959))) (node (node (lf 11879456905) (lf 14227767307) (lf 11879456905) (lf 11879456905)) (node (lf 4362477585) (lf 981883680853540916) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 136354072559706) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 855785093397463048) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1035926877187244056) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 9371810780636921724982) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451359) (lf 1130485979774369812) (lf 69825364451359) (lf 69825364451359)) (node (lf 3506487) (lf 738671707447132180) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1204359) (lf 3187075) (lf 936838888755429412) (lf 1204359)) (node (lf 15235113123) (lf 9371756723147742019612) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 1144050653250650170) (lf 13624713411) (lf 13624713411)) (node (lf 7449747505) (lf 1130517867491098672) (lf 7449747505) (lf 7449747505))) (node (node (lf 95117487743109) (lf 1035926879402246196) (lf 882809986878046270) (lf 95117487743109)) (node (lf 1044936280432230536) (lf 15302230074) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 121510062301381) (lf 1117012568046501978) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089211) (lf 8559919828922833928200) (lf 2089211) (lf 2089211))) (node (node (lf 12013723795) (lf 1144034161448697946) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 1117004869854494772) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 139654620758136) (lf 1761367) (lf 1761367)) (node (lf 3293461) (lf 8560172030501967134728) (lf 3293461) (lf 3293461))) (node (node (lf 981871590588432522) (lf 136347495383064) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1414162721943142426) (lf 8043744286519220420662) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843409) (lf 1130511268676403222) (lf 1843409) (lf 1843409)) (node (lf 3506497) (lf 855765297758978068) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 11543830552) (lf 936839987327451174) (lf 2483134469)) (node (lf 15369347237) (lf 105563585773596) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 9150566950839874437184) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007219) (lf 138004682702958) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 4832313355) (lf 114355518177350) (lf 253963)) (node (lf 97318390243469) (lf 981901278542774356) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 119860995244116) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563509310) (lf 6051207670890045292552) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 99516339626117) (lf 16644137080) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 9371927873127721943092) (lf 103915996881045) (lf 103915996881045)) (node (lf 16644751572) (lf 138001058430984) (lf 16644751572) (lf 16644751572)) (node (lf 3326235) (lf 7010429357724455305228) (lf 3326235) (lf 3326235))) (node (node (lf 12684861589) (lf 15302492184) (lf 12684861589) (lf 12684861589)) (node (lf 69823216705591) (lf 126456051843126) (lf 69823216705591) (lf 69823216705591)) (node (lf 1099005867796758692) (lf 1130517866014703642) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3195211) (lf 8781695095570539806740) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1105927) (lf 123151744958475) (lf 8781505959779352690736) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 8265123215508996046876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 1671240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023543) (lf 138002265882694) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 139653278957694) (lf 4228243495) (lf 4228243495)) (node (lf 123159329751244) (lf 9371954913417183887446) (lf 123159329751244) (lf 123159329751244)) (node (lf 3219847) (lf 828753600028393480) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 98967589650456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015777091751) (lf 1008906378532044854) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1130484879725854732) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 828759097855049740) (lf 3162411) (lf 3162411))) (node (node (lf 1564831) (lf 1008926169741606936) (lf 1564831) (lf 1564831)) (node (lf 9371810785588483047582) (lf 1144019866924613690) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266394278) (lf 1130496976098770982) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490135) (lf 1044936278686892054) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286731) (lf 3506545) (lf 7674728324857902694426) (lf 286731)) (node (lf 2886000675) (lf 125355869569052) (lf 2886000675) (lf 2886000675)) (node (lf 12953526449) (lf 14630469690) (lf 12953526449) (lf 12953526449)) (node (lf 140203773452463) (lf 1130514568553513002) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221195) (lf 105564659515403) (lf 12348801094) (lf 221195)) (node (lf 15637815461) (lf 100067101327414) (lf 15637815461) (lf 15637815461)) (node (lf 120410416455883) (lf 1144050653250650184) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577650871) (lf 1130534363923857512) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027202705) (lf 1008923970718318603) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 7822284277342989189172) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 15302656096) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 936849886690279432) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 100059450884120) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 954875283403079734) (lf 12953526455) (lf 12953526455)) (node (lf 105785658228184424664121374) (lf 1130507970007253012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 7674593213570546450452) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335435) (lf 3383707) (lf 882806693175001126) (lf 1335435)) (node (lf 160532187619362) (lf 8043600157037493141532) (lf 160532187619362) (lf 160532187619362)) (node (lf 15235375299) (lf 1144019866924679232) (lf 15235375299) (lf 15235375299)) (node (lf 1657385142991847472) (lf 1130534360165761072) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 95118293049477) (lf 1116991672695062580) (lf 1044939574134489150) (lf 95118293049477)) (node (lf 1342097980609806346) (lf 125357211877440) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989769924) (lf 1117015866581385312) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056381) (lf 6124985639985762959368) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 1117015860944044043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8486457135990288580660) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1130484879457419272) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3277079) (lf 1071931485487415304) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 1008911876090232856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 8265123229802647207990) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130517865746268182) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 882786895523250196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 9060171800) (lf 8560226090190170095654) (lf 4630814725)) (node (lf 99517413499013) (lf 10469572636) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 1035953271506518080) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023603) (lf 1130514569895690302) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 117653516009483) (lf 936859779476357194) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1117009267364134996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 1035953272848695380) (lf 14027448523) (lf 14027448523)) (node (lf 1153061709118619838) (lf 7010438362724686807048) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 810733704834072708) (lf 94568469200920) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857884217955877012) (lf 15302295604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 134699301781512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7674512144379207122956) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 139651667968024) (lf 103914386137229) (lf 103914386137229)) (node (lf 96114251522628260181950494) (lf 139650191573046) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273252903) (lf 1130494776941264932) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 828753600967917590) (lf 3342667) (lf 3342667)))) (node (node (node (lf 581639) (lf 136348502523928) (lf 1044931877553094704) (lf 581639)) (node (lf 12282355879) (lf 9150566931048665137180) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 1117009263874179144) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 16845094982) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187857) (lf 117656804573256) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 16644407416) (lf 11879702695) (lf 11879702695)) (node (lf 123159329734800) (lf 126458199326806) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293443) (lf 747672311242735624) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 15302230040) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 1116992771199549494) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037)) (node (lf 3309867) (lf 936849886958714892) (lf 3309867) (lf 3309867))) (node (node (lf 12953313437) (lf 1117012562409111576) (lf 12953313437) (lf 12953313437)) (node (lf 175926223028272) (lf 136347495497786) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 1130507971215212582) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 882787995034877974) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 882806693040783396) (lf 548899)) (node (lf 11208532131) (lf 810733698726395932) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1144037459110920250) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139654017433774) (lf 1130534359763107882) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 1269899) (lf 139649520484363) (lf 114361558089808) (lf 1269899)) (node (lf 12416589961) (lf 125356540788790) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 981902380201885782) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924214) (lf 6051162634893771505672) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 14362001419) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 9150449850652492824628) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 15436906598) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211535) (lf 7231979435594699227144) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 1008906378532012056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184565) (lf 13691699254) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818512) (lf 1130534358286712852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211583) (lf 7674638249566820237332) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597603) (lf 3539327) (lf 101166210596902) (lf 1597603)) (node (lf 11611185315) (lf 954848888547131420) (lf 11611185315) (lf 11611185315)) (node (lf 11953868501719538221060) (lf 116561118134336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 811091) (lf 16443179078) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 954863182198259723) (lf 8781695118660283990078) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 15302230088) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989720716) (lf 136354744336504) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007261) (lf 7010429355525432049672) (lf 2007261) (lf 2007261))) (node (node (lf 46731190542357) (lf 136354743648267) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856916) (lf 8043744285419708792884) (lf 169328347856916) (lf 169328347856916)) (node (lf 135254360342678) (lf 1103472077786349576) (lf 135254360342678) (lf 135254360342678)) (node (lf 3408153) (lf 8781695088973470040072) (lf 3408153) (lf 3408153))) (node (node (lf 156132597465100) (lf 1116998268757737496) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 9371927874227233570870) (lf 1564735) (lf 1564735)) (node (lf 1035953273856082082) (lf 1130494776270176282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211591) (lf 936830091722801172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 9060286488) (lf 1071957877793341482) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8043735265026314502172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 126456722931776) (lf 47833655337027) (lf 47833655337027)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 126452897726522) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 1144031964640034902) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 136353669906516) (lf 1712209) (lf 1712209)) (node (lf 17249067201) (lf 675614717204676616) (lf 17249067201) (lf 17249067201))) (node (node (lf 7822230220957683957892) (lf 85766739034136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 136351522422836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1103496267042521096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 675616914617319436) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1035944469373550616) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 954868679756480570) (lf 140200686117039) (lf 140200686117039)) (node (lf 108203214782563847118798918) (lf 138001058660388) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 828759098526138390) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1122313) (lf 85765799510027) (lf 104465953243198) (lf 1122313)) (node (lf 11879637157) (lf 1144039660147687452) (lf 11879637157) (lf 11879637157)) (node (lf 57729259986953) (lf 1144031961552699464) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 1103496271471706186) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473609) (lf 1105992) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 7084369478396991160372) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 1026943874973302874) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 765686708141637640) (lf 3514795) (lf 3514795))) (node (node (lf 963870385950048390) (lf 139649520484376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505322663) (lf 7822284278442500816950) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 134699570216972) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 936825693676290060) (lf 3375413) (lf 3375413))) (node (node (lf 15100780689) (lf 1144037459110920216) (lf 15100780689) (lf 15100780689)) (node (lf 106115691421881) (lf 139651667968058) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755017) (lf 1130514568285077542) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 936831191234428950) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 855774093852000292) (lf 1204357)) (node (lf 11476983971) (lf 1026919681556381724) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 15435874362) (lf 5033746499) (lf 5033746499)) (node (lf 909393) (lf 134701986136112) (lf 909393) (lf 909393))) (node (node (lf 9887580933094851559428) (lf 112162266054667) (lf 130854232637534) (lf 9887580933094851559428)) (node (lf 828759099600830600) (lf 1144014372453990454) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082885) (lf 1144031966787518550) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018089) (lf 7231754255613330292744) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403094675) (lf 14630469643) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 1116991671688036404) (lf 3959857203) (lf 3959857203)) (node (lf 14832804037) (lf 17047519358) (lf 14832804037) (lf 14832804037)) (node (lf 3326223) (lf 8560145008904202862600) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 105557411708952) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 34638576050203) (lf 1026937275487518774) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305041) (lf 1130500273559961622) (lf 15101305041) (lf 15101305041)) (node (lf 3350935) (lf 936849887495585812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 13691314187) (lf 8781505954281794551846) (lf 1409359877)) (node (lf 125905692565667) (lf 1144000075715264540) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 117660629778496) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023669) (lf 138002669437008) (lf 2023669) (lf 2023669))) (node (node (lf 139275) (lf 12214255627) (lf 936856480941473860) (lf 139275)) (node (lf 97318390292645) (lf 116561924161620) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 8043744303011894837332) (lf 6376005711) (lf 6376005711)) (node (lf 2089087) (lf 7674512142180183867400) (lf 2089087) (lf 2089087))) (node (node (lf 83418980732527781374738436) (lf 15436177510) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 1026940573888233524) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950549) (lf 1130496974085505032) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 6124985642184786214924) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 589848) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823350956087) (lf 1035953270835429430) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099005867797004484) (lf 1130507970409906202) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3342663) (lf 936830092662407188) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 116553869885451) (lf 936849889374634032) (lf 11074183301)) (node (lf 10846928735012479320070) (lf 9150539909450900865052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687899719) (lf 139650862661696) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040053) (lf 138001863393348) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 136347495383051) (lf 1695883) (lf 1695883)) (node (lf 7449485359) (lf 1117012565899018330) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 119861129461846) (lf 5436416017) (lf 5436416017)) (node (lf 1157564758855778496) (lf 693629115714191368) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 47830433718291) (lf 1035913683047514136) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 112162400321590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126020867820175514) (lf 1103509461182251016) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227943) (lf 828753600296828940) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 981902372551442456) (lf 6375596055) (lf 6375596055)) (node (lf 864796144030826654) (lf 125357210992698) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407277777063) (lf 1103496268921569316) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539285) (lf 882806692101259286) (lf 3539285) (lf 3539285)))) (node (node (node (lf 79791760533807327459983364) (lf 963856087935844363) (lf 107764488126532) (lf 79791760533807327459983364)) (node (lf 12416589991) (lf 112162267037748) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 15033172040) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130791) (lf 1130534361910591562) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187981) (lf 15302492299) (lf 1187981) (lf 1187981)) (node (lf 16040583343) (lf 100067638165556) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 15302606938) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 7231916385199915925512) (lf 3211529) (lf 3211529))) (node (node (lf 153933305790484) (lf 98960878764056) (lf 153933305790484) (lf 153933305790484)) (node (lf 9076653869361651925158) (lf 1026926280371077174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 1130517865075179532) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 7674521155976508391444) (lf 3522869) (lf 3522869))) (node (node (lf 123155906789520) (lf 139653278580760) (lf 123155906789520) (lf 123155906789520)) (node (lf 12953575609) (lf 14227767354) (lf 12953575609) (lf 12953575609)) (node (lf 16712016103) (lf 1103509463195516966) (lf 16712016103) (lf 16712016103)) (node (lf 3490145) (lf 1044917583902130198) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 936849887898239002) (lf 548869)) (node (lf 1335331) (lf 112161730035740) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1144031961552699450) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927727) (lf 1130507971483648042) (lf 7449927727) (lf 7449927727))) (node (node (lf 79174032212100) (lf 1144000075715018763) (lf 1071964475802632260) (lf 79174032212100)) (node (lf 15637733513) (lf 12081004596) (lf 15637733513) (lf 15637733513)) (node (lf 1486230763019452426) (lf 15435874376) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17114783927) (lf 138004279394398) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940553) (lf 1117009264881107028) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 12080070708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 139652607492186) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 882806691161735176) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 12080021528) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288719541) (lf 12214403126) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825364418639) (lf 1130500273425743892) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522871) (lf 7674584206371291693076) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3219847) (lf 828759099599880230) (lf 1335431)) (node (lf 8338730055520019054755) (lf 819740897981153308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 954868679756546112) (lf 14161584323) (lf 14161584323)) (node (lf 860241) (lf 138000521216048) (lf 860241) (lf 860241))) (node (node (lf 95118293082253) (lf 12080021511) (lf 8560172060188781084734) (lf 95118293082253)) (node (lf 1044936280432214152) (lf 1409082) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724033677) (lf 1144034165810774106) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056411) (lf 5534689829625983565832) (lf 2056411) (lf 2056411))) (node (node (lf 14161207443) (lf 125359359058016) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 936823494653034504) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 139646432919576) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8486466144289054965814) (lf 12953559221) (lf 12953559221)) (node (lf 2105569) (lf 134700241305622) (lf 2105569) (lf 2105569)) (node (lf 3522881) (lf 7674701299961603538964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 11542921227) (lf 91265773912102) (lf 4630618117)) (node (lf 12148056197) (lf 9150449837458353291292) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 9371927879724791709760) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056439) (lf 1130511271360757822) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 9328721978) (lf 1044949469739221062) (lf 385055)) (node (lf 103915728511117) (lf 125358554054740) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9150566961834990714964) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388927) (lf 6124994647185017716744) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108525670533) (lf 17046757502) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759972) (lf 1026943872423166004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644833494) (lf 1130507969201946632) (lf 16644833494) (lf 16644833494)) (node (lf 3375389) (lf 7231790286609372577804) (lf 3375389) (lf 3375389))) (node (node (lf 14832345237) (lf 126457528238104) (lf 14832345237) (lf 14832345237)) (node (lf 96111964126363120197550110) (lf 9150620988537844842550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 137999044821018) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 693636810684973078) (lf 3244363) (lf 3244363)))) (node (node (node (lf 73735) (lf 15301926936) (lf 7674728336952530599984) (lf 73735)) (node (lf 11745419427) (lf 1026940572277620764) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 136353133035592) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8523817079) (lf 134704133701702) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 12886040640) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 15436447846) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322190992) (lf 15302574166) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227907) (lf 7231871349203642138632) (lf 3227907) (lf 3227907))) (node (node (lf 84023517438318590189256710) (lf 13691617304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015777091735) (lf 125356539854902) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853197) (lf 1130485979237498892) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 7674638245168773726220) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 125358956036120) (lf 10671579287) (lf 10671579287)) (node (lf 1144019320927797406) (lf 116553870278714) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1071984270166999206) (lf 1130500274633703462) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3391835) (lf 1071957876451164182) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 828753601907441700) (lf 548875)) (node (lf 3422871587) (lf 11544002588) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695665) (lf 1117012562409111610) (lf 141300197695665) (lf 141300197695665)) (node (lf 139654017630414) (lf 1130517867088445482) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 352267) (lf 116559775957003) (lf 127555697705030) (lf 352267)) (node (lf 12416491657) (lf 112162401255478) (lf 12416491657) (lf 12416491657)) (node (lf 120410282221763) (lf 981901280690258004) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 5460866824533992112136) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 125358687969366) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 8043645206227906461748) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 126458870415456) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293453) (lf 101164197330952) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 864791188308672536) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184567) (lf 963882482657837110) (lf 136902151184567) (lf 136902151184567)) (node (lf 105785658228184424395685918) (lf 134700107087892) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3506491) (lf 828759098391920660) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3408255) (lf 101166210400294) (lf 1597579)) (node (lf 160531180961796) (lf 100066027552796) (lf 160531180961796) (lf 160531180961796)) (node (lf 1017928978064244931) (lf 13691781184) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 974947) (lf 134702926594110) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 1116991671687872523) (lf 936853182406590526) (lf 112710479093893)) (node (lf 1342104577880973322) (lf 12886310976) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 936861435992506508) (lf 1144037464345657440) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105589) (lf 6272559592575707807752) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 126459139154022) (lf 1220629) (lf 1220629)) (node (lf 819754100241744018) (lf 116560312827956) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104419007622332438) (lf 1103464381204840456) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293463) (lf 936823495592640520) (lf 3293463) (lf 3293463))) (node (node (lf 156132597514260) (lf 125357210992664) (lf 156132597514260) (lf 156132597514260)) (node (lf 12685058205) (lf 1026940574022451254) (lf 12685058205) (lf 12685058205)) (node (lf 15369789603) (lf 137998776385558) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 7674728321559367811092) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3892510731) (lf 101166478835754) (lf 9463472261)) (node (lf 125906229502117) (lf 1116978477548503068) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 15302393920) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056419) (lf 1130517868430622782) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 119855827861562) (lf 8560226109981379395658) (lf 1187979)) (node (lf 846773498580123788) (lf 1144030865128407124) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 15302557780) (lf 16040730831) (lf 16040730831)) (node (lf 1153061709118554302) (lf 7231799291609604079624) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 954848892909928580) (lf 819740897712504856) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9002857885867424645268) (lf 1117018063994028084) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1558297154224275530) (lf 137997836664840) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522845) (lf 666609716973174796) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 963886874261880856) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 56631493189671) (lf 1130496975964553252) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178833) (lf 747680006213517334) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 139647037456408) (lf 936845485825196080) (lf 1122439)) (node (lf 15503581351) (lf 1026943870812553244) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 981902372551442504) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 134705744511046) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 117657073008712) (lf 1140957193) (lf 1140957193)) (node (lf 12819243183) (lf 17047060606) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 8560036922513145774088) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 126455380754456) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 1144014369366425654) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 134702523580428) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 1044936278015803404) (lf 3178801) (lf 3178801))) (node (node (lf 15100797085) (lf 1144034160575987736) (lf 15100797085) (lf 15100797085)) (node (lf 21475369022) (lf 139646433034298) (lf 21475369022) (lf 21475369022)) (node (lf 1908841) (lf 1130511269750145062) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 7674728322658879438870) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 101166076182564) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 7084360458003596869660) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1867834) (lf 1597507) (lf 1597507)) (node (lf 1144045712428351662) (lf 134702523875376) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1400971) (lf 864790088797028363) (lf 1044949475108126800) (lf 1400971)) (node (lf 15637881009) (lf 1035927981396901942) (lf 15637881009) (lf 15637881009)) (node (lf 981897982156300426) (lf 1008923977966157910) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924200) (lf 6124949611188743929864) (lf 25233924200) (lf 25233924200))) (node (node (lf 3422740499) (lf 1117010364392734806) (lf 3422740499) (lf 3422740499)) (node (lf 864788446912544912) (lf 9371810779537410097204) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 1117019166726881382) (lf 14295916741) (lf 14295916741)) (node (lf 3244303) (lf 855758700689211400) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 125356539822104) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711622837) (lf 1144026467752984630) (lf 16711622837) (lf 16711622837)) (node (lf 23623114846) (lf 1130488178931875862) (lf 23623114846) (lf 23623114846)) (node (lf 3244351) (lf 855785094202769428) (lf 3244351) (lf 3244351)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 1044936279760633894) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 981870486714007580) (lf 12148056227) (lf 12148056227)) (node (lf 1459205866317692932) (lf 9150539929242110165056) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 811059) (lf 16845832262) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 963870381587218443) (lf 936856480001867844) (lf 7526974222789667537028)) (node (lf 95669055742090) (lf 126455380754504) (lf 95669055742090) (lf 95669055742090)) (node (lf 1695823) (lf 15436709990) (lf 1695823) (lf 1695823)) (node (lf 2007229) (lf 7231790284410349322248) (lf 2007229) (lf 2007229))) (node (node (lf 29138736029701) (lf 139653278580747) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 1026938374864945204) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101255893) (lf 1130493675550572552) (lf 15101255893) (lf 15101255893)) (node (lf 3490073) (lf 5534689831825006821388) (lf 3490073) (lf 3490073))) (node (node (lf 10537361557) (lf 1144019866924613656) (lf 10537361557) (lf 10537361557)) (node (lf 35738356244535) (lf 1026943872557383734) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425541) (lf 1130496975293464602) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227975) (lf 81370169262100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 9328721944) (lf 855785096081817648) (lf 10000375941)) (node (lf 1368103) (lf 1026937273742688284) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 9150620994035402981440) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859763) (lf 134703328313412) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 1105978) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 1008926174841929818) (lf 3288719403) (lf 3288719403)) (node (lf 5436465225) (lf 139652204838996) (lf 5436465225) (lf 5436465225)) (node (lf 17249018081) (lf 8559964864919107715080) (lf 17249018081) (lf 17249018081))) (node (node (lf 954862087519248516) (lf 963856087935844376) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 65425170161687) (lf 139650057355316) (lf 65425170161687) (lf 65425170161687)) (node (lf 120410684874907) (lf 1130517864806744072) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309861) (lf 7674521151578461880332) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 14227767320) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 963875879145439290) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777123) (lf 1130507971080994852) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391829) (lf 792716002487304214) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209157) (lf 864776894657298443) (lf 936853188446388286) (lf 40133852209157)) (node (lf 12416508069) (lf 126454307012636) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 1008926169741606984) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798647) (lf 1130517869235929162) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957257) (lf 136348770959432) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 7822239241346715402292) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 123159932829786) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 765686709752250376) (lf 3547567) (lf 3547567))) (node (node (lf 963870386419851398) (lf 819754091852234776) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135802505322647) (lf 7896071254737473241142) (lf 135802505322647) (lf 135802505322647)) (node (lf 8265136760400524181660) (lf 137998105100300) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 15101075613) (lf 126459138850840) (lf 15101075613) (lf 15101075613)) (node (lf 106115691421873) (lf 963886874261880890) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032777) (lf 1103496269055787046) (lf 8121032777) (lf 8121032777)) (node (lf 3375457) (lf 82469680889878) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 8781505953182282924068) (lf 1335429)) (node (lf 12013854883) (lf 8486313007608072929308) (lf 12013854883) (lf 12013854883)) (node (lf 5570650179) (lf 1144040757645852730) (lf 5570650179) (lf 5570650179)) (node (lf 909361) (lf 138000521019440) (lf 909361) (lf 909361))) (node (node (lf 9887580933094851559428) (lf 954862082686615563) (lf 1071984267011932264) (lf 9887580933094851559428)) (node (lf 1044936280432230564) (lf 11543314490) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 114912724082829) (lf 1008926176989413466) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018041) (lf 630578719320277000) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013707411) (lf 14630871130) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 981896881033134132) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 136354877866086) (lf 14832803989) (lf 14832803989)) (node (lf 3178773) (lf 882780298453483528) (lf 3178773) (lf 3178773))) (node (node (lf 8043492070650799079562) (lf 116553870163992) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 8486457137089800208438) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843421) (lf 138001058545686) (lf 1843421) (lf 1843421)) (node (lf 3375425) (lf 101165002637332) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 117656804573195) (lf 882796791127900198) (lf 2483101701)) (node (lf 125906229436579) (lf 7822284264148849655836) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 9371909865326282195008) (lf 125908377182403) (lf 125908377182403)) (node (lf 2056437) (lf 16845832286) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 12214951990) (lf 8560226106682844512324) (lf 253969)) (node (lf 97318390292621) (lf 117661435789398) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 1026938377012428884) (lf 7449747535) (lf 7449747535)) (node (lf 69826438225983) (lf 666607517949919240) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 99516339626131) (lf 1117019160485757030) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 8486484157588052852788) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354475983060) (lf 1103478674856214536) (lf 136354475983060) (lf 136354475983060)) (node (lf 3244315) (lf 6272559594774731063308) (lf 3244315) (lf 3244315))) (node (node (lf 103914386186381) (lf 136347495497752) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956079) (lf 15302311990) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099005867797004452) (lf 1130511268944838682) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3408201) (lf 8560226080294565445652) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 117656804573208) (lf 1044936280431722544) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 9371900838335818137628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687883331) (lf 9372062987713613070400) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007269) (lf 1103509465208782916) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 136348770959418) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 15033794656) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 9371927891819419615318) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 828752500516749320) (lf 3162371) (lf 3162371))) (node (node (lf 30238650343447) (lf 10469212184) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091763) (lf 954863182198292534) (lf 105015777091763) (lf 105015777091763)) (node (lf 9224362949183415074970) (lf 1130531058946473992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 747674508655378444) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 1008923970718318616) (lf 6375858207) (lf 6375858207)) (node (lf 1144019871287656622) (lf 1035933474257109050) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 131407143526567) (lf 137999715909668) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 101165136658454) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 1035913685262712860) (lf 909834889216999492) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 954862088592457780) (lf 11879637129) (lf 11879637129)) (node (lf 12101532530700077023300) (lf 1144037459110920264) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712130775) (lf 138002668699728) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 126457528508518) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 9371765743541136310324) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1117018066544164954) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 792708305905909768) (lf 3227913) (lf 3227913))) (node (node (lf 1261021641035644936) (lf 963869282075574296) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 8486367065097252634678) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 137998105296908) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 8559964871516177481748) (lf 3359031) (lf 3359031))) (node (node (lf 123158188507292) (lf 16643981336) (lf 123158188507292) (lf 123158188507292)) (node (lf 141300197744825) (lf 1117009263874179130) (lf 141300197744825) (lf 141300197744825)) (node (lf 16712016101) (lf 1130531060959739942) (lf 16712016101) (lf 16712016101)) (node (lf 3514795) (lf 828753601236353050) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286727) (lf 3457393) (lf 1044936278955327514) (lf 286727)) (node (lf 2617548835) (lf 954857689472204828) (lf 2617548835) (lf 2617548835)) (node (lf 12953559225) (lf 125358956036154) (lf 12953559225) (lf 12953559225)) (node (lf 13503584176538181550126) (lf 1130511270018580522) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1138699) (lf 98967589650443) (lf 111063023042630) (lf 1138699)) (node (lf 12416589989) (lf 1116991675178090548) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 16643981384) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 138004682096734) (lf 16577781975) (lf 16577781975))) (node (node (lf 1450129) (lf 1117009263874179083) (lf 1450129) (lf 1450129)) (node (lf 11879702701) (lf 1116991671687921716) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 9372063002007264231514) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 101164197134344) (lf 3195149) (lf 3195149))) (node (node (lf 50029859659795) (lf 1116991671687872536) (lf 50029859659795) (lf 50029859659795)) (node (lf 12416639157) (lf 1116992771199664182) (lf 12416639157) (lf 12416639157)) (node (lf 105784551419033653416149022) (lf 134702523645972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 828753600833699860) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597575) (lf 3416479) (lf 792724798580326438) (lf 1597575)) (node (lf 1351717) (lf 7084369465202851627036) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 12885491776) (lf 15235326147) (lf 15235326147)) (node (lf 663601) (lf 1103509463866605616) (lf 663601) (lf 663601))) (node (node (lf 112710479126669) (lf 12080701492) (lf 936853181466984510) (lf 112710479126669)) (node (lf 1400875) (lf 136350985551930) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 125359359623264) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105595) (lf 5682263782215928414216) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 8043735278220454035508) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 74773099495432) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 954868679756480536) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 117659958689846) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 137998776188950) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 8560145015501272629268) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 98965106622488) (lf 1044926379994955814) (lf 2483200005)) (node (lf 15369412773) (lf 9371810766343270563868) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839618) (lf 1026943873228472384) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023651) (lf 134702925660222) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 13690683403) (lf 127550328913990) (lf 647199)) (node (lf 103915460010125) (lf 1035944474071318612) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 9371927890719907987540) (lf 7449731143) (lf 7449731143)) (node (lf 1153061709118619886) (lf 6493929528659879837704) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117110136348821) (lf 17046683659) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 123157382692916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16644833492) (lf 1103489669972656136) (lf 16644833492) (lf 16644833492)) (node (lf 3391773) (lf 666609715362562060) (lf 3391773) (lf 3391773))) (node (node (lf 12684861581) (lf 1671192) (lf 12684861581) (lf 12684861581)) (node (lf 96114251527134608856825886) (lf 9371981917422762115126) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616135) (lf 1130531060154433562) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 738672806958759958) (lf 3260747) (lf 3260747)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 936845484885590064) (lf 188423)) (node (lf 12282290339) (lf 8486484144393913319452) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 981901273039798344) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147495) (lf 138002668585030) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 1116998270033264704) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 1117019162968784998) (lf 7449600047) (lf 7449600047)) (node (lf 114912791199888) (lf 1117018066275729494) (lf 114912791199888) (lf 114912791199888)) (node (lf 3252619) (lf 747672309632122888) (lf 3252619) (lf 3252619))) (node (node (lf 84023517546408279781031942) (lf 116559775957016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 1035927976698921014) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853149) (lf 1130494775330652172) (lf 14832853149) (lf 14832853149)) (node (lf 3244331) (lf 882806691430170636) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1035947767908483096) (lf 12819095707) (lf 12819095707)) (node (lf 1581121) (lf 119852807815226) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963174) (lf 134702523793446) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440987) (lf 855766397270605846) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 747687702794911780) (lf 286739)) (node (lf 6644097059) (lf 1116987276057837596) (lf 6644097059) (lf 6644097059)) (node (lf 17248559289) (lf 1144034160575987770) (lf 17248559289) (lf 17248559289)) (node (lf 139654017630382) (lf 138000118562858) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 614411) (lf 1409163) (lf 130854232637510) (lf 614411)) (node (lf 15637880997) (lf 954863188104085558) (lf 15637880997) (lf 15637880997)) (node (lf 120410416439491) (lf 125358554316884) (lf 120410416439491) (lf 120410416439491)) (node (lf 206716307161192) (lf 5534653800828964536328) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1543675923) (lf 125358688002134) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1026926280236859444) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 136354475212896) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326221) (lf 1044936277747367944) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 954863182198259736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 981896881167351862) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 1103509461987557396) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522875) (lf 7010555462912068419604) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3441023) (lf 909828290939273254) (lf 1335443)) (node (lf 1315079680977813508) (lf 9371765730346996776988) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1613893) (lf 1144026468424073280) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 138001461477438) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 1144013269854748683) (lf 8560226103384309628990) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 1116998272247857216) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769868) (lf 126459139686502) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2105565) (lf 6493920521460625080328) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 1867787) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9150539922645040398388) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 1130485978969063432) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326231) (lf 8560226073697495678984) (lf 3326231) (lf 3326231))) (node (node (lf 156132597514252) (lf 1035933474257109016) (lf 156132597514252) (lf 156132597514252)) (node (lf 12684992669) (lf 8486484158687564480566) (lf 12684992669) (lf 12684992669)) (node (lf 15504007363) (lf 1103509462121775126) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 8560172037099036901396) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 105562176487448) (lf 936849888971980842) (lf 10000343173)) (node (lf 125905692565637) (lf 125358017052700) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 1117018064799334464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2056403) (lf 138001460740158) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 119856096297018) (lf 1044949469739335760) (lf 1187975)) (node (lf 846771849111306380) (lf 125358688272470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040714443) (lf 1144039663905783892) (lf 16040714443) (lf 16040714443)) (node (lf 17249067257) (lf 675614715594063880) (lf 17249067257) (lf 17249067257))) (node (node (lf 954862087519248530) (lf 85765799510040) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 1144039661758300212) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275482) (lf 1103492968507588616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 8559955859918876213260) (lf 3178789) (lf 3178789))) (node (node (lf 8117414155484147122316) (lf 981901273039798296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691372703) (lf 105557948629050) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 1130500274499485732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 7674593214670058078230) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 94568469200907) (lf 8560226095687728234544) (lf 1237127)) (node (lf 15503646887) (lf 1035953269090598940) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 1008923970718318664) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800663) (lf 138004279394374) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 15301926984) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1144050656337707128) (lf 16040468655) (lf 16040468655)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 8781397851398063046664) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 1409048) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 864791188845625398) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 138001058463756) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 1071957875780075532) (lf 3211569) (lf 3211569))) (node (node (lf 15101075615) (lf 125359358738456) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028272) (lf 119860458373178) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121032807) (lf 134701315047462) (lf 8121032807) (lf 8121032807)) (node (lf 3293535) (lf 8560172038198548529174) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 936849888569327652) (lf 1106053)) (node (lf 12013838499) (lf 810733699665920028) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 136354743648314) (lf 4765294659) (lf 4765294659)) (node (lf 1144045712428351662) (lf 138001058758704) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1663115) (lf 98960878764043) (lf 1071971072872398928) (lf 1663115)) (node (lf 15637815433) (lf 12215222326) (lf 15637815433) (lf 15637815433)) (node (lf 981896882577490058) (lf 125358688534614) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130793) (lf 6493884492663606050824) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570224147) (lf 1144031961552699403) (lf 5570224147) (lf 5570224147)) (node (lf 1466419) (lf 954862082686779444) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1144040764491153510) (lf 14295916693) (lf 14295916693)) (node (lf 3260687) (lf 7674701293364533772296) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 12214255640) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 7896161326730020814902) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818512) (lf 1130494776001740822) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 882806691967041556) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1089541) (lf 11543830539) (lf 1071957877524906022) (lf 1089541)) (node (lf 15369281699) (lf 10469457948) (lf 15369281699) (lf 15369281699)) (node (lf 1459212463588810756) (lf 9371900858127027437632) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 679987) (lf 138002266783818) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 1008906381149601846) (lf 107758448328772) (lf 7527046280383705464964)) (node (lf 94569476931722) (lf 1409096) (lf 94569476931722) (lf 94569476931722)) (node (lf 5436465227) (lf 16644669560) (lf 5436465227) (lf 5436465227)) (node (lf 1810621) (lf 666607516339306504) (lf 1810621) (lf 1810621))) (node (node (lf 46732801155093) (lf 139653278687358) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973740181) (lf 117659824472116) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711868629) (lf 1103473177297993736) (lf 16711868629) (lf 16711868629)) (node (lf 3522841) (lf 5682263784414951669772) (lf 3522841) (lf 3522841))) (node (node (lf 10537361549) (lf 13690798104) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244511) (lf 123157516910646) (lf 35738356244511) (lf 35738356244511)) (node (lf 125909316706469) (lf 1130500273828397082) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 1044916484390305812) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 13691314200) (lf 882806693846089776) (lf 11074117765)) (node (lf 56628540137507) (lf 8486457122796149047324) (lf 56628540137507) (lf 56628540137507)) (node (lf 47834058006599) (lf 9371981922920320254016) (lf 47834058006599) (lf 47834058006599)) (node (lf 1728691) (lf 1103496271069052996) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 475147) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 125358956707930) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 8265123247394833252438) (lf 6510223433) (lf 6510223433)) (node (lf 17249018049) (lf 828747002958528520) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237015) (lf 981870486713761816) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 864791188308705334) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126020867820241098) (lf 134699301978120) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3162407) (lf 6272586616372495335436) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1117009263874179096) (lf 6375596059) (lf 6375596059)) (node (lf 140200551833775) (lf 981890277923356730) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608643239) (lf 134701180829732) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 7674638250666331865110) (lf 3424597) (lf 3424597)))) (node (node (node (lf 40133852274697) (lf 112160655245323) (lf 1044939579503476798) (lf 40133852274697)) (node (lf 11208532105) (lf 136349911810076) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 14630469704) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 138002266046538) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436219409) (lf 116561923440651) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 8043600170231632674868) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 9150593986731289870426) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 8560054936911655288840) (lf 3383707) (lf 3383707))) (node (node (lf 7896026205551422750854) (lf 98959939239960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 8043645207327418089526) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 1130514566540247052) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 7231799298206673846292) (lf 3424565) (lf 3424565))) (node (node (lf 15101075601) (lf 1867800) (lf 15101075601) (lf 15101075601)) (node (lf 12953575613) (lf 981901273039798330) (lf 12953575613) (lf 12953575613)) (node (lf 136904835916005) (lf 1130517866820010022) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408225) (lf 1044917583901933590) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 7674728330355460833316) (lf 1597573)) (node (lf 15235080355) (lf 98966515908636) (lf 15235080355) (lf 15235080355)) (node (lf 6644392003) (lf 16643981370) (lf 6644392003) (lf 6644392003)) (node (lf 7449944145) (lf 1130514568956166192) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206973497100812292) (lf 963869282075574283) (lf 882809985267433534) (lf 1206973497100812292)) (node (lf 1044931881714614408) (lf 13691617338) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121509793849541) (lf 125358956970074) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712016057) (lf 7674476113383164837896) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 125358017249332) (lf 3557187603) (lf 3557187603)) (node (lf 14295802005) (lf 139653412798566) (lf 14295802005) (lf 14295802005)) (node (lf 3195157) (lf 7674728314962298044424) (lf 3195157) (lf 3195157))) (node (node (lf 981871590655615114) (lf 119852807700504) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814629402) (lf 116560447045686) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101305041) (lf 1130507970141470742) (lf 15101305041) (lf 15101305041)) (node (lf 3408193) (lf 1044936278552674324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 126452897726475) (lf 7674728331454972461094) (lf 4630585349)) (node (lf 12148121765) (lf 8043645193033766928412) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 8265123235300205346880) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007267) (lf 134705745166440) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 1116992772475125814) (lf 936859778536783942) (lf 385041)) (node (lf 95119232770189) (lf 119860459044954) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 9371909876321398472788) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563640414) (lf 8559955857719852957704) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 117108525670547) (lf 1117019160754192486) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 119858847760436) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034138836) (lf 1130500272620437512) (lf 15034138836) (lf 15034138836)) (node (lf 3277083) (lf 6493920523659648335884) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 119860458373144) (lf 121506572230797) (lf 121506572230797)) (node (lf 69823350956063) (lf 1117018064128245814) (lf 69823350956063) (lf 69823350956063)) (node (lf 9003056068993060733092) (lf 137999044624410) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457353) (lf 8781587009179482718228) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221798021) (lf 117653515730955) (lf 1071957878195994672) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 8043744272225569259548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 15302492232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 139647037456442) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 1867948) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1026943874704867414) (lf 123709085573325) (lf 123709085573325)) (node (lf 3187075) (lf 738665110377365512) (lf 3187075) (lf 3187075))) (node (node (lf 47830836387863) (lf 1116978477548142616) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 963870381587251254) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020317460381850) (lf 1130534357481406472) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3309863) (lf 828755799320117260) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 125358687567896) (lf 1302683) (lf 1302683)) (node (lf 1144019871287656606) (lf 12885426234) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 135805726941351) (lf 1103509463061299236) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 936849887629803542) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205143286557491204) (lf 10469212171) (lf 936856486981271620) (lf 9740205143286557491204)) (node (lf 15637815463) (lf 981883686356729908) (lf 15637815463) (lf 15637815463)) (node (lf 12101532530700077006856) (lf 126459138850888) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712130743) (lf 1103509466014089296) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 1671179) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 864790088797077556) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 126458467762266) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 7674638242969750470664) (lf 3260681) (lf 3260681))) (node (node (lf 153933305790472) (lf 981883680853491736) (lf 153933305790472) (lf 153933305790472)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1103509461450686476) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 693635711173345300) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880251736208) (lf 17046683672) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 12953575601) (lf 1144030862041055290) (lf 12953575601) (lf 12953575601)) (node (lf 136355080093924) (lf 1130534359494672422) (lf 136355080093924) (lf 136355080093924)) (node (lf 3539297) (lf 7453250302382673575962) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p37595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7441f083e507160dc470b83e703a202f4170808d1ade0c143b6876f0dbe1b8c3b1870723c6469c0d2809b00060aaa003c80723ea47448df917b05ee01c435181e323460f841f283711c2e35bc1f38007096a12f4264888f01d2042473e4007811a03bc00351f5a3a246fc8bd82f70d46380c1b19178a33f0434089919f1b6947ce03c800102c547c604d83050e0e47be412876ea3db025c8eec4cb01d147468e8827503c647728f2d1e5019547ae4098728a3d31ca48f3c8130e29479638b911302c5477617b80fb23a202448e78071100e1a8c1f083e501d20f9c1b891cd23ba478e8f08dc503b636528f0c1d303ae36b28eed1dd1c2d477e0028460a3bb476c25a800701e609dc13c86211ab9001e16d830523061db400380670dbe36643b182aaa3b7022c0468db4a3b303dc0798d54a3a30bdc04891cf00e2201c35586a30ca2193c16491d103c60f841f283e706c60dc407d80e9239a45dc0958e031b3a385c6dc82e103a6022c25a80910c9e1934033918301ee03cc71d8d43009a132c05b9111094a10b28ebcdb703a6366a8bbc091038245da392c8230e49460603c80cb23021be28eac52502cd474e401873ea3a30bdc351826722f1473e10d82b8a3971a8c1fc8d9386c60f72403c807235638aa403cd93100e1aac17f82c905e6468c72151c985ae01a435180cb23061c541f386e707ba1d6c1a7825a9b27078c6c951c5a26e0f9c1a783dca32b46543ab51bb83a6058a8c8c2f706fd364e8e5834f238a201c1618e2b2392357c0798065057e384c16a91bb0d4646441f081f905ee07046ff8d93226e00ec3ab86df0df201e4721817906ca36c28e6c1b7234d472e351919107b947261468e42a23f0c1488f825aa38f208c3ab51c5900e470e8d591bea383209439d51bf8d5646f616682d1012a0bcc8db51bb900e1aac35180cd01a2034c1f0831101f60b348dcc2d1236f085415c51b5894212747388e5f1d06105c23491b11d0d46ce41187b0a36312e403581d701961c4438a86df0dce1f343da84dd0aee117a8d7c73b235b20943894009831e1cec39f86e30dd21c4c3e380cb0012120a8d5c1e30d4646a617683ff07c1462e8c58718a34f1a948d2c093033d45ce328864500de01c41bf9172a3471a8c0f191a187f60f828cfc1e72261467608c816ea3371cac401875ca333058c03c91978e4a465641186f88e3f209438f5193809a43da8c8c3fb1c8545ee04a917aa31f0134042518d893a12528c5c25b23131bb43af4807900e2b7a8c3c75f01961bb438c51858d4a46128bdc2f3056945c6351836507f60f7289bc20b04b5201e351880707ba45c48b9917b01b2038c16982f705da0bcc6ff8e2b1c2601a404691371d0e1a940ed81d71b6237248c2c121034544de1f38e8722ea460c0798d5f226e02128c1c30501961db48c0c8230e2145fe07b83050eda1b7c38880cb097239c28bec3050eda1b7c38880cb22ea3a1a8bdc8070d4645e60f183e4a2ef01540595175898a39c28b9c6a301ba037c1f251718d4643960688ab581a60f92403cab50d4e191431e85fd071e1a82378c6f1100d2ad655a90e515d544de326863d00a2014c2e050e58bda0ecc1ef86a315d92ae6872868e956b2ae48b88e8b0c9a19142f78ab5226e178a8b8c5f51d152ae655c917115ce17c474551718c9a191413785e2a247091c89151318d4a43a604981a287bf199487443dd87be038c1ee478589ae17d489846f58dea1e128a6c333043f45343c3421d843a087c32c516f8a1e1f6434986f38de6207a37bc6f7105145b605384b2a2d7199c2f9868ea2d306140d651678fb20c6c37987790665459633286c2a2c70ccc8b0c8170eeb209c3ba515b8cc2456a37bc6f7102a1a4a8afc4ef0a1d4576339845b0a51456e1918346a2b318dc19951578cca1a4a3cec6f70f3945563eb850e8f471fec37987a307d9454e33886c2a2a31e743bec82b0ef91dde3ea88270fed1bbe3bb83ed0dde1e828a7c829229b20ac3b9514b86320cca8a4c16106b520464088638a28f1d243ebc81b0fad451635186790d911cd63798734a2871bbc3c0835a8fbb20ac3ee5141a276196289fc749227b206c3bb513b805e00c42d951398cee0584295430386060fc289bc5ef04de2ad289ac2f1056544ce2b7843f095544c6347912f8b2613ae40c881b0ff1138e27180d509d516ee32e85baa25b1b3c350512b803600c4224512985e60aca893c6af0d6e15ac0fe81fb03c6104a892c33b023a052a891c66107220e941a251218232052a88fc757223b208c3b6479190461e4288dc6a30da644661d386b8a22f035407281faa22b1edc889c8030e55444606d80e10069443e10b82190cb1443634f8546a21704040f081f8a21315ac25745978af2165a883c10103c207ea882c101220701b404251018232053287fc56b0965080e06780dd03fd07f610180d103f943f63518c208b4f041c18a459f8b4e167c35c50fb9aa2152c6ac50f98cc2091c2e150f5812e108c87a50f780da041404250f58936132c24850f384a208f401a50f18ae60ebc35c50ef8ae61ae2876c2f5056943ae2b586b8a1d31a44873c6c121cb2054871c82b105143863348692a1bf19ac34950dd89f613f401a50db8d2618c419850d986420ed41ce50d784360bc413850d58aee13d42a64cab89ae32aa869c45b08f9) (ReplayFast.packedGroup 6 0x490e03488e5060a1dc4409875b247744dc12d8e291b69385e36f81e11b8336cc6dd86510c8a36541c1835324f22da236fc79d0d46494405d86df24720f8236fc79d1c2e36dc9218db305ae01a43e491bf012202ec92886a307ce48ec8b980fb03c60f94074834f099e13346e08dc3011e03dc36f83051b6a1dc415c8813040a1d6c12d526d84ea0b223ced1ab24da18f4328864d0c8a1a8c3ce8dbb24ea0c3493c9277077249fc1bd827304fe49f293fc63d0c9a1a8c143829524fb16f468d5277a4da1e746dd9275061a49e418386510c8a49f4137927706f549f6351860f0dc6372293ac79d1b7649b431e86510c9a19143518aed07720f0c5568a9707160dec139827f0b7a2b7a3ced26d0ca219143518d6f24ea09ec1c1879d24f20c3493dcaed07862a5a93cc6a324f20ed41e18c5aa4f31a8c5e583b916fd1e76326863d24ea0a1c14a85bd1ade1944322827b070649dc5de926d05fe0c843ce839ea4ef193431e8287052a16f493b8c4c8f3b0fac3ce8786a4ef0c3456f52759ade49b432886450d460df493a830d15da49dc54b52758ca219141be926d0d4649d45bf8c5b24ef0f0c71752758ca219141be926d0d4638bc1dc83b5179549b6328864521fa2a941868bdf235649dc6b7927506fa49b293ac63d0c9a49d293bc63d0c9a36e493ac287052a16f460a527387762da2938c27306f549be8b08330a4db2da41dd8e2ea4d73724934c6bd1b89499e157876710261d6c932c3cd23ab171430651a183d20dfa70bd25103ce47548d08e16a4c719bc2bd86c2a4c30c6c198525f9c96130c729525d83ce0f9292dc2270d460e5c1c88d2316aa0cc43bd87a724b3208486f525783be473292ac77b0f4e20843494d6f83ca35ba929c1e307c1494617d924d85da02ea8eac1e71ade194432286a305fe02ec17d91a107ca47541bf524586420f0c1cf517781f645da91bc6a305f645962668612905320ac4149164a1f743ec6984583896a133c2668583230603dc73e8e750a96370a3e4c2ff0d4602ec17d917922f648dc92182ff01760bec8b986510c8a1a8c1a7837f03d20f841f38d6f23b649248c2924501d6030407780f7249a493c26784cd1bee370c73e8e751cce44dc20d854b0ebe1fc43e48482a49f1a8c309524d9ad23834048924b899a03a2924c2d505ae378a922cd6f060a1dc4409875b230a476c351924504c2491e2e2860ea48b46143518db30c2612d48c181d71bf1490e17f80bb05f61a8c0f183e523ab09bc307519f80ce383c704919f03b64752920c41b002948fe2628df0a47b1a8c0f4836507c9480e07c9202a46f48dc91dc2fb0d46468491cc0e50c25468635191a0a46b01bc0f49234a46f0bfc05d523586ca05ba912c31b244948ce15580cb235a1d92918c8230ec5472604a82f3057208148e4522f819648b68f39136a457204c3ad522990261bf290cc0692431489e03380cb23d2059a912c331043f087c1cf522390561e1a737c5c90b9e39ba910c0f301de47643958d268edf082c3b7521f81ca0f928e2c6a5012e12546ba849d1ccd1dbe3b791368dc71a8c629860318b51b7e10580690d460aac3b187650dbe1b8c3b68759238a0c1290ed1610d21486e0279104a43300ec03c5163a2c61a4290bc6a30ca219140f191a306fe0f9290acdf30b9e398a909c8250e0d48466fb872b1acd483e1a791368177201c30e80baa41b015c059520b904a1d928f3d1e70eb5482603483cc8b0706242c18dc48edf1d64371876ea40f1c444118704a40b168c272520381220134059408580de021435586a923bf013402781ce8e57132c39546ed8eae1d7c36f86ed0df21ee48ef46e78dce480638a80caa3ff188c70651fd81961c4438a86df0dce1be43da91dfa3be01f28fdc8130f6946363af87f10f714616034806b1be145c612e8e29840a0ae2374d1711c790f36105825c8177001c40383cd230a02ec3744d8580de021205dcde503d247f4700820b01760b94034876f0dc61d648ff476f8eca0aaa395c0910d4a4632374d18501d602f41e68807000e379417280691b36078c8fe8e01041638a469f91cd0ede36dc12d81130eba1ba4395816302f2385c6c283fb23f307040fc4e29800e201c70b8de50c9a191431e8299051a178c71485bd0b92344a8d3c41b0a4a119a8c2c1e3079a02440038de5100e47ec8fe8e01230a469c8fc518584160b94034918523ff09742e78e1ca3c7180c68251859ade36dc8f182e500d21d6c3738715230a032a8fec0910d460bcc15a82bf07c20f9415c838b003a009407d8085053547ee045808d1b6e380489882f3005e0ae28fcd1e305ca01a406587150dce1d6c3b791d780d2096c89b82051c020bcc15c476f8d460d3c3b751a7a39a475a1e6c3cd0d461dbe1ee83fb1c2d0f36003880703c6469c7118de5237e45ec700820b05ca01a41a7825b0eb61b9c38a87590dc61f0c6b5808923c61944322876f019603ac1e6837f071647d28f1c4c71c390f366b78db700de35ac04481091c4a132406580ed1a7e478c8fb83cd01d2006487b51f7821247d62d18200a3c713242658e1f1c3a474620d854b090d469e6f291bf22f6380410582e500d20d3c12d875b0dce1c546b5808901e212f406581d10edf1dbc6b78db7230b075c7124d6f812646123b7cd9b03b63892003c8070d460bdc8e891f5000e)) (q (ReplayFast.packedGroup 6 0x4aac62280e50d464ab41db85830116074407280e300ca1a8c1a88e4d01ea12ec065871510261d6c20f825c86a34abc1ab83510b06044c03286eb04ba1d7c3f887b92546392c260854b08394a8e07280d70d4a126472484150a4a131423346eb81ca038c351841f8b8a185c72985cf1c91107604581d100ca1c6437587410196063c07981a525460fa400a879f083a107c407c827101e18e2957c5830226074403292af04b61d7c3f8872d02ce149472452af81ca038c35183b785ca0eda956c15701c6485a955d2171c9d0f060ab86510c8a0ecc1c183c0a553085416852a781160b8c07180d700ca0e6c0c28e0f05720af41028d7d04b603b401c870d81361c343af52a58b4613a291fc113011607443518b6d0b0215fc913898b00ee2d62622c15703be039407180d70d4a194432286a30c9e36cc90b83831bd637e46228bb30a9637cc24c8df10a6600cc29282b91bc60e6c5af83bb18092ece35286a317660ed41dd8c0e988b038c07286a3247e4a925ebc6a50d462ddc62283c317ad48fe6fc80e302ae485c6f586510c8a0e0c0ef8db30d46193c35e923f1bc60e6c5b689a502c214cc602523f9bf2038c0ab92171bd61af4173923f03be36cc04581d101ca035c03286a50d460ae401984991be6152c6228de9081637940799182a54b184c6ff529f80ca4a7a1e2c39b07894a8e06880d7006e00e401f8d71254639122c1c0e301ae08141058582a547129405a52a180ca020294fc03d00f14a762e28616a537384c15d8de0a533152c6fc529785be0b5470c529585ce384a8f9c5251809466623684608e03019438087f10ebe096c007800323311c0603287010e5a47ca8bac4c922e9479e8f3826097671a943518bb307722d82949c6bd07914a4606583c9251f1c5c4018796a51b184c6d8528b857a3592944c4c51b4d4a1e70c83531b3546b600a80cb235a1b823b5c7f10ed546de0f4837a9b9f373c7008095236d4a0e9418dc88577085415d528581ce13a2941c39b1c2549e60ea808b24f11ebe40987aea5030854166527f85d2378a93ec79b0f750af604882bd056949ee1778612a4f30f140c687990fe21d02903d207019549de38980caa35f0e6c06591af031949d6700839b1c31364e3518d92a4e702544ff526d99e20fc215dc09505760ada935c06501da026c03d9269a4521c2292dc39b0551490e27a85770a9d483617683e0a39f023415451cd83ce0e0a88ec3b907d5385e35582d1059e0ba415c4789904e1e226e1c79b0e1d37063b5870d8fe21c326dbc6650af21e126c5c09101fa0b0c9064cf18ec61e824ffc21b05e20ae24a4c945130a2cb40998a1e928b2514098813714b125164ea813912b923663b5801511ab1fc437548199b5a1af46d847e590061c5a3eac4f122dd1bce37987d88f3b19943484787905a1dbe41387e48ec7206c40c47318e32032a383c7e30ffa20c236fc8270fa9095618d8332833f1e7436f819f04a90ede3098e5283470a64728419f91aa0edc6b78d9f00ce386435281df0346067c8e6802f0062046c0d28d711b160224077804101361c1c382882510461c4c3b187310572039c16982f50932394c72584c30196076c72747319ae2022470c8e0505aa0aac10582091bd6375413a8e2e8b070ae470243b79ade1aac35186a7076e160c46c894508260e440ef91cd05a2090c60a873116aa2f2c18d925a8e6330541e18bbc8b07235435586510c8a0e0c1be826b239e09d41c582c90b050ede46a86ab0ca219141f3858307820e0c1be826b239e49b212ac6df1b760edc12a83c187ce49e493990fc84ab1b7c6dd83b711b21e746db82d90d561a9c4a2841304aa36d48ed8dc1059236cc146820b1a620aac0798763223a0c1212ac6a70d561e7436f8dbb076e2514209839104aa36dc16c86a3054e0bc417a8db31b9201a44a49269128e2d544ff8bcb06360f041a983a30f0e20ac3988dc50992460c079817e876f095407180d30f3a36dc36f8dbb05b21944322834f04d636cc1bd838b071e0e1c1db82a705ea3724351820112921dbc9348c5a9293372493490fc8edf1a8c1dc8b5513fe348c18d83a30f0e20ac3b988150666438409b8cf10a6a33522c1c6a3154a2bb41dc8aac876f01a46da91db0edd095636f8dbb0f3a1aac35389491b660edc12a84130716160a4a4cdbb11aa1aac35186a7239e37044a48aa515da0ee4556838b0825252635589489b8336ec35588d912930b2413a8db8928b49e45ef48d98d4612f693d8aa484ab1e7446a86df0d561a9c12a83b707ce104c1c584bc91ab1aac04a8091059a223a2c1c6a50d4607840f78d951b8a0d4c5e58bb10af22eda25ec0690f3a36dc36f8dbb05b21a9435184bd11aa22e45e588bb176248ec3ab88230eda0c1407580e90b0649aa46ac4bd0f3a1b7c6dd86ab0d460f0c1a98aed128a36540b7802f05720b241218d1a897b1e7436f8dbb0d562a9446a8b6906a636540b7802f05720b241218c14876f36cc3ce8db70dbe36ec16c86ab1c2e0edc87e8aa511b2235c5ef83bb24761d6c4098767055a36d415c821505a203ec0fc80b117e10ede70b86df1b8201bc6d9879d1b6e36ec1db80eb01e607e40428d30876f49e41a7806905b21a8c92183b9076e252491d875f0fe21c6425e8947019512f635184b501d2184c0848dc9097a370a91dc0692475) (q (ReplayFast.packedGroup 6 0xcc20a84230966368c07d91b101d20bd470648d980ca382c73a809513fe0bd407a88d8a5770b4c30952b9899a4aae35192a785ea184a8d8c08b1bb303d423891b09b470b4c16c80e9057203f470048d9857211c46f9821505c637641abc0cb007a4aaa1a8c19f25721a9460581e301ca368c07a835107362364726435186a20d5c95352b986ae03946d180ed01ea471495c88d91ce94ae62a58da301ea39f46b2c0e511b30344952435783c607841a892730d4a0d5c46c8cdd1aca4a561cd8c0aa3333a1c2928db09acb193c32285330d4a393c6cf852519b5337632786450a661a943518e051b32383c70985250d7a337246cc3570c9e19140f0853303c6368c07a80ed01e60d4493992af1aca369c1cd9199252a152c46c8e24a3334ad48cc92b79afa1cac73e51998d46466295acd810e563a0a94ace7b1cee1af494a48d986a249cc6d180ed01ea4abc0f18da7073607846b28113017e077c8ed841b0a9623641398ddc9b4f393c7268d710a96369a6b2d2b31aca1cac6d552af9c1e35a4706854b0e56382a46cc065007a082446c82ae9b47368c0cf51d18d7a341238dc71b0195368e6d181df06a249cc8ed81d100ca078c72492af1c1247440658713104a1d9415650fd8d7a43f2156c39b05594ace6d6854b1b514abe95382df1c914a9e9398e08a51b204c37252899b7a4a328e8c0e501c6493c8ba8e6a9b47067c8e88da30d4a191432781e325124a9c6cf85330a4a392c2a58cdaa51b38141708e52a3a3368c946835703be0d4493991db03a201940f48e4f1c0a394c17080cb0e2620943e192a723a2392a953c1df06a249cc8ed928d03a201946d183571ca6381417080cb01ca035c35291f389324a8c2118e449b474a341ab81df06a249cc8ed81d100ca36f406587130e2a1c5c412881310061cec3b287b50fda368c0cf81e110324abc8f9818d254e4ac600782a8a3e707841a8927303be039406b80650d4a4a0c1cd91f31c1a36647078e0b08e2149424c841508bd20668ed86a50d464ac4607819302262062958d2830736366470786bd0a4a163a957c1df06a249cc8ed928d03a201941ab8dbd0196067c0f08713104a1d940c292a703be0d4493991db05594ab606592ab8e22208c37c807ca54f193c32285330d46384c6cc91991c1d374e28f85469b470d5c0cf835124e64a346de8da30736077c1a892731ba54a5632786450a661a943518c0f180a152c948c5251b51368e6d181df06a249cc8ed928d03a201941ab8dbd01961c5c40187ed1c2636d470591f383a207846cc8e0f0a4a1af42a5858e9b7b0b7c94a4da3a51a0d5c0ef835124e6476c0e880e501ae019435284950936368c7098e0705ce4a8c0654da3a51a0d5c0ef835124e6476c0e8806505be032c94892a31cbe36f435e839b03c21914351864f0a6647cc6d152a38e22208c37c8065251d4a460ef835124e6476c94681d100ca0b7c065871110461be472d928f807e11b403e528d86ae131c2628e86a5171264705528983c6393a91fd1cb1c79374e8ed81d100ca374a91dc2df073647f600982aea333149435e8c04a30f11cc8bec06523f9374e0658713104a1d941564dcd8a4a489a6e4c7110195369e3958e4a9b17000c03e4d83a52e0b647024c4584160f223d5c4c51c911bae37582e505ce37aa375cdff05c6394a2c1c6a50d46381470586bd0a96340220fc5cf07990f062e79198876f1a8c35e839b18410d460f0835103be074407180651b2a365c6d6808b076e4a241e08d9906ae36c4172841f079203cc076928b1b35107e2e78da68793461c12e43c186a2039407186a3251a0d446cb82dd1b5a4a240ef8d9501c61a9435183c11b52152c68286bd242e367a1e0c3b703be365404581d101ca035c03286a50932369c018801f082a108c2e78da3007e11b423087b10f661ed4411882510261eac370871508660054065850b022203b46c18d65038205321dbc0e301ae081410582b91b310d46328864502ae31141a883b707660d4c1c185830dd6107c07683531b92044c1a982e301ca038c06b80650d460f041cd83c904c2096c2e28205040e185c15c8dcf1b9a384c6b486bd1b1607ac5c143c983a21a943af875b0fe2204c396879502ce0f242bd857f17ae07bc5d5441f86a6160c089808b05c607440328dc9083e081c12d875f0eb61fc440987190e5a1e5406581670b0a0f226e4ce3d1c4a102c5eb92a716ad1bae6228351076e0d4c0ab86510c8a0ecc1c1858300ca03cc1ab86eb1d0e022c1718dc91c1e0e6c5b44dc983a2039407180d70d4a0ae401984992306130c73b46eb80ca0b8c1a980f306ae160c04581d122fa1af426492908dc74a3c065458385c6077c0e880e501c6035c3518dc524761d6c409879507921af43098dc8883f038c35183c10736373c20f840b17ae2e0c0c28579144e07b45bc441f9c060aec6e943c18d4a48fc5b043b783be4ab46dd8c4502ae038c9558351255e38bc1db83c106ae394a20ec0e30c250f0671781df1b76022c2c1815703a2019435282e509920f04943841d04ba1d7c3f887b92546392c2a58c40883b172414a8e5087830b9403280f301961c54409875b04ba171437143b783be36ec04581d100ca102c94380f305ae0d5c72984c923050d5e07280e3249d0d460ab81df01c60f041a892171b750d4607181570782) (ReplayFast.packedGroup 6 0x29e26dec0651ce24a3c72f43b780420edc7094189830e00848ba81d70116019435288e1031249cc7048dbd0196490487a92a31c0d49069398e0d22ea022c0eb80651b7a032c38c87f1100a384c35e86070b8e384413f86231c01238604b835101d603cc07680f5255e0ae401280e90996388c15e8d7a831300841d986eb0d4a061c04b917503ae022c03286a301961c44411870503121af41db82b5057200cc24c8497099623848dac1851841347e01c809e91c30194065871110461c1435180a111be02c453c48df9af6359c6ba84710b9e45f21dbc6bd0042191432685eb0d4638246f185cf1a3d062604b808b0d4a384c15c8033042a125c6f091b5007a027c6c041878a96062496c854b076e382c0108186878f148c0ba43b7804206242a582e91c3e187473d4189831200842a58e7b22ea075c045835100ca499c70582e1076e0f1c72588df01961c4c38a882510261d943ad92db25a5237e0799240878f382c351839b0d7a238446f810901d10ede010854b1cf6499c70582e122ea075c0458065078e032c0798e1f23560edc72551f5881638da1e3c0210a9639ec9338e0b05c206241a886a30e2a204c3ad83c71c960f941a78dd925b637ca1e3c71710061e5c06a8e7b05c2075c1cd86bd078e0f9c8fa52678042152c73d917503ae022c96580f301da387c15e8d76831300842a5926725aa382c0c492d9a4a2392a96ace751cf60ba496a52678a9639d407a80211cf645d40eb808b06a2019493392cb1c160b8406587130e2a209440987650eb64b4c03892d91c964b6e8d58006a5b339d473d86a307361af447080e9020e4b563118e1ea5a70b841a886a31be64b4c72583e5069e3762969cdf304160b8492dc08b24b54b2e032809513fe0ae46f9820505ca48541e45267804213426ecc065226d06262a58187876e39ea010c08b00ca1a940108189030e025c26792c1093239ac70784231cb600fc2368dd91cfa1cac6be80ed25960b4c17c8df904160aa403e92290ecd3766045806501ea12e492782d305f6393c0ea92ac830f0624010808b00ca1a8c0c384cd1bb20b4c17c82f51bf2383c10592669bb34b540c3c1891cee022c03286a31cfa03d425b818701ce0b4c17c82fb05ea37e47278e0f041607546ec41878d46061c3094c45896e019420d8c449bdb0194622c47108c1061e0c48e771cfa036c735841b08e237b472781871c1e311496991e0a5a344dc92386ec988b1a8c23881891cee106c25b806525a2311296bc3f91c794b4673b84b701ea022c03287b510261c5406582d5257b46ac712418786a21a8c1f2834f07c239f407a808b00ca27fc15c8df9040a08546ee803d00fa1be441186dd002a061c9684ded831239ac238841b01b612dc07a808b00ca1a8c0ea818b1c1e0b7c065871510261ed4622d24708c1062e03289ff057237e410a82e306ae37720c4c18909a6062c17a82f905de0b4c07380d90a96075c010808b0d4a4af424a872b0936126420a8e59258a0194351860d0b8a37b46228df09bdb019426286e71bd94b1607980ed1ad537b603287b50eb6118423683cd1bd939660eb808b00ca4abc7048e0701da00e42628e58a57b0bd417c82d301ce01947058df3188b082c35192668313062c17d82d301ce03642a586a5031239247258e4d093210548d8418983160be417782d301ce03642a581d701161a943518189257a126420a842323aa311272cc46d255931160eb808b188a388c7338e5901e61314961c46d22f931160eb808b00ca03d425d91b1188a37c295ec0650d4639d46f980f50976082c6ecd1d50791062e35191650d46184c0c58dd90a96075c04583510d4612d42678e631c964b1473a83e5256603d41a781130a4a489c16a9241a356387a6ecc54b03ae1a8c309808b06a21a8c06d84b5099e392c73a8e0b07c203d44ff82b51be647241868e1e83171a8c8b2818a9b17025415c80251bb1062e965818905be152c0eb80210116019473a80f50976032c38887131046209437c87651cea03d46c541898a96075c04586a50312062c04b84cf004e12626ecc6ab012a0ad415c80e9042a4b0a6c5ce6308e2362c1544da38a4605c26c5c0651b15062e2a581d7011606249608da31c11062673a84bb11b2398a010c189031600846ec82fb2482393a6ecd2411c9e468c71e4021830a062404580650042376426992bd05a60bec6d387ab01da00e4903809aa5ab1334927528b804e03a26ecc02101161aa4352928b012e133c24a8499082a108c2598099257a0b4c17d8da71bb2392295ed2cb251700842a58e4b05f6468c71b40218a961a941cd92bd004a008401380df01c20ae494552d3a47a38f2968ce7d011612dc9688e0f245f0b7491752d19cfa12dc0458095056a47241868e24a483022c351839b1c1e02544ff82f525820ae46fc8e77040a08541718ddd007a4904967d1651cf9490603280f5096e032c38988250dc2490473552cd899e184a965c4cf249d4b1672582fb2589462e8c580caa5930bec30952c781f603a2962d23d1c6d4af62a5839b257a38249608e62a58703fc16852c1812a0bd415c80330d4a133c24c52bf8b8a0f2295ec39b0a9606140c4808b06a201942628da309a6042426692b91c164abc04b80ed007203a404e82d3240d368e262854b01160d4435486a511b2025c26784950932)))) (q (q (ReplayFast.packedGroup 6 0x1c4c38a882510261cec3da91c5248e37b28e2c1d50042022c008841b03260e6c0c451b5819647a40b251b18d464b228b9c6a32575201606587110e2a208c40986f90f6a201422f517186e20f9287ec6a51cbf025c24c4e5ba2e603a272cc2db05ca3792722d1ff1c0136c603882eb01d135ee6bd82bd1c19369e70982bd1b0135ae351927a8dd31a8c37448e185d6493a46fc60d11a7019495f40a183aa022c0504805800a01f23abc0650ead1e5e38a88130eb6384c04a89ff1bfe0ecc375835100ca4a6c17482070572096c012802f069e0d4c0b78db08dd30be430946e786a61c0220fc41f1cc6382425b92b91ccd107e25f84b91c164ae473a42e185b20b8c6f242ad80ca37c4704809505ea45c20c4ce0b25722362050c11306a6489a010c0210142062473582ad0dce061c72782e10dd24782170ce87083e0b84263808b00ca082c3abc5cf0791061e373808b03aa0e6c0c346e781da03d495b41879d0e0b8473584c700ca032c38888230e0a1b9c71286231cfa1cac0c346e78dce3a1c73584c705c20194065871510261ed43ad87570e2620943b2835105d629e473e87971bda171c13f8e848f2f0b848fe47579d0e0b8473584c706a2019432686451bf217ac10585cf04c6234c232834f06a6148c0ba8dac855b00840508e87031239ac26380970116383c4ff8df905ca173c3cb82ad1c9e07543ab47978142383c0c480f311c20ba471247578dce45f473546e78d4a39ac23684711cb643d473e418980420284743864d0c8a062407980ed1c4a35f48d58e4f057a383c1cd8e6b0dce178474285c718351b9e14a8e3c8c0f37e4743864d0c8a39ac2f583c18b9e306a15ec2e9057906260508e7703120f04727441f9bf248fc00343c18042028405d83510d460bb496b83e0855b0d4403286a3012a27fc1798df905720f941f082e5040a0d3c1f3825b0eae208c3b683052579062601080a11d0e130c045806503aa0b9c0658713104a1d940c49273055a383a0c4c02101423a1c261808b03aa019417380cb0e2620943b28df90312383c157c39b04160aba0c4c0a100423a1c261808b03aa019417380cb0312187471241898e22208c38280a101160ba415e81879a3e35f2050c021030e02841e08189083e03b407a92db1b4d107e0508021030e0f040c483b705c245d40eb808b00ca032c38888230e0a107c0038e190c46347c6d3441f804202840c383c103120edc1a882eb14f2186c72691cb1c7506260eb808b0736062417591b503120bac20f418980e2025c1a8818901d603cc07680f501d24ad426586bd1c46181c07a8351012e01c407580e90996399c0798e230b8e09fc74046078c9a19143518c1d04fe17820c4c2df0312107e87e917505be0194065871110461c14715841f0c52390c1418e8a883f347c95a4189a1fa0d4453c917500ca032c38b88030f2e1c4441187cd0df201c47388e83031211c41e5834f083e171413882131bc200f403e441f88e245f21e0c0a1030e008420f8607078203cc07680f51b4e0bb46b543c18042061c050841f0c0e025c35280e70932108c20a82d322ea075c045806501961c5440987b5249a00841db80651c9237ac1e08e448c0f025c35280e70932108c20a82d30c8a19342f582a722ea075c04580650d460ecc1cd82fd0c0e032c07680f5238a4ad435e8c1d0b9e4842303c6a323621c5440987b50c8a19342f5917500ca37fc7388e5f0dce11b42bf845e883f061c72c841f01e603b407a8da7235635aa20fc0a100423964303880522ea022c0eb83b705c20194065871510261d6c20f80bb1bd5201605d8e488c0f00848ba808b03ae028472c83b705c20194065871510261d6c38888230f9a061c1a88a7911be48f404581d705c201940658607100948f61a886a3031239241f083f91c69237e9338e668c0f181c91e480586a21a8c6f588df07c1181e38c87f1100a0b842e7860694f3025c3528a78a4cf0b841a880650d4637dc726820b0b9e0f941a78262a47b46ac7244e598042061c05081d701161a8c1cd8e5923631af46104e599cb203b407a92b49cb337fc10582df22ea0194729c0cb0e2620943b282a894f3132c0858a75a51612620c4c47103111b9e3518c1d0b963a2c14a8e42831315e426e40a1804202840c4927325b638120c4c02101420edc0c3809722ea075c04586a503121b9c07382d305e60ba424c8e491bd6386421185cf01e64b0c72246e78312008405083b7030e0d4435188e10dce1bac16d82e507c2379446fc3f91bd11b9e3528097057200cc24b849909960ad4322864d0bd645d40eb808b00ca032c38888230e0a347c46f84a1016229e43018c1b030a29d21dbc8071ca506260508187004245d40eb808b00ca384c6f18e0505ca0edc47086e703110ede0108e131bc60b947048187012e1a940738499082a108c8d88e5883131ca41a886a307ca0d3c8cf8d99247a380a050c187012e00848ba81d701160194352818901ce0b4c24c8423014249cc1758e091c0e380401f846d01e64ab2050c187012e1a940c480e7093200cc16983b705d20adc05091b581e603d46b5d2c50e56388a050c0210d4a061c04b8499084612548ba81d70116019435180cb0e22208c37c8dbd0d7a29e43958c2101160194065871110461c140c280a10c3a35aa53cc6a90d4612cc05891b50d46) (ReplayFast.packedGroup 6 0xf403e86f910461ec422f85230a4a05c46cd4e2981ce0d4435183e107ce0194065871510261d6c8c188cf86a21a8c07383e5069e036c8eb8de48f2f1a8c7008de305ae1e5a1abc4cf01ce036c238818b0116019471488cf0572085446c8deb1c32375416b835691b3134c0c580210116019417088d90f9b032c20d87cd0e2538a626780e70316022c03286a3123b4a5c470d28b0195233e073818b01161a8c7008e051bc60b643cbd24724cd062e01083510d4a062c03882eb0f2e12d48ff924f22ea39f4085891d01d11e5e95d91ab0f2e23840c582eb24e601c4010835117ce493c71491f3119e248a714ce4d021638a407448cf8d4a0e6c96b88cf2595248e35286a31c26381470686bd0216248c0744be79c124b547248be725af1a94351839b0d7a303a96ace7125a713347334797a3561e5a95fc0cb251e1c4a3cbc8e103160bac939802101160d4403292bf249e4a240658713104a1f0c96a92d3011601940c5927305d6238495f924f2512032c038802106a21a9435187970736303c46786bd259703a40858e82a57f23840c592730116019495f92c32512032c7278713104a1f0c47092cb2587133473e52bf91c2062c17592730042022c1a88065257e4a240658713104a1f0c96192d59c9a29e493f8e4aa587022c03280cb00421a9494a879780421a9435191d10f2d4afe35284cd1c9a4a5470648e191c24aee8d592ae91c346ac0c588e11c9e47ce939802117cf1a9495d48e191c24afc9618e4891c32f9c0c59273011601948f988e12512032c72792d38e2620943e192cb831649cc0c3c0210116383c0c3927f1ced47ce5f3818b24e6008404580650d4a4afc94480cb0e2620943e192c324fe392c04b91f2a5872f9c0c582eb24e601c4010818306a21a94351810701d2233c49186bd25054afe5f388e191c2062a5f3d1ab17cd49fe20d8486a483117c008841b02ce36a25f3cbe71c92062c939927f17ce00843528e7124824aee94a8e0ea4831a9435191d097cf062c5f381d524812f9e5f38e4f031649cc93f9289011601940658713104a1cec38888230df22f9c238802125760e6c95ec193000201f295dd2731c1d2f9e93f818b17ce490613d8e2e97cf11c401086a517ce134c920818aa4ff062c93980210d4a4abc93f92b79c924a5470452af83aa075c727527f8116019495780cb24fe4adc16f8e2ea56f062c939927f1c054abe267818b05d61a8c945d247242149fe13d818aa4231c5440987b50e26209439d8c451bda471472551ff89724a2a0c5d1ab0315479e8f380ca92430b7489b418b924200840c58d6b1d0335d47244e298d4a24726bac3b71bd61a94326864523fd062e0c589211c9a37ac01086a50c9a191426692111c91248601089211c5245d474384c71ae938a625a8d6a9243062c01083510d4a1a8c7148d6b1d0237e46fb8dff0d7a042c6078921124603a41cd927e9d03075404580651c5235ac37580cb00421a9432686450bd635d48fe92ae9c533a04375923b03aa022c03280cb0e2e200c3f680210d4a193432286a30bd638a495acdf91bfe1af491f8d0108b631e2714c1d501160194065871510261d6c07380db00421a9435192b50b9e3024680839b07861af47078e2904c54ad60ea808b00ca032c957c0210d4a4a543cb4e8181ce03840ea818b01160d4403286510c8a133c2668e751cfa37dc733841b05c6032c38a88130f6a4a8c8d3846108ce36ac23985231d020a541bd8174a5471a8c923529b8f664a3e41287c29b87025417480e8892b025c24a449980ca11c46e1418b83161264724528b897639aa24cc499031600846b58d74a4f7041c074526780ca032c38888230df201f400183c8a49b041c0fd4499831639240c5802100ca126491d523f8d7a163a91dc0211aeb1a943518e6b23a239c224cc1d5096a022c2678e631be20b8c06587110e26208c41287050eca1f0c24180052476382415e809f1ae9062e01086a50c9a19140c58d6b0bd6126491ecdeb23fa0eda24cc18b1ad61bac23884b90042022c0c1835100ca1a940ea80cb0e261c5438b88251026200c39d87b50fda370c2918107247a025c24c8027006203a41748171103148f638a88130f6a1c4c41287c30c8a19342f584b90042022c91e8ded247e120c90a4d679bc60af46b3523f804211c4352879717cf0e6c5f3523d8d4a1a8c20d845d1cee39ec35e8d009b87117c2328415083643f490a8e7a83170084352864d0c8a062c6f58dc324230edc8ffc5eb23fb173c67f4dc381ce12e4010808b0d46133c725841b1b8647a69238c449b871ecc3e6c8250f86120a3ddcd71057a38120c5c4710972022c1a8806503aa1eec37580cb0e22208c3e691e90a46062c6e18d978b2213720c5c08b03aa0194065871710061fb438988250e76039c06d8021030620648cc818b0572149410287571b2d47a638a88130f6a1c4c412873b0e22208c3e681d501aa11c425c802101160d44032845f0022063c0d284dd239716440fd47bb83aa039c07080db0972022c1a880650f76148c8e580cb05be0b8c6fc8de30a4a0ae46cb802f02e1370e06a80e10ca219140ba820108160dea3ddc4cf03aa11c425c808b00ca47a406582df05c606246f1841b057a117c6b387bb1b86347a8f4c0650e261c5441288130e761ed48e2845ea397133c07384b90d46)) (q (ReplayFast.packedGroup 6 0xf340c382d5031245941a7808b1bee0dc43748dab25a64b0c08981d31b9906261e6818705aa0d4435180c505f60f941a780810116019489b875f0fe21c6406581d7259d061e1e68081018a0bec91b83510d460f941a783e107ce0194706809513fe0ae46fb820505ae447a062c021030e03140c48e48818b0204957808b00ca0f340c580c524e6360c0658713104a1f0c38888230e0a00841e38e4d24fe392c3958d1f1ae10f1e0c392af011601941e6818b018a49cc6c18498830f03149398e031c1203149398e0509a2384c957808b00ca0f340c58d8301961c5c40187ed0e2620943e1873b00e200840c183510dd620640c383c7247d1bae939836719b9134604092af011601941e6818b018a49cc6c180cb0e2620943b2873b0d460be437584d11c9a133430b85c50bb639248c38e5089a3008404584d08dd70be493986a31c1a133430b85c50bb638248c38e1083131a9494a40c5831239240c48df103124abc0458065018a1bac1e680210d4a1a8c24191e31ce1120e065871110461db48f3834f17660c120c4c645018a19342f580210d4a48f401080c50c8a19342f592af0116019437580cb0e2e200c3f686a50d464ad406292af0dd6191432685eb00421a948fe802101020624045806501961c4c41287c30e22208c37c86a51b7a43d493f8e7a8313191432685eb0d4a37dc8fe8e82818b0204957818b01161a8c0c492d309064a5c38a80c51bd51c5604580650933032c38988250eca1cec01084d089070204957818925a64aac70441898312120c0c592970042022c03280cb0e26209439d8765093237ac268c39b2562064a24cc71510261d6c26680650d464992241c18b252e0f340408df71c9a082c0ea84d08313008404580650d4a126426692b922e638140ea80cb0f2e1c4c23688251c0e1cec3e190f5238a120c0c44499879a02046fb8e0d1c9a0b8c04a82f50572075410284d0879b062c1e680bb079a02040c592371c450f360c58e1d031638640ea808b00ca0f3471582e701961c4c41287c300421ec49398e010eae061a1e6c0810316388c26680210d4a4aac3944081a3fe0202156c39b06a62d82040c2ad010212641e644d181160194065871510261d6c010918304b60d3c5d944998c4639c21e6c18b01023872156c08106a21a8c15682fb07ca0f341b18e34879b062c70e83510d460bec1f2834f011601946f88e6b05ae075c8e480cb245a3822156c08100421a941569273256d0ab6957808109320f3404586a3055a37ac95582d7018a3812156c08b00ca020424c82d901961c4c412873b079a0084351860d055a0e6c0c9800f11a637c2156c6a301020f3430685c501160194065871510261d6c15643cd8116019435180e7255e37c472482e301961c54409875b248e37c403283cd055912660c58e1c818b082c46f408183160084352864d0c8a02040628007100e17ac31191fd1bc903169578081018a49cc010818b09a103160c58081018a008404580650dd6126406581d5076e188c70c44998dd611c438887151046204c37c87b50eb612643d88623233201bc291835100ca37fc8cc807d0006096c1a781748f63191432685eb0d4a1a8c70c8de51c5638941abc6bd0b9e3402040c0c50d464b2406286e9255e0314238818b01160d4403286a306ae4a5c06587110e261c54411882510261be439d87b50eb61ec41cd8deb24ce44dc03e80810b8a0d3c002861708be037c291816102ea367a1abc18b06ae233c17082d71bd5233e06284710116019435180cb0f2e4b0417a929d24211e5e04586a31bc6475493343578316386470092c111b103160c580c506ae001c9578021031603149398357000e13463cb928908e2022c03280cb0e221c4c41188250df21cec26887b10736188c1db47b18042022c03292bc8f2f1a94394d2751815134670086231c250d5e06280e706a21a8c1ab92af22e247821abc4cf018a49cc0738471031600841a880650d4a1914351864f06ae0f941a7836306e214cc268872905aa1e5c66d472988e2022c03280cb0e2a204c3da8729248238f43d892908f2f38942928d9a89a3383c7058d990836467c292872f24fa117a1abc4cf01ce062c04580650d46247426780c524e6039c0c5808b00ca1a8c7028e0105b22382062c47103160314268835703aa0edc3118e1900ca379446785cf0dd90d5e0c580c50176062c06284d106ae0a9c2388dcb0f2e37e26e5c2a70316134401087971bd64b5c6ff4797811601940658713104a1cec38888230df200840c1926700fa173c00083b72506064a3abce1925ae38aa268c6eb1cb2201a1abc6ab0316039c06d84d3018a1d5c15a82b9042a0b44019808b00ca032c38888230df20d5c26886a5092e12843118dbc8eaf391470943579bca373c71582070ead0316073847103160d4403286a306ae03140eb92af1bf238941f083e507ce0d3c3cb92d11c1d1e5e07380db0572081488f43578316022c1ab87971bf2389416b8e288f2f062c3cb82a71b96492416e8de49b971e5c1a886a301ce0d5c1f2834f099e022c03280cb0e2a204c3ad87b11bb237ca3d8c08b00ca032c38a88130f6a1a8c8f4479781ce1a8c1ab84cf01b611c40c5808b00ca1e5c15c802f042a38a48eb82d71be6372c01e807d0df2208c3d891e8a3af039c070818b06a2019470f8dcf0836) (q (ReplayFast.packedGroup 6 0x107e2d181fa86af03bc04581a5031e000404d43518e2e032a0c3c081030e062e38a86ab0d520b34257818b07362a7a15ec54b1541081635586510c8a1a9c1bd84130799062e35582cd0d4a383c2a58abe830f0b840ea808b004234e46aa8d3b1a7e01a407b84b70736082c7294081833e020401085828103191404080e51ad619342f58651031637cc73d921503c2061a0c5c6510c8a062c1c1808101ca35ac07180d706a202f4042829706ae0ad20c5c1e10101061e1c18da906a62f0a042c18b1c1d0206040802109a1020604282a7030e1eec15d8dd5008637ac034808124be0edc725808b012a0ba415c82051c92106c2e782bd1b3e044c00a86e1104a1ecc8d38e4e857b00846a28085012a0ba426c82b8830f194432282bd0706020432685eb0d46107c6f98da91cf648540c38e76883f021404a82e9056a020405e8645052e0af4328838306af0d5c38c87aa86af191432685eb0d4a0d5c6ff8df11bf237f42a585c7175d0d5e32786450a661a941ab8baf174639bc8cc8e7086af152c7438e6f17850af60408085012a0ba415c84d9017b191432685eb00421a943518d391abe353487d83571ab10206042809505d20ae415e80210d521944322864f017a12bc0408dc51b7e36ec6988db309b20e0c6ca853306a614945c64081810a1aa415e80bd095e025417482b900421a94322864f010235147258e4f1c9213642a58d9f0a66149464940818116020405e8085012a0ba415c82bd05760a9c8c2841f0e5613643ab8df31b52398c73a8d771cee0b8c1a981130a4a03c491347578c8a19441c1918501160af405e809505d20ae410282b505761d5c08987970a961eae18683cc8f2f39f47358ddd1afa106c02180f1013e005494687088eaf1aa425786a50d464acc5f78ca507862e3a26cc02f004a194432284d88e57008469c8d551a6a349c171804301e21c86903809e810b0214040d2af010236ea38cc54b25660d4c6fc45838e3235121e0ca25077628c21a8c351055902160cf8085078219443228383055a160c38cc2931c5d160e32786450a660e6c38c92b30b0637cc7318e7706a614945af47198d4a0f345b08c010816267c374c1611b39160e959854b1bf20d4c5b442ad8ca219141c180210d4a34e46978d4521f60ab21e0c6510c8a0e0c7028e0b1bc636641a98d990d4a19143278e090a66383c292854b174502162c180850782067a303c30b01d10f0606283c11c9639246ba854b1c9d0f06322864d0bd60e6c1a88df31cc60f0473d435187361a8c1a88c210d7a181a1a8c6450c9a17ac7388e870a960a5c1a844d98e3205ba1a8c6a507364b5c6048dff0b963a2a062c0210d4a35141cd90fb181502166b582ef0042193432286a3010a34c414b8728810b041c0108351018a3564042840b1c790d4608380211aa247d4042c085221503168c284b5020e160c06291db0a960d4441287130f661d643f580cb09b21c8429186e90b0d1ca62f3860e8e4301bc328864502ea1c66149837a89b3152c8c284b5017a01bc01086a50d4634e46a28d551a9a0e6c20d8c0f09b2161c291920f02e913662bd84d886a3152c25a87c306a249fc7244715809a44121a8c7650e760e6c1a842af8eca008469c82af1a89136626c845e8dd71c5c40187ed1c1e008469d8e0b1c26130c6da8e050d7a152c2c586e98b2202148834583804234ec1498e028317384c32686451c1217ac0c58582818b031416f82dd1bd503160628e0489a334c41498db88933152c71e43518552003c1058193253237ca0c8c8030e410086010819e8317384c2e78de2830f1af41a98bc6818b0b8c6f140bfa3661be205ec4cd1ad502060ec81dd1b5a35bc6e2402186a2020407580f301ea008405e92c51c46024405d82fb099a468c72d40bda356008604080f3004202f405f80c50eae3892062c021017a1a943268645030e03141db8e4904fe39442f085c719fd061e01080bd1d0203163528021252a02fe04080f3017e02f401092c5012238044ff87b11c3902fe1a88021010203cc07680f5017a02fc32686451b4e1eec062807124e60bac7078a7912462f9c13f8e110bc2171c2c140c5810203b46b380bd1b4e008405e864d0c8a17ac91d85cf0d4a33fa05fce231c9a3a0c6bd92d71cf902f604080f3018a13346b58e1d018a13346b5808101e60d4407592c501221a9401080f5030e38641cd88cd01d20be46f2872b1c3e030405e808b00ca106c05f8b61250e05d44cf816f0a4601dc086845f032647043d940bf86a203142668d6b010203d407981871c320e6c01086a501d64b1404888cd01d20be46f280bd017e022c03286510c8a0d3c1bd9137071606443af40c5810203d407680f30042388c7268d7b0736031413d8e3a818b0bbc352864d0c8a4a8c60485e7052a38ea040c18b010202ec04080c5096a46c2040c0c501021eac72740818102134473543c7834a07e2040c02103160f1c04084d107361ba415386ab0d4a1262374c0c50982398a0c8c7f103f21d040d2819089a302041e380c5098a393c06284c5097e062c010839b054e1aac3528e7709331cac1668aa08103020473380c50102131473e43cd97662f5a1e3c0c5078e45d474384c71cd50f1e06281891c1213147074189896a4aaa0c3ce231c020bd46c540c58316031405d86a3018a0bec040835107ca) (ReplayFast.packedGroup 6 0x96a1bcc3790c960e0220ec1dd0839002604780088fdb02248f8418b8112062a390c0890e410f2603483c88fd701a48f346ed80d61bb23f2c08f24fd028617180a08fc713048d347e1811249aa3ecc573224d0d5e07383568fa312e46f647cb8112347a03ec06500f901e6032807880ff019403f407b80ca01ea0c6c08b0319096e034825a813f022404f42ab811a0aaa0c7c08b031d064e045819288c701ac231446180d61182242c08f0909117e035845e88cf01ac233446580d6119212fc06904bd098e034826284c301a4130416780ce059a0b2c06702c9058e0338162813b022404e4487811e121a3e1c81b10211f0640d87e08f03206c3c04747904e1d1a00ac81300291d4e40987528f7f208c6e446dd90461b723d3c8230f811e963d387a48f1f1e9c3c7477b8f4e1dea3a6c7a70e991cde3d387368f771ff43fd47b58ffa1f8a3d8c7fd0fb11d2e3fe874a8f5b202440047ab90121efa31cc82b0c71108641584208f371e6c3f947a98f361f423aac7f10ea91e6640187ec8dc320943704751904a1eb2372c8250ea118e6406863888431ea421040158dca0052370c6e100291b7636e80148f2f01a449047958226019c8dd4793812a44d23b4c09522511d9632d912c8ebf016c8924491812e124205cc091017102de04880b68b7b19742de43498cc20d221a5c6610695124e04b8492892f025c24b427180e209c215cc09505710ace04a82b2856f025415b46cd8d461b32364c6a30d911b1e35186c68d971a8c36545598d4a15622adc6a50ab51576352855c8aaf1a942ab416f80de05ba0bac06f02e905de0378176816b024405a40b3812202ca0b9c06f02e505c603781708b8719742e145bf8cba16fa2e0c65d0b81148632f8520868f19841a3434d8cc20d321a2c66106891a8632d86a0833b024c0ce419b8126066a0d0c0930341157e352855e8903120415a475b80a644123abc07121ad1cfe0108d588e7700846aa473980423542396c0211a991cae0108d488e53008469f4719804234e238bc0211a5d1c4e0108d2a8e230084698470d8042351237ec0211ab91bae0f086e380de467231ec4a509cd160e37e88130ee20c122bec0f32431136603781e102dd13461d582c88933103c35c4483a3de1d9220ec41d244e059c2c0872d078a0f2a20ec57f0afa1b8c1e543cd8b4607f21e2c7f10f310b86171806903aa0f141709136876f1abc35b841285c31d6c4098794857b1e6c3e542b5a3560202102c8230e71062e16b80ef0e1a44da04dc08901de010c04d40c5802a23543af40818102060c0cf40bd8042350a040c021010202f469882811b7102f60408021017a020493986ab018a062c102828104ee0b2471b839b0d4a0af471e420583160e6c062808124e600840d1820504ea350a102c6ab0d4a13420d1c02121f5062e0409273004234ec1408e02818b020413e80c4830f078407440c5804209ec6a140bd9a8a0a0471740818102067a042c09521d9020604080851c9602f4727854b1c5e00846a2863d0c9a0a3406280cb0b824ae435586a505922b5a065c05321ed03167268e190042351431481a2817b00846a280bd053238ba05ec3b71c3218847284085830e020401080851aa2107473d80bd1c3d021604281870102008406580c50316356415a82991c79031671284830a96031410240cb85c2075404580210ca219146af8dff1d0e01b4080806922ea152c10283cd051a0d3c1c18de103c2442c1038201034a096c2c8875f0fe21d043f7818f0b0e04346d14085830e020401086ab0d4e104c0428d511c3e39ec14c80bd8c4239e2042c6a701021aac2098187010a032c06280bd0532062c15ac6211d090aa6077918283171a94351854b23a1032e06283e705c2075404580211abe37fc743806922ea032c6c0804d0042357c8bf90f71d05032e07782b4818b02540108d3f02020a34062801d009a385c15b40c58042440c69f40858d4e020435584130042021469c8de30316464c2c140858102061c24c84c30196061c0408085018a464c0c540cb80d20204241818705c2075404580210552160c6b48d3b01de040437580ca8933008435586a51abe4a0c743828d0a961342241c4d91c010ad66ff806923050976034825c855f025435591b90569062606587e50fd9061e010818705ea0abc0c483571aa2107614c8e36855f061c17a86a3247106263558081030e025417a82b50572085416880fb004a0b840ea808b031203a4266918506ae0abc20e82990932081220ec2f500421a8c69c90fb23b2491c24142af804234fc1578e2486af193432286a30e510abe2a582990409061e3518187055b039420e42a98102160c35582cd0ca219141c186a51bc6383c6cc854b06a62a420c3c08105c2075404581871be6382c034820b07360aa401087151aa10aa67058e1f0d561a9435182cd1aee03bc55082a915521d9441287130196160473b41878102061c1ab858323260204170808b004234e415690fb00d2082c15788250eb21e4c388920f07991c46037839b03aa022c1f383c5069e05bc08681930e7e200c3b482a88b070e6c04086ab059a2a9226cc39b0d4a00843558d3f1c4a152c102828d09a30b24550435782120b840ea80211a7638046f18e0f00da01a4260854b231e04240458d6901de032c388871310462094382873b06ae))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec0aa4a1b8aca122c6cf49819be21a524acc9811436256409b8a54943704c409c89d09303260450d8133165149d60378171005203a2935c6810d8d499e333868ea4cb13dc8dcc68b0cb1446636c91188c5f18bc31891b8a4bf1a141e891a6a4bb13fc299524f872e48e2924c32702820d2a923c3af01620b32920c3bb07d948fe02c80b8a47b3b8c815846d205948ee33d92398dae1a82916d22d111d48de0488095049a0b3a916c091012a0c3490cc23f0595485611f834ca423025c907c0912211481e099915ea3ff0e941a251fd85ba1efa8fac1611fc1465606d80cd012e02448ca51f38ae612ba8f8c56123ad47be40b877504a947a609b91e7a4aa0cca8f1c2430595478618c81310665476e1e183dea3b3205c3ba9260a3af025c049855aa3ab13c428751af812e024c2b191aea3a319dc8a451c98ef21ec48af51c58cbe1ae28ddc4f1026e46e628791b586661dec3ed51b18122025416651af89f215728d5c091012a0b3a8d3c6d30d95467e2ea8658a32f0eac8cb4db3897e36ca8cec4ff0abd466618682cca32f08fc16746f58cd61bd28a1d143105d1bd61ad86930dea208270ec6611c39465627484aea327025c04984ff0ab91f0e3e1882ea31f016405b518b8c5a18cc29442238442088c32c4e519ca20ebc05a46dd80d2081c36e51858986106c2e78466a2ff124c72f91758aca396a8b9c08f09821efa8aac2e303ba4802114c207045144de33686c0a26b041c896c1e301d144a682c9073224f078c17683ff07b5117608981d300ce49dc90092270dc248ac22e8262a1b70fb43cf87a10eea1d8c86d512580a2440a414c8291029201e0f1880704011e1e6f890de8a9f1e1c2a7511f821203ec7a54dab897211c46d58464890f152c243510b80b605426e0c09d1b82473a87dc6d50d7143d60e981130319206640c8708a1db019c8da50d780be00d2865c6d10d8d43062d790bf8d1219627b2c311074e02a4166448385aa0c1424191ce85570b5410482aa9da7131c2e384609d97079409081769d170c8c1d683469d0b079c17983da9d0714d42244e81a27a1e8273dc1c50d7139e687186be9cef498c73ac5951ce31eec4184e6f847e0d12735c6d70d71399e2b486b89cc719943ea4e5b89fe15620aac11b0335053e0aa801b029d39663a387f69ca71a9435c445181620b42223c447003e1142728c0ff016d393e02c84a108461122726c6550b81392e2bc85949c9313e42904e4587720e8271bc24d069538d621f85209c571a2c2994e298d160df2712c57b0b29388e1d282470699387e18c83bb06b538761d286b89c330c8c1a44e17874a0d1a709c43f0b8138463c5913d04a9383e3eb878a9c1b1fdc2c94e0b8b5a00d22a8c5790aa13826045808f1b9a13c4703d1550fcd381617983e09c0737f41994e01828a14826ffc5ad0b5600d26fec6310d2537e6286842f0966134c2cc4df789f2155a6f9c65d0d7137c667883ec9bdb07cc0f680e89bd7051c1a54de585f618426f1c1390361378691187449bbb0c6c1d14dd9861a104a0d7c08b011206ba6eac7630d25373e26786109b9b13c42a94dcb85e649726e4c0690f7247ec8c49201001609726e2c091258d36fe35b84aa9b7b016405a4dbb892a397c21190fe8f67484c3d94db581ea03b40798f649b67106c2398dad88c236ae05f807c9b5336a476581dd1da536a60ec81db1e31369e03385250fc644540b3404d809a02d26d1c12109b1367e27f85569b3b0794090819a9b37035406986129b33049c0cd4d9583b20d4c0b14d8b8b72112a6c1c11b03be06d40cd4d8181e2011404f4d7d8336469409485569af707140e1891c9aef022c03482e303aa462a6bacd5f22ee070402a82c5058607f45f7865f0b3d35c62ce891c9adf078c1004d6b838e1ae26b4cd690976131485f4d69a19612e48604d678b6619626afc4090816041c8bb81c100aa0b0c05a8bef0ade197c69c4d5d8392071c48e4d598ae21ae26aac2ed0629354634286c69a9b49f422f4d49811a0b7c8d74d45875a0d126a1c56b095534fe2d184e29a770d4c08787972336058a69cc41108121ae269ac207253e465412d4d318c8e1a82697c323068934ae37c84bb0f7d349e03781e901d1101620286b89a3f1a0c680c6d10d9533fe177831487f30fe41ed4cdd861a480a0c3c06f030d329607181f8981f039c2724c098ade1ae23b3c20905561d9c1164bef829a055408e834497cf105c22f4bd7901a11321bac37506da19625d9c31b07392ebe19887750f3e0faa3f8c0fb0fe10b1e16386b8894f03fc0e684a701690ff61fe86b8971b00cc2254abf8a4a059a53cc2fb0c29237e46f83da944b0d3c91349ff869e0f6a4cfd10f04a5248e914807c9243198432d8398923b169435c48e187ba0f6c34188df85f61b1a46cc41708c123560f486e291a7078c0fc48cf80ae03ec16388cd838e02ca415c02f02460d1c12948278f2e466c3ca48258b721132411c3e707b5206e91492a0903348a403c4813a32e01e2408c7a507d9203621384250cb120260eb87be900f0f6c1ee82fb10071b44400c6830d8d1d9e3a987668ffb1eec2c947fb85ae1fb607780430fd91fce08484e48fdf1fbc0b8476d81de0b5c021820704b61d648e392130eda027418281a507ce442a3f8c59f09d11fbe345837a893312641004381a456) (ReplayFast.packedGroup 6 0x1714147825d040e3e0a7bfc5b91f0600f4103822f04b60cbc1a7835307320fec7d14d8b8a9201b475b847b1f6e3e4434f806f1ef2076c25d80f50e5a072c06e80cf00c63dfc900871b24561e6c2c385230a8615142b485150b4a15646c590eb262f101c0dc81f89b1701b475b847b1f6e01bc7bc80711f12009c00b88571b1605847c18fb1840e096a7bfc0cf002e0224047808b1e8e3ec47bf81b7094202d27c8c0711f120b5c14a8f90a62b0384044808f1e8e1dac7d853138c06174a379c6f30d294c46037930f8ca6191c299530da34601b43968027002e147c2249305a60a169493b530b8c060eec89b53059ba61a7493b51a3a3464bf607080cf2549468e03691a30a3e4ade75892099f3211c47cd51a380da02f490492b71f363c2c23991a321294ade904806d017a11c496791a31d61482603680bd1f323c1c844847b211a468e0138017089249dc2d2869b0a8d403e379850c9f77037406781c503f5000607982d70f7e43b437c800100f13d7607080df004e43f48d180809e63399423b8e549deb082c1e44ea185ba482240cc0f300e2403c7ae803d10321f2a373c1d90dcd20a6414879c867f008c00b833f0386052a6abc56b08911c860cd8ed888b30b5c1038721013e1164384922b04b922de335921d2295072e01380170cbe19742264117822e22dc0368027002e4c1497e859b0b421cfc7868f2703963cc42358fbb1e41072e03681cb052a3c020e5c06d0e7e355c0118017256e038406784e70d3e01b40388eeb0e7e355c06f80630046005c01292771e421ae419f814b073206941d781cb069e3a84159804503163bd293bc51f24ed4bf69828117116e01b4013801726161cfc796846925fa3c8239cc023002e198432f81508903120439c530ba60a01b47935305822e4c1423b846d0b46430a982c117260a22da984d23920fd495692a8254a60b00840138017260a11c42d293071f77147c7dd53078b4642ea982c027002e42dc97ec51f0892169493b4fbba4ee11227dac33f0d71249e147901e822f045c4934fa5902e1dd48a548b79f6a4bf408b8fbb252a11c406e80cf00e201bc7bd8f9b1f1608041fd838b1f4a0d4c45b4fbba5fa11c47dd5303804e005c980c5f908993eee2d18fbaa5ff038406784e6a5fb01b475e420f80da01c475582d7052a3aba106c20f041a18e297cc4e91d75045e2c88116a56f1ae470e83a9029545ae2358f1e9ee721ac349916b0d2a198c43385ed256d045e7b980e1019e13a408b52f58b5216f2976c07100da374c77252778046005c0a885cd829a056633092b4822f01b426b8f2c822b0b5c03192770e624a2c37091890ba2173408a811704b618e40ac88150d1e21aa7b9c4d725da4bd497c92fd1ee611b44298dd325fd3dc606e80cf00e240fc96881fb08163dc297fc0e101ba033c03884e9207e0a5496881fb1ee3070483283e7034a1fec7b84f7381c20374067807109d2410c14a92d103f6070483383e7034a1fec7b952fda5da4be426b92fd08da0a3c07080cf09d2408297ed2f510a6374c26b80e1019e4bf4976828f25f14bf6274901ea5f70b8c37352f9a5ea135c97c92fb08f2214c07080cf1ba613a485a52fb81c2033c27490c4a5f3135c07080cf08da11cc97c84e921794be697a88531ba54bde2748fbc8bd31dd419a45e58bd2191c2f252f589ae4a547dd52f3851e3e12978c2951f254bbe01c9180a5db135c07080cf25da13a47cd52ed89ae214c2a3851f25d14bae975847908da4232975d07b08e6420a974d29525cf4224972c46d20fd2096013801710494b8e0068466a5c3206404e46318c6e18c42945009a13e02848044e3589ee15bc71a52df8cca1afa96ec0b109654b6e103928a91fb23e422d88fca3df47bc34a483b80da0224047883b1d32128478452d9906a43b296bd2391e0d4b5626b88b6a5a71bbc12a485390a64b4606e80cf04014b3e0368f0708de3c3a94bc06d1d7e11bc75b4dad8026000c6d648b180de01b476a846f1d9d1d9633c876490a74a5c45888529d6b11dc7f54853a59e214a492c06d1e0923be477847108ee3eaa477c06d1d6e11a475a48b1916217f449292970bfa135c477415982ba05648d6523988e211dc83d48b191623f8633f838d247122c64588397252e01b484588eb88e211bc79848b1916223ac03783971fc123ae0b088eb0cfa493a967c4d710c13ab694f86f904b21efa5d7c319175d3a9e1d98382914701bc0368ea500e23aac06f80dd004600941f383a707520fcc159819b1d663ab4753835305c121f645192b510f94b2e0bc8fdea52f037406792c5252d4b2606e80cf258f08041d481faa58b0e5c1004e799e1a3f840bc8f9c8feb39e43fa52c38c2617a23fec7fd10614af61f592bb8f4a20ca95cd13d0ff14ade94e8864a56b0eb487752b3908e498442552b18ace1ae2955c86710a6116c42e52a3849a39367268344a53b01c494cc5a90bcd4a5e849929581c2033c2745291826e457a946c6ff0f6e11c422f800500f54a2e16b83c88ddb1bb412e5289a2a20fb2943c20724b70b9412e492389ba248c3e7517181ca03541004dc185ee45c23b5c4a108461242385c6850d9106361cd870b031a00040078dc08e171d048e9876b0e16496c001809ca507152c0c94dc185aa370293fc1d30226059a6cfc42b0cb1295616e82628377)) (q (ReplayFast.packedGroup 6 0x1694413869f0d3214ec7948499089a4a742f88866904f01c40368ee700de3b3c7838d4b0e5a037c06e80cf004a1ae420381f9075a0ebc0dc839905663b641a788271de520fe2d1833e907b16ec3fdc6530a410cfe0368f070a46037406792c50a89000607080cf067e13a400047398a8e151408bc56f022b13dc29040018002045403681171e0e3c142348f0a822f04540008117093301b41a08f1d1e4a11d4794434189b63c8c2348f2e822f045c037800100da045424c80dd067e033c10083fb1b5207ec0e081a508160f9c038869f051e0d0426285110de61034976871388d23ba2379ce9f08d23a6a288cefb08d23bfa206c08900c60b5c154434180e201b47738efd1d3a1fec76f433f8002045408b806d0de60d04288840d0e5a0cfc75b440d8b4610342888341067e1262379c001022a01b47838f0508d2168c785458d80e21a1c2f345118046005c2cd85690ada053424c44f380de01b476684691da1136e237916a893301b44778eba881b038406e806f00da009c011864f0c8a1a9438b90fd226214cc29281a312110d060368023002e198432f81511a51000600085a3252a00061a0847908ee000408a806f21123ecc79890c50d3e0a3c20684990a8e151428b93110a66170434385fe8933008419fc33f1239103601180170a3a05342b68546880b1be403c43418002008408a811720f63eac72a92fd06820cfc6b84341a16a11ec85c869f097603d42a2852300e240f40378feb01ba033c10081fb07f606d4804420f8b5216ea000c11508e2101400085a325cd0006202820f00ee11cc238846d022e131408a807100de10347f6903f1f5a42f40ed85250d3e0d0441e828f052a0002206c5a3080b11c42368021022a4ba4206873901ba033c19f8fbb0931083e107847308e211b408b811501c2033c26d840525ce13a429284c509e5103694a8fac880b045c08a846d08e211cc10784db0a4a131407080cf09e613a47d6811508da11c423980e1019e045c262820f09b6149427984e9217a21749888021081a1012279c85d03b6164429c853510d6216434a88170dbe144427984f102ca161c3cd872e881b1ce4988807100de1a1c29985e70a2e1a7c20686f310d5136e07080cf00de3f6c7f68f771fde1a7c43584e90d2a15ac2d088170eea136c42382551095136e6d080211f691036011801702a2150c42c833726221a1c28884ed0cb1083e238846d022a045c07080cf00de1034107885d0a4a136a107c11508da11c407080cf00de083c26dc4e71fd9083e03b840d041e136c34f847108da045c262811500e2076c292883d051e0a5497f903f0003407c83282070001136e238811501c2033c27392e6881b11c42368115081a038406784e71f591036107847108da045497f907f06823dc449344058d3e17fc14785c0868311c4236811500e240fc83f85230046005c29a814d02a20d0480f8207022e11c4236811500de3fb40ed907f0d3e01c481f84c5036a070414a900b1b6a4194045800180021154945420f88e611c4236811501c2033c27390bc822b045c07080cf004e005c8d18d8b022a112428f820f080a11c423992051f7910160368027002e112428f87130a36112c0e580e1019e01c40378ea51d564a5c75f85251d76172c2728e830a76168448886b9253a16a445186890b7a091c1cc420f804e005c08a84490a3e045c6c580e1019e01bc107840508e2139c12b8f7a880b083c00b8027022a01b4224851f1b16045c0378ea504af149447c420f802e009c08a844b0b72468c34f806d0892147c389851b0a2a362c0e5811701c2037c067806f0a6a14cc27286870d161a0c1078399080a185412b8ebb1d5e188c7604257898a01c403784711ef63e2c7c28f931f7e076c10380f305ae173c41f83c8841f01bc0138017022a112428a85330c96147c29a844b0b724b241a54115a34601bc0138023002e045428f844d02a20d0410785bd0d3e150c12b864f0c8a14ca12bd1a3260a0452107c51f0c9a4c4493b869d0a8504566c5820f022a095c20684730b463ef2206c06d0819095e107811500da095c206c5a31d75095e8d1869f022e362c107811504ae14940ed84c500e20a5420684db094a12847c58f931f72023c20d800089b7168c7a5440d84ae076c14a85a31d523e4a12bc06f0b463dea08ac20f1b16045c03781150a4a4a547bd4115841e045c6c584c5234601c403784db08e6163434f92951ef63e2c0ed840d1e9612847dc841b052a3e4c047800185ae03cc23980630002480403a91fb022a119c0078257244d103694a8ea925e1101620684049d5303b401c80711f16018c22c92f28b1b038406792f689b701b407080cf25f1083e08b8d8b098a468c037806d08e211bc7528ebf0a4a3e0c21f820f0b224432107c06d0b1a16e475484db041d1636044808f1d1a128475c420f80da01c47558207041e01bc75281db00c61c6c3cd858d07921aec07080df00da171430186151d813e0e6c58471234611bc0368ebf041e1a7c08b806f1d4a14940ed80711d56131426d85ff0b8a0a3c6e48ea908ce081c00683c89b17468c0e5811701ba033c036872d25fa4c347d98eb708f63edc6c5859104024434964840f1eff146c35c4d8b80da3adc23d8fb71f221a7c0378f7903b612ec07a80711f12018c6c5931524021d4c9158f7f0bfe) (q (ReplayFast.packedGroup 6 0x1b40b1800102f23b8c6a080bd01ba033c03780410092011c74c8f051dba135446782030d723c2c2d282010453100c1bc8f0306a64b520b1c115000201bc03681631d92043c97e8f0b09724b3c23e81db0a4a18f477c8229078e1b9c0368163000201bc764810f25fa3c2c08a84691e0a11f429282c50e4e1c7c90992cf00e23b8c0318723104a3b7410386e108363c242508e9901e2027a391c06d00de3b2408780dd019e142c09d81a503f61c8629a885c878f01b40b1800100de3b2408792fd1e16045425c84691e0a11f40ed85250c7a3be416287270e3e4b3c6a080bd01ba033c01380170892112c285851b0b7234e476e8047078e04ea373c16300da045497e8f0b08d220ec782463d80da01bc76480711dc60b5c07b92d888fb058c0368f0c858b058c0368115000201bc764810f067e3c32114c04705163b72101c0e1019e18f20b1c11501c2033c238847302c603b410192eb212a18f47b6420382c603cc076811508e211b403680bd0406416c82b82291ec5080e07080cf254a045423892e702c603b47b584d5000201bc7ef810f00e240c471c803b00da02f406f80cf0516405c103847d1a720c5405882c5123a080a23ec47d0e461d5411644d5804e005c254872082c7000401d8079022a11cc23880010076038406786fb2426058c97590950b461394252809f1ed9058e37d816325fa1354000811508e201bc7ef810f0e3e484c01d80dd004e008c00b8769089211f42858f6b027620fc0d286e68ed3037401184a11ed602740d281a70dcf066c80244d580020454238806f1fbe043c03890310df61c7c37c803b00c6009c00b9091011e106c36e88a3202e413c41285b90a16146c225813b034a23bc25744058a4a217219fc1db0a4a05920b1c11508e211b483f85a3022a11b4238929520fd0456000806f022a3f7419f817900764bf484480f5080a045419f800100de3f740bc810f25fa422407a908b03b612ec26a83b30e4a058c1a7912900e240b40368063004a0bfc16b87bf011a02248268f6905360afc3b444d580de3f74038902d00c60de483982e306a620e48f2447d819e009c00b80b50892069448442298396038406780170fe212947284115822a072c000833f1a5200ec036872d00de4bf4373869f051e11f40bc80771fe63f547e388191fce08a47a9884709aa06dc0888fc4845301bc03881791f9a00ec03180890ed604c41148ff50ea612ec8aa476b840e0b5c3f6809d07ce1c243a9922b0452096c197834f0731135603780711f9a0b5c036872d03964bf47f98063108e06dc3b58fc523a6022c0ea84d506a1211e06e80cf002e07e40fd80b30b3a44623b5c06f00e23f3416b806d0e5a038403181a5036e3f1404581d5031e15243b58ff1096e460c1f38d56903301bc0388fcd00da1cb41478fc7040e0b5c0e580dd019e0fec42781f9069e069412d8759242602746ab8f5288fb0cfc0008d29022a4bf4373869f007601bc23e80f500f21be43928819108e3f540878d9520c2213c1a7906910af076c0b14819a5fa1b9c1478d29007601c40378fcd204e043c03780711f9a03d441a806300f21be439289ff20720b640ec87bf096e215c40c84a1208127fe03780711f9a213c1a7816303b64112423c0f510d600ec16b857d0df21bec39291c70dca0a3c423834f109e27fc103822c93ff01bc7e3901b021e3652427c0df01ba21261fd83da908f01bc4248d3504b60e2c1c38fc7001e213c4238d9521b511f6000833f022a4bf4373869f10d617b42178d2900e2410c833847d05ae03cc3d5881d051e1a3c810866b1a691b9e69480df01ba01c46ae8179106a1b9c1fd8d2b08f6410c83390c305ae03cc0ed89ff0e0134ae0bc807100c6411c862906b218e0b5c07a857d03b634aa373cd5d00e2395482390c520d642ac16b80f50dcd3956038847b2086419c85382d701e61b9a6aec06f1fe611ec7fb4115867e045497e8da8822b000409680dd019e1a7c6ae910d03f615142b881149abb0cfc00092fd1aba05e4798806d0e5a0374067859d1b6b169435c840703f20ebc4214d5d80de3ad47f94d299aba0a546944da99b5211dc23c90c49b5342d423d90b89b170a1c2de4d5d852a102c968859d081601b439680dd019e01bc96881f90b46169435c83af1b1611ec6ae8ff29b1701bc7fb8d5d82f2210a6abc0dd019e4b446ae81f89a53072c73684791ca9249e0ec92fa9213142c09d47218a36112219fc06d00023c1c19f872091df033c00b82bf0165228e046820b0dc11c86036806f1d9e043c6a5872d01c2033c39088a325a24b2420788ef1e4a43bc27248efa5a201b40378ecf07f63c540ec80711dce102c77e82d706a61c8407b84d5244e02840448ed9036e3a72451c06d0b4601bc7678f2703b6228a390c07100da3b9c0378ecf01ba033c01181f903f63c9c20583fb0b463bf478a8f2501ee12ec0508720907f01040d3813a904f009c00b85691aad0cfe036883f1e4a0cfc0378ecf1e0e352c396882702c2057c2ce85a51e4e12ec35c807100da3b9c06f80dd019e018c012840703f2071c1d78e9d05660224078922f1de5228e0368f251e4e12ec2d2859d00e23b9c6a5872d01be03740678063004a1ae420381f9034a071c1d78e9d0566022402080f1013a3bcc425d1fd0e09209e036883f067e3c1c01380170b3a) (ReplayFast.packedGroup 6 0x95a1c0c163022a0834236847108e6018c97e90bd0d3e00040bc86f6868315bc29042578b2200041068179022a11cc236810f098a149419f885d0e421cbc29c88590f3621ac1e38586841b018c0008163022a21a410685a3000204540b1806310d208341a0806f04ae190431d853284af01b408a80630002058c434820d08aa16742d2810f0682148c12b8f5d0701115679084691e590e0626281db08fa126406e80cf00da1ae414a84070a2207e46ab82d7075a1bcc1cc808901de28921a0c2571eba01b42a1865f0ad2168c1c0846906823c82202c1b701690e060368f2d0683149447c85a50d7243fc2038d56841b095c106854484af01b434f92fd0681083609680dd019e08342a384f70a4215c40fd420d9eba0384067806d0cb61a7c34e85370682134c27293110b1a1152031c20d02c6018c34f8257022a000497e828f070205e498186f702f220d401d810f00e21c8422985252092408c36e86f90afa0a54836438182c63d7403192fd041a1a7c2f68257085e04540368027002e11fc3d5881d07023cb429284050a6a4c02202c69512290e060e5869f080908360b18f5d00c61a7c0e5820d070210162a3845925923dfa1c0c257085e018c2f6800102f211fc3d5881d00e2058c97e806d1dd21a7c08a8f2d0a4a0e0429a8911122a174434743818b4a209c12b842f00c617b4000817908fe1eac40e807102c6072c97e806d1dd21a7c08a80dd019e009c00b8449080a1ae42e884070d1e07e448283ad026e22aa106c1631eba072c031869f0bda095c06e80cf10d6219c333868f103e1eec10688271b690cf6278850c841b1664430406384ae058c08a800100c605e41c0845d041a0cf4038806d25fa3ba42e585f512790cf619e85a508b10cf60bc845d041a146c7ae81cb004e005c35c8527089616a494e85bd0d120cf420383988a4f072c0bc845d0a363d7435c85270a6a4b22293c1cb02f2117428d8f5d0d72083428a854501c20374067802725fa101c0fc8d57037244242ac8e5e88bb3d740e58027002e1134224845d08aa16a494e858d0d32150a22ec69d0b4a151a22ac07100da0e0420285cb25fa3ba2202c901026e04cc43e420d8d3214ec29b88530a4a0834486438180da4bf4797420d81c2033c038806d087e4a7427289111e5e172c7744063822a018c106853b0a6e1014429420d82c6018c34c8257085e04540378027002e113442c929d255614e4430853309da143436f87f70b31018e41a8257085e00040878115004e005c4358381089a150c42c85270d26205c40e88150dbe1eac22e886d0dce4a7443384550be611fc01d806303b6076441440638a46018c0b287270dc24bf4038806f2096083427685328dcf21ac01380170702113429381cb0a8e209c34988170eea191432385bd0dce24721c0c25707021bde4308f730452207a373c22702c60cf495945278cc6199c94e886688bb01bc341853309da14321c0c381087e21921c0c11500e2009c00b844908963a0c29d8721255621ac29285270bca4a74300868110da1bdc35f425782c6095c0e580dd019e009c00b8f5d03f64b2422c83811efe11221c0cf5d039643ba12bc257022a11bc23881cb02c6000403688271eba169422e83811d4511760e5828f0d3e3d7425c80dd019e01c403686b9052a101c0fc8d57075e0eb40dc8e951d263a5c1cc8e91008e081c07b82d7069e20dc22e4381908e07d46ab4257822a00040b186e707021d5429a8027002e1da422582570bf223f212bc06d04ae23aa3b4c09909a644223aac51b03963d743aa43818702009c07090fd000204540b186e70a36072c3aad2c90e471ae422cc40f25a10e06000811502c61b9c078804108e2072c08780e100da009c29d838111d614943b484928703000408a81630dce14ec01380e121fa145428d80f1008211c40e5810f01ba033c038806d00c60a3c2d2845921d61da420382950a4a07e47808eeb1dc20ebc1c0884288b3009c07090fd0396037406784910ab24c5c35c4381840e0b5c04f84590e1205741c046e781e2010404c84710396043c0708027002e112437390fd093e1c8c3aa869f0a86148c3b4c02701c243f406e80cf00da1694875840703f206940dc92b5013a0e64384834f23d649fc0b381db1db51d560e58471004e038404c86e721fa005c224849f0e4603c4044846f0972037c06e80cf00e201b403180251dda169487588eb080e076c0fc81a5075e0274159870523fa3bda391c5470d3a4b2435c46e7804e005c22484d301ba033c37391090e2715cc0fd46e7804e005c25784488c7b0a546c544d5869e3a1223ec07100da1c4c772440d8cba44621e3c69509e2403a162c5090cb108a63dd85988407192432b838282c700040b1806d022a01bc1018ec908e24bf496542038002058c0bc820300da0454492846925fa3c2a101c20300da058c00081791a8202f408a80dd019e4bf478584b904524b440fc88270b4a3c340ed883b0d720694038806d1dc6037c0318025038e0ebc74c82b301e202744258ef0845301b40b1800102f24bf47858027002e0f1c16284490a3608a21e3c3e700da058c0008179017a350497e8f0b022a12e40388ee3104e07d4786884703b63a6469c840d1df10b1606e80cf03f615cc114c07100da058c00081791dc6350405e806f259208a435c420380e2)))) (q (q (ReplayFast.packedGroup 6 0x41ae8338610a0d3014c14f50678cba16a485f506588761702434c573015a21a2830c573003e02b42218e94a093397c257504782123dda822c17106f1410e2d682370b8141062678edaa07f179c2f0826d0c2540f62fa8b18a073033406b8200a04f024c04881cea04716b41124e51892a39442995021839e03ec1004e959d2a12c280fc42d0069406e21f84230925403e33291e6a01709d43504ddd8aee377486a50098af61ff496f4ff7a57a1b027fac57b07013fce2fd86a09fe317ec91d4d8b89e2362a7f6c68108b13fae2fe87649fcf108c24b4fdb8af231fa76dc6cf1db53f5e2fa8c809fab3a5c19a4fcf82de14ca7e6ca9723c225ba7e4c3bb24c53f1e0988d149f8b1a247dfc5b10cb13eee02a80fd01653ed62b78fb49f73440c1524fb5815a11042594fad8b5a08dc2de4fab8d0e19627d2c45b02c23f727d0c56309f23e4602f8f8980b614827c1d12f0f392ebe1dd8bae9eff0bfc1f84f778ae645b27b9c1370a1d3dc602f844c9ebb04dc69a4f5595362b4c0b089729ea703ec0594f018266262277fc63b0c7e178277ec5251e993bee8da85128be715ec35f45d388b617cc2e94ef788b6174e349881d0f5a174a705c5c30b7a110c7054ef38d120dfa764c5a90d123b22776c13712a53ae675c90de9dd702640d94ee9a36a4a42772c18303593b863ed873702f53b7e1c786a09db719e43634d9f86320cc2214c4291b3d3b6626780e89da304e469a4ecf80ae02d2766c2ff05913b2613785e69a6b18bc69a4d1587763452763c42b0b653b1634385e0902320444194ec384860b2275cc31924dd3ade6f086e69d6b1a8c34186589d5f132c2744eab84aa0ccc18c8b649d530c34751d103053d24061d389009d3f1a5440b877504aa0ccc18c8b688bd317a43494e9d827e00d274dc61d07d53a5e8b086949d2b397c26584b29c0315bc2208e009bab1e2c3328dd49d270e2c1bc4e91874e2442747c11b02953a0e26b85989cd70ed43c34e598d9e214a72ac3bb0f0d3946072816e9c4700bc01882b901ce397a6fcc1e707c137763b78e0c9b8300c400f81509b17362c34a4db5875e02c443047d58cca1f526d6c65b21f536ae28080349b4f49b434947d5826e1f526d0c67107761b026cac42b1cbd362e2b98817103e1b7c3dd8df89b0b1b449354d5d8da61b1a6abc25522c21e7243ec5ef18fe21f44174d518bde499a6a4c5f50d1d34ee30185ef07bd1e163c28b189a6b1a4c696c8170eea1b7c4234d2b821213a2694d26f0d293456377914a990717dc2d48ab890cf17f4433420f8bee083a430c30d10c131fe33686030d7d2ae633d85e094ab180c6294a259f42188c7cd49ff8c0633424b0c139026e25822f4c5e9102d24f62818658924b140c0b58e2a924704e409b8950922b04cc3ea48ef8c761ae206fc4ef11dd009601280df0571244632d8e6a921b038c10044eb8b3213ac34a49098af60ee473b49058f62207c3ce4901861a0b4247ec8110fb523e62fc85bc91df19a48b748cd80be12ca458cfa521bd22ae22188a3849e170243ec7630f3921b6301913690d7077c0744869888612ca433c2430b85219612185bc90c3090c168485d8b3239640d6485981a6034415c802f0335214e33c86ca83ff077c0ff484f84820b42425c30f05a1211e8ac850e908703d4491418d85b2063241fc1d51a9120ae08c882a831701a40c5483b8cda4c4a41cc0f5251920de0349154906b03d46d5482783b6369a412c1d91a751436269850c813f010c04f44db88e6136a40cc1d72505201e32f92648fe303c404e47ed85da44d23f2c1011b091f8e25f87e48f9701ac3f147938ae64b723b5c1e102e11da60f48dc08eab0e44711472381da1f2a390c6a5034200c48d280e51cbe079c04046998da61a62389c3ab246d129e02a84a68e171b3c8a246f780ae094a379c495092613e421185208ddb173c2c646e7811602346ee46dd8bfa1b72370c5fb0ec91b761cb87648d330f4438546738caa179a307c65706fd18361fd88068ba3133c17a86108b1b36b43764587841629522bec05b02a5149e33986690cde3482288c5f10bea3452286c4711b5113ce3018c848933320c2f78c7e841b00e410640f9840e0b8c12d404d81f2013223ec04f2201117627c855888b3196440684558b6200d21c0c66515721afa12bc21b0f25083607692e08397078407d91f88097012c23a843482c70f846a883da822b0eac95140e1842609c206ec60d01ce183a031c0532205009e0fd911903f1005e2e7925a800301bc03680630e2e058c08a800104ae005c69692fd08b2083476888b11efe443200bc06f00da1c5c07080cf004e005c23681cb01ba1394106844908b23dfa06ec46d01ba072c037806d0e2e1c8a06ec0dd019e1c4a12bc0012591072e03781cb1b4100062d1806f00c601b438b8115041a072c41380dd019e169435c800122320ebc0fc400180c6095c08a820d0396209c037806d0e2e3b440b188b100020a5476380711d8a0a3c76182070b4a1ae402380f707023a3c04f83c78e121d4c1164381819e005c4664257822a018c106806f02c6000401d847108e63fe434f806f104e072c14785a51f920a547eb80f300de01c47e7806d0e2e037406786b9080e07e46ab81a50ed63d52106c06f09e611b42388fec80c70454031820d08da11c41c0930703b6) (q (ReplayFast.packedGroup 6 0x44820a8c04f02a14f560808200a7a705d40b980d127a3006c88153cf9b921184006c00d0793004c1e448f98b5223e29e6c71505354f2e2b08558a79304640b953c783d205d29e2c5631cb54f0e02f82529a630e5412393c3068a1ac469885bca78719542de53c18b5e179a482c4ef120a143a745c1471d154efe6d185328f871f0c36151db8c0617bc8ed53b7874a4eda9dec3a5048e4eda9ddcff1072e17f47f0875705394ee61c2915aa76f0e1469753b581ee12ec8c153b380be4c928a9c5cf0b9242328a1c6712286454a8eec1df012604248ee53b183f607e42b58d38a75f077c0cd4d6b839235aa9d6c1b703be066c0118dc4a55b01949565341831e4d0403d53ab897e106c22f440388060fdc35c4abf83b62afa9d4d3950f3d11762b1845ca74f1b4c9d2c3a90cbe35628e4d1c904a94e8e1d986caa74303cc03e539f8cde450c931539d8636403a9cdd2bb26314e661da938aa72f1a342a253958f124e2a9c9c68d0a814e460c29242a71f04e48a5538d86323b929c5c31b073d14a62778528a713060c922538788da42f29c2c60321354e0e32a864706fd18e618d8638a7033b8c2e78f06a6ff1fec2e0537d85ea4dee11182b8818b081c06280f890c30e9c4304839897220e2959c0b12565027e077809e90a71b3c42952978ac2396a8c6c567252d3ab60348eac883b019c20e4e7b875239ea8c2c5cf230a4634130537988ee00fc03d430986220c240745155a5220c6c8aa512b80ba44ac0a648538cf21b1c17d8852a6ef090c97a5375809e440a737c3ab1cdd4dce340860b0d914dc609c8254a6df0eac35c536d864e0d1a9acc109249522e636888b926b24dae68081e311bd4da617d83da91734d6445c8d00a6cf45a49b2d13f04a94d8e0fb9356a6b319e45e486811786198c31d93590da21a8c2f78691102e1dd454b86b9075e0eac5168b6915f609540988996a6c337c4348535f8da21a8c35c48b987ee22e29aec31b1dcb04c48f348b983ea28b44cb8b691172192431d86831dca2e9a8e2c48b0aad3b968e28b9f02664d6c8af8bb10fb615842ac874d1dc9471636886a31ccd22e60fa8a2d16d222e445e81f726ae265c0f786d10d46357426793591afa156c5d8935b238a2e7a9adc4f10266451e287914722d14d662b58b92a6af0f541e980e89d033a0498c535585a20b3c18482b8a6a7024404b84b08abb024c04b855ca6a305ac1bf534f86fa09d41c15305a5ee4c129a6c6490c9604aa9a5c43f0b754d2639e91eb24fd4d1e2d5843d0b750636077818ca68b170c2de85ab08914d0e32a864706f94d068e086fa8bbf177c32c498b8772262a99fc6890bcd4bce22292f2a67b16b411d85bca677034c486533983be43a299bc05d02a14cd619590e8a6374c6c62e51358a0210b2676c68b2269149e2938ceca1e7094487947c98f921ca2869c4d321a54cce21e84fb0a4124f6343893ca663078c8678200a65f41c484086bd21094c9604b9324a3731a948dc4a8b87760ee4545532d87720e7a8dcd2f723714cae32485e6a52f066494b51b989fe46e2994c1e502e14c9e02f85ba8fe301143f85325884600d2991c4970b56108c2e04d69898235a2990c2f305714c7e87e8080a63b148429a86490cae13f486e82130ddf0dfc1bd81e902e10cc63778330a3fb0b7c8fe50f3875a43ca8fec39b23f906560ca81e10255387e3388e1ea637308c1da8bcca6330ee41f647ef8fde0de2955c5070ace4aac2ac84930332444298ac1970ab143ce87992ff26294bc634492f70cb14b3e96792f0a62f0bac2f15315827a0d1a5acc3b916b14c4e088883ea6230dfc986c1250cb1433e06980d107c1431e86388eb219d4c1e237847b1e0d4c16345893ca60716f432a85ab0b5a0d2c980c13d00694bfe192832700694bce1d6843d25e54bde19492f6a5fb034c06a8616a5f313fc95552f7865600d2873c66521cd4bce0a392eca5e32f841e18b80a5db49241a5832500694bae0a3834ca5d31a2c281832b0cb14b9e27a857f22b94b7605891f2a5b30ee41dd8b5e934b0ed44d2516da2da278c2bf89dc93db27b496ac57713c14b465e983c316e54b3e1dd83b916d54b2e0b68e2aa59319fc95a52c58ada36b295ec11d023e196295ac32b06f54ace2b984b0a557159c2ab52a386360c645b151d9a3b21e7294ec3b910d94a5e283855899db199c676529584860b3a946c505092549960149264a5171a1c2f1528396fe26c40b08c3a94eb133c53a52798546449414e452b8cde14aa93bc6d91c3949be8f28344a4db0eec1f5526580320544813525b84f20dfa91bc8111b41153e337857f09ea153c35f522f89c2137c07451fd822249e285fc6870cb211562d784549d4f16c485f452b8fba438c27a857f0a561b0c0ab8ea6a3f310e429047078e0e14aa8f2c235048a00d28dac5010b5e3eaa8d1c50121811e9e3d38704992b15fc64a4a75812e29d28b7ce750d853fc61cb8ff08feb1fd42ca516d8af215ec4ed516b87da3a067408332a2c31dd43995159803a00bc0a84509806614228aac1372369451618c91baa1cf439c349513985ea1b4c3665137824a05ca89ac5010cb144c6350867d0a7d44be2bd8c7e816f02dc894c059039d443627a8577227143ee2fe924e9dd304dc77450db826e475285fc2690bcd02de0e780fb016d41b600e80330891) (ReplayFast.packedGroup 6 0x3ce2a39c08d05be4802a28c4bb1e99435e40690d6a2e73d041b38f349aef081c16b80f7099e3d347a4808f097201aca328d770f7247ec8c4920104b6076c0eb834f1e6a368c79b4d77883635dc23085cb1e9d25f6a32806b1e7e03dc01e807d0df246cc8e3897d1e760b5c103946104b63d441a784cf1e9a3d248b993ab03b6075c2918f351d963cda4bed4651e7e03dc01e807d0df246cc25a94730b8a51647a884cf1e9a3d2404793ab0a46149479a897d26520dc479b8f4303aa5142a39cc451e92133ca38c6231ea151be080911f1d1a519401e946c82ef05dc79a5275898a3d325e3cbc70b9e1ee48c492869aef106c25f93ab08c235dc7a885cf050a3cea6bbc52328de3bf479a81e1020205c4994817524ea006c79b834f05de0bec17a82f921ee3cfc7a18f3d1e763d2c07b820b1aed51be29180e51e9a149479a817100364412a36c0f500f951ae79f946985263d02a33c5cb04b9519623884691d1a1d6c7a24ed386ce3d023e2c41b0fc61f148fd8ed308d611cc7a280cb1d19518e1b18f409deb023477a545fa8be518607b82e508e21bb2a2fce8d28bb0a347a0545b84ea3d02a2ccf3f28b2187c7a7545985b603dc23886ed1e76515e1418f40a8ab1364a29c12126373cdc0eb8f4ca33f005c7a34c1d85323d025e3c5cf082e131c2334b7d9c224e2a2ecc5d9233d2dee1a2915b00b605325b3cb7d183a0ed45e34aa9978231441da8c1895372a6c5bd83c317b52a6e1dd83b916c92a2e5be83bb07722d9a4daca8b15360ed455449a5931626944da499981c20a924c5c98b13312f66967931a94fb2de41e18bd8940f30d452281391625280e78089d892c74bdc714494b9296258c50381371405258e098813314f9252e4b3894b0272258a98ac5672629514616c92ac889f016432e865f089d054e02e8152889f108c227544f83ce04aa50ec5a30a8d2636008845e92b7256c52b81371439262e4c5898c9e0325847808a229c0f13c4703854c96c70ee41dd8b62904b05e4412544d820a4dd25acc3bb16b1512e5d08bff076a30da61ecc0517520ed461e544988e211a47915447803a00cc22654459e5a11cc861537789ee3eaa813c147204d21564988855111d23c613782a290ab21542f694450bde4ddc47854458bea2152813c3ad0ae2409aa21c24711f14a5627881330a1d465e0488095232d3bbe2b7843f26a53a062b6935e91eb025c04884ae91db024404a86b1059d23a632586550bc1215642a8091012a465c447485591ea21544a148c582f23e5242ad19910a9226618d8e8090ab00b400c80d7019a080429c853b23ee48442248da910aa231444c88e922aa23b26d4c5ed08e636a249fc0d901ae0f6a49dc0d7019a07e247aceef127617b447a8fe1128523d6498893b288617b494a893f0be223d294ac0d9019a024404a8edf0d624a5418a5443927624c49fec5ed1d9124ee49885ed127616a4432888e9dcf036406683149277033406c893b1dde466418a493b92623bbc9fe80db01b2035c04880950bda218443282430c8e0b3c30886b107b61b24773893aa7fb024404a85ed111e218443282430526191c16786b10d42036406b83db005609c445f88e711ba24fc1da93fc9ddf24c4a21888e9dcf036406d8617005609c477385cb1ddd510e048809523c519ce32586729ddf036406d861501b200ac1388eef0b8e24eaa20c51f089950fe13d92c2a87b1a24a1e51998122025444783a7233137661d38dd8a87b09bca1dc5e70caa0dea795d22327153b9e79585c91dcd50e6019803106591fee2b7843f0ff6384a7dfc6a30d023efa012c2cf05a200946e152a98a0a155a0cbc3af016206640cb803528724aa49235439a38a0c22451c445114550de16780fd81fa02d2a1ac5ad0476384aa19c3ab047e0b22097c31f025e0ccaa18c3b927524c62a17cd5b285239fa6ebc1012249263e2388dd6929b25d44c78139129950b62f585fea857196c32f8542a85311c4736542781ea03cc71054259b62178a90ec66b243a367a03fc07f017f02fc9d5476d9c4e377c6bf876d1bf5508e103942185ae0972a0fcd5b051e3502227c4a1089d50762528dbca6f309c414d536181ea4de28b6c66b26c1273652d8137144125f60b7802f04e125564be8955027227324f6d16d13da27caa0dc6890705506681a8fe306a641daa0bc1df249950561cb8dd89d9b0ed486c83eb054e3b326acc65f075e3562a09c3d902e1504609691ee87a31b4c1d383d11bb12e3600e8b8ca81f03cc94f540d820207ea982d30500693b7e33f8edea8171a0c3654d6b8cba35aaa04c69f1ba5160e2c1929e8e0f19bc38386c2a80f4c7c2118080a80b046c08f8558a80715c42905401870e34ba9ffc09505ea4d629fed0730b9640a262bc661068e1aac32c4bdd8d0e3a9c9e0803496fb315c5ee83c316f91bb626386eca7f703b403e53f98d9603729fbc2f505714fd636993570d954fce31b852c878f010c1e3809e82cb044c0b242b384460aca9f8cfbd08e23eda7e0cfc10a4a3eda0cec54903394fbe3908710a7db0b8c3df53eb807201ea9f4c0d101ca139a9f1c01b27c54f9e190839e9eaf02340458f56a7cb16dc9e144838412120a9f1c03108954f860198031065a20329efc49b09cd4f7608081e104014f6e2d485f70b794f660f09020a653048499453d7809e))) (q (ReplayFast.packedGroup 6 0x3cec2e787ea9deb3d1c263883f1e76173c0608f3503a6022c104834f0fd6209e7a380c11e6a0434011802900da03ac6b280e91e96132c7a688271e9120fe7a380c11e6a04340118029005e01b441f8ef501d63594a438f4b1e7e0bac6d8924b04e2132c7a88f4d069e09fc7a48f4f0b8e209a77acc1d01823cd40e9808b1e8e082477a8f511e820a0c1408f4f1d1a171c8c34ef58116030479a81d30412019c41f8c1d06a2444c7a3810d005e0be4138834f157e3d3260ed2751e8d26d6a3f8f4c907f20fca3548e99e8e030479a808b03a604341048efd244d20fe0c18f470182008c014806d0bda20fc17c88e9096a12e488f80e891d303040c185ed107e0be40c785c501823cd40e9808b1e8e08247a08281230e3a3241fd34d11d21784329812a8f9b0bb41798f3f1e7a521c77a47c586a63d0c17d88488f3308243ab8f3d011a4ab2376c6ed00f91e5e9d086ed8006096a2c3d19b0b0d120ea348f3a87cb1cf4915820b04bf0d4c12d40c19e8e030412f8f5105f23cec1f282f51e7a082c10480d305de3cfc12e85cb1e9e0bec7a187971e820d3c0908f370736521c0368175051e3ce41658483136a0f9c68f820087cb030412f8f5105f23cec03481211e6e0bec7a182f51e7a0e6c1778f3f290e514c073808b0412043401887592456470440c920084bf0f943ac80c104be3cfc1758f3b05d23cf4105919e87cb048479b80c104be3cfc1768f4305d23cf41cd82eb1e76082c104920b239d097e7a3825f1e761184746806502423cdc06082f71e860bc479e839b290e034c086806d098e20fc0d283e507ce07e21f2d487090618841f2425fa90e3d34264825e8bbf521c2e792db28b9097ea29806902423cdc0458209240247ec398918900da3d1c2e780170fd6004c1a784670a4605d2060c5df1ea200a4011806d018203a412f8f3b04123d1c0758461223e51943768e8c8bbf00a4011806d018203a4075825f1e76048479b8125041200c40178f4d03ae1d747a484c105723cf477a85c50c2103067a3825f1e760304a458f3d096a01a40908f37011608242ef8f51099e3d347a481d70a961f322efc4b502423cdc1048f4d0b9e075c77a40c181823d0c0368d651e96118474680f31e7e0ffc8fb40c182423cdc086802f0182177c8e987c5099e1e647a647c58bbe474c060818f02423cdc12f8f3b005e1f142e28f470ed20754104810d00620e6c77a8819832612fc2a487c79cbe3d223e2c61101811e667a4881907361da23aece5f092615942ac45df8182048479b81d50116082412f8f3b00d2063c1a884b50eba00bc30885c51d421da20c7c023005201b40758d6501d213347a540c182423cdc0ea810d004600a40368f510bbe03ac6b280e91e96132c7a38f4d1e921af42a580c10f8e1f8a060cd651e963d342658f490a9603048e98799031e162c0d28591222d177e2ef8f5087930f2423345df84be3cec2ef85cf1e8d177e0908f3703aa097c79d8209005e0ae479e94791de9097e769825e85bb131c60e8e8d28b211c413f917d0b8e3d3a12fcf471ac2358c0928123005e09c42ee8f5102423cdc10485df04be3a3416e8d6501e63d2c79f84cb04fe3d247a68f4f0a961f123b4c2b91e790b7612f82dd1d19177e6b08d63024a048c01782710bba3d44011802900da03a42ef8e8d183a04147a545df8052008c03680e901d60494091802f04e2048479b820905b90f967a782791e710b766b08d630bba3d4426385c5011601b40ba86870cb2175c7a7847328aa45f2104c2dd04123d4416d947a84130b74169810d005e082426684cf1e963d1c7a68f4907ca09c41a794650bbe3cd42928abf222a4eaa2efc02f05ba0b4c1f282711ac63584092837706e23d0c9be948487cb082430485c5099e3d247a68f4705ba0b4c086802f00da0ae479e82df1e860f943b4834f104e3cd2104c2dd05a6008c014802f00da03a415c8f3d0c220824a3a45dd8bba177a16ecf3b05ba3cf4169948b805e0ae2a44c1db1e99098e17285250b9e098aa42c2df1e79492e177924aa9031ea426e4d6581ea5212036cf4700da5202050c46917cd01b66b28f4b0972522479d806d03be078c7468f371e9a3d0c07a852501410aee15d8f3ca913074423081df03c63a3479b8f4d1e86022c7a0828304f609d47a78f3f1e7203cc16c803d29124ab42628f46a91311cc7a3548781e652162308e8ca90715a4290548183c23cd2a3fc52508c951f63108f4ea8f751a479f546ba8ae3d3aa34c27b1e814d6607a92aca4ff041c0c34c1d84fa188c79f446180da097e1408f4080db3d1c7a6875b1e8a51ac79d8c1d1e9e215403685cb08d6105c26284610f7246247508f3d05ea097c79a81e126b23d2ca3487b78c523cfa12fcf3b183a3d3c2e5875b1e8a11ac20b8f4d098a11843dc91891d423cf43db911328d6097c1a98f411e860a3414981e31e7249fc79f425f84be003c55f5477a8ee1d62a35cf51183a3d3c310946aa7ff0a547a0527f85ea0254080806d27fe3d2c6bb80e884c7098c8cd927ea8f313247a645db9e6a0dc47a1420984120404746420984123d1c2ed8f4f01d600f4239807d0df651de372822ca61b048c986482382de3cd22c1c2d51046160a0bbc5230a4a05daa31d1b328c61d5c7a385c50bb611942398f4e87f30fe47a054759e8209d479c545da8ba) (q (ReplayFast.packedGroup 6 0x3d3416b84611d1a0034262911f28ca04a43cb80051a9a1d820aec01700da3b4c0b740c7898a46cc00684611d1a1194238911e80fb1714232406f802e01b40b84023807e11dca36400d9e8e005c0368023018e0032011c01700da008c1a78823291201ba03cc34f002e01b40ae8822804701bc0118f4b08c23a3403e948705763cec16b820b05e23d442c6846d1e8a01e40c791851e92132c9ef418f802e01b4291815f05b901e615d8f3b00463d2c10584611d1a01f416b8261238e1be43b0927d00de521c00b806d00f20014233852302e2522479a406f802e01b4006c06f031e0032105c5cf0415003693a80231e9601f415d8f3b05ae521c006820a80df008c7a5806f04170bc47a8406f80fa0aec79d8f3505ae521c2638efd0019008e03e82bb1e760b5c2308e8d290e01b4a30802308e212e47a8858d0b8a082c79e809505ea03a40378f3529120e6c03287bf24024ab440286f92456000c950816104b5082e15d8f3b08c23a3403e94611ea2008c15e8f4305f6082ca448f351a4e024c98d420b85763cec105808d09721184746847100fa0b5ca438065002e01b43df9201100a1be491585232542096c0b082dc857b0aec79d820b011a12e42308e8d08e201f416b948700ca005c03682bd24022014915852304b60d4c16ec1711e690af625c84611d1a11c403e82bb1e760b5c00b806d03b23cd415e825b0ec2471c37c93a1000a05c42918d4c857b076479a834f28a90aae91882aa85770aec17c8f5100fa515ca3e42bb80e201b415d8f4b23da3d247a38f4d05763d2c03e801700da0bc47a882dd083612fc16d9487011e118474680650e360af424242dd87ca076c41142bb80fa098e17f94570f6e3d3a03ec07d1e7d05de131911909d104a6238946c80fb0b74241807d0b963d1a03ec4611d1a05dc03780711e6a04a479d8f4708e63d041438f39040e00f403e86f92366471c12e80c9136905de15d8f5110aa01b40bb8f3b05ca370c0748f3d02520bb40468ea11e8648aca3c88371e9905de42a806d1b623d1c1398f39025205da1e4c5910a8905de2308e8d08e600f425a801700da01f437c91b31e9a1194a3f917302ed0b9617284611d1a12d40948f4708e6163215dc85508c23a3403680c105de3d2c0748d65099e3d1c7a48c450f7246246d9803d1e7209cc79d8ea10575082625c846911b1008e7a38f3b00463ce41fc947080470b5c0358d65096a005c036945f1ea2133c7a48f4d011e106ca328209279e1cc43df92010b96462437c91fb1e9e117c0bb834f0dda008a104c01700da076c79a846104123a349d587b924fa462438183c90dd90fe617f80e700da35dc4be8e8c87cb076c0ee85da87930d3c0b7439b8ba2023c7a442f18212133495242dda7fe3d3a131c4e70ad613a2104c01700da063e29181708253521c79f8d651e9601b47a0840b23ed0306085924a802f3d1c93a80171e99008e1488e8c802f098c79d8017290e51ea00bc0171e6e0bc40c7834f005e098c79d82f704e235846b18129024e17741cd8f3d011a3d442e280c11e6a076c7a380670412008c38d82dd24fa3d2c3e591dd1e910e6e7428dcb0da649aa0c7c2631e760bc417b80c11e6a076c7a38525041204340c79227011a49cc79e418f9e8e521c0c788271e7e0f247a842f184c63cec7a38023005201b41cd82f101d63594a438f4b1e7e492c1758f51104e0f262e3827f1e9d0bc67a18f47021a030479a839b157e47ac1318f3b03b614940338209244e51cc79e82f107910e6e1318f3b01823cd40ed8f470a4a08241a794691e7e3d04a43828104ea0e6c7468f39007a01f43818799255a49f42e292e287370a0c1408f4f08e63a32131c39b1e7e3d1c1fc8f510b9e161c0608f3500da098c1f288268b0f3d1c0608f35021a0ba41768f3d1e860d4c2c38abe87f30e6c79f80c11e6a076c7a385250412043403682ef031e0f2491383e5869e0fe21e4c02f011a1da2006c5cf00190e6ea43826381823cd40ed8f470a4a0824017800d0b9e3d44131808d27ee3cf2131c0c11e6a08240ed8f411e8e1494086806d244e0d3c3e2400d9b92003423340179e8e030479a80670412022c0e9883f1e76005c79f8263290e17147a68525098a1c6c93e83c8802f005c7a88023005201b4177818f24f6005c7a880c11e6a074c0458f4700ce082425a84cf099a1c6c7a48f4d1e9649f41cd4263802e3d440608f3503a6022c7a3806704123cfca438c1d0e3649f413184cf099a3d247a68f4b0737106c292946508bd098e7a380c11e6a01b400b8f511e7e098c7a685250052008c074948703a608240458067183a1c6c3cd803125fa1aec2c785490a961f1a131d487002e3d4441f8f3b01823cd40e98f470412043401880e705f60bd47a18f3d06a60e6c1f2881911d1005e41f8f3b01823cd40e98f470412173c263801704c63cfca4387eb06a61f347a14263802e3d1c41f8f3b01823cd417482ed1e7a3d0c105835304c63d3200bcf47107e3cec2e780c11e6a01b477a8017290e209c79f83f986a60fe47a140179e8e131c41f8f3b0b9e030479a81d30116019c10487310e36462493e87eb222a3cfc2ef80171d1a004c001846702c2460288ac0c11e6a20fc79d8f411e8e131c0e982090116019c39891890b9e0a1c9438f388fd73d1c26380c11e6a074c104808b107e) (ReplayFast.packedGroup 6 0x8445aa8539166e19bc29d8b2d0cb626140d58b4b150a2c8458283b90e7e43c450f813322be1f4c3ed90e30f4a0d6a39fc64d0d4a22ac59f857f0e7e43dc73e43ef8a722cdc1088b5516960fbc5428b210c9a1a940fb88ab167e440c2bf873e8f0717c433b46f58c0619de7f88b5087df2d2c32e8a851b9244621f5c65d21d50d6e74d86c08357134c1088b5503562cb432f8535166e2c8433b81ab165a08445aa853b16a614d459b835b07d62c421adc1ab165a15a40cfc19f1bc106ae4c284d304222d54590856b07de2cdc29c8b53163219946a4881710421d1c36f87a50356287c0fa835b162106ae099850f23aa144c2768b3f085e15642598183013206aa1f7c56b04222d5427786f5143e04cc28787db0f4a0fbc5a9862512090fbe542819f1d222c4458283b907dd1bd61088b5509a607d458883eb16a6196c33bca850f2643c43ad86a50e7e15fc59f43eba1c220843d2835ba6322c12108c59d114a229c45486f516a614ec72c88530a722c644c28b2d07662cdc2778d51164248bc0e883d907aa2bec5888b050cee0584190835b0efe1e0c3c08789101e1ed43d090d9042214b418183eb05aa115c5ba4d518dea2d4c72c8d6b1aa22c826b5c6f516a63b6c4298deb0c210fbe31383ee9aa3196c35180d520822d2c0f18403095e35ac0fc46f58dea2bec92f868516221b2c1d9903d13011bd635186f5166e347c1d98de10f0e2c4237acd510c02261486f88150fba19ac0b08e370a5a18cc31b86f5163240f41d98ef70f8e2d4271bcb1908b62d446f5cb4b018e2a126a8c6cd100649ac5a88d51102a1df44c28b37076647441908b049bc32d2c2068a849b9315ac5904dc39a3e01e440140df8266037a2dfc2370b7d067e50f86a5033e2c140c28b3e9b6733c498c4db1874e0c347614dab8bee3f826bbc139035935963018d1c9ac71594246843b09613586044806501da4bba6a6c4cd09d134be3ac9213013d329661b8139148d3116342837b28260dfa615c5b1057130769fb82ca979b147c4134b75811a48ca595c05d28812afe2d48faa936b041c10049a58d4a4ac2380c1610e01262e2fe8fe093070a6c17bc2f704e10e261c48d2e92fb06141da91691bc24f9a1acd15106b105fe033806502fd256e3d2931891d3051428f901e91bf04c409b8a3c91b30f942d9913b003a052a424c107276120fe34086098c121b1a413c05d1b821132411c01d005e053240cc0d319492016017803320da382c22647f580ba2f5a3f5c5fb1dbd1f364ad87cd026604e44c147cd93a604c459547cb8966159472f84ac8f8f1a0436547c591be1b2a3dcc3b5078630aa243c4c1090d1ede03282d723011e6608f8daa8f2f37fc12685c08ed30eac12692ec8e6303ec38dc05501691c06098817b22c2452a376d2d916e9177e9678bcc8a2315e43fa44998a2212622edc63b0c8a44622dfcdff0b7d17461da916c8b1f367c8a78da08b1b0eac97f834a868311041a045878d5e12ca2c1c69502f61cd440f44838b5e17821fcc3f9090513561d58e36890719946824461875608fca0043f987f2118467a4385874a0c8c9db838524e2104a231c4b3095e108c72f44618cd219ac66d8bb11a3e497c1d9898118810fe62fa8c7687cb00c400f814a87370d8c5298131164d0d8e0998137143101c604b807105f23b62172c4cb093a125216ec94513090af67ef8f9b02f23c2a15dc1df2819098e324865706f9097699485450cfe0df212dc13922ce144a125c66126dd082e351925107c107361d68dea831f092c0a4834a82bb00d486e84392805047625584b101f303fc05940cf8caa191c1bd40c98d6e47fc1a6811d00aa073405a856f0299031e12188f8818712ec0ee87be80f30bec896406f89423f9a036c98b134a0eec1e1899a802f0e949dc400d80b24c92005c00b001a041c79f82d91e860b5479e82db1ea20b5c79d80c900de3cd42308e8d1e8e033c37c8efd28c5002e006800b28a2447a005c00b1e76005c00680d300da3d041b188488017005c7a083fb08c23a3403680f91e72081c00680eb01a6005c06786f9238e096c1a7800b018e3cfc2c18f3d04ba01bc79a80c31d0a3ab40e98f36801703e479c8207019e1be48e3825b1e82005c00680eb08c23a3403280790f7e0fec00540cf819e03e6006911f020e3cfc7a0828f02b9002e046808b00163cf479b84d504b5030e0378f35001a03ac2308e8d011a022c0618f3d1e6e135438040c7820e003200bc00d0416003407584611d1a01940378f351e86076400b920124561efc37c80f91e760d4c97d8797018e01d40948f4681f301bc79a8f4303b211847468065001a03ac00b87bf0df23d0413a80cf85763ce200bcf4300de3cd400680cf002e0234047800b1e7a3d2407c8f39042a4ecc7a2818f0df2471c12f945b1e75063e00684611d1a008c88f40f980de3cd47a1800d031e3cec1a980f9238e1be413142bb801a098ea378f468417041c79f418f801a098c88f415d8c523d3a063d11f001901be00681071e8e3cfc0ae8f3b05ae01bc291818f0df246cc8e380c70576082c12e801308c50aee0378523031e1be48d980c71e7e057479d82d7238e005c7a584b908be004c12d834f09b1031e0c786f902ba3cec037852308c23a342388f4b0416031c7a6418f802e01b40b78f3f02ba3cec0378523069e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac1d38355140e1e1c4ba83b5077228bca2581391a6a177c12d842f10ce2a6a4bac3a707560ebc6c583550f0e281c27f86b707da1e7c3c48c7927151e1e50383a707560ebc6c5835507ba1e1c57e83b903fa284457a8539029e0e6451889748f0f281c1d383ab075e362c1aa83b50f0e281c1d383ab075e362c1aa83b507ba053c71b8539130e28845b58b2e940f0e9c1d583af140e2bcc5788b1295e70eac1d38a0715e62c541d78d8b06aa19c435b8693102e396c3c4938896d70e64518c1331f29281e1d383ab075e362c1aa84ff0d6e28c41d383ab075e362c1aa8e370a7231749678a0696af4d946bb4aff8bfa2192503c3a71b160ebc1d58a0717020c6c35b8e5b030645349f34a319462289c7688b72946319ac3499255102e32943c48c7924890d5635b8d3106aa2f8c5ab867115fe28c418c899b1dca2f84578c53903f90d560fe83dd0a720e641aa8af116ba2dac5a9c94f1a690d561aa8b091caa2c1a1aac14f0632253c7ba8f9506aa0eec5a98c22929f39d45198137129d39d609c81311339394e60a8c4d223a346a71bc3af074e07f26fbc6830d9637ae0f387c49bc309fc93982ca9b9349cc14f4d9990b20b2a6c5c3a7075e35ae29a81fc84bf081c697825e9aa3079c6cc4d498d0634ee92e8d319b3a396a554cccf1da229ca54dca9b155131e60c1855898eb13fc9e286831b3a14ca636c3b927152dd632586430ca2195c9bd4b558caa192c3288657044649cc9fb85e296a7479c5844b518786498a5a3c66b0cca2ea259fc4451961100626b8c9c85c70774200425f85c6097a2f9c66f0be52cde2379448965b197c9bb4b21891a4aa258cc3a728291ef601787bc83ab194c995418d83aa0632588c10b1a99176e2b585da814312e405044838d0e120a0c7c3ab031d2c160f091f695f715bc8fc47c9a37e1f2250fc56123890f461c583d0843308649f24a1b81da4faa4ccc03927f5261634393c092b7133c95345278d1a149a41fc6d1107d24162b18df68e63070439848a981123d5a453c5fd1a61229635186450c9a179c06e485d81fe5072427c569263920ae3518fec90170eb498147ff86564c423fcc3a726a91ef600d92aa87a70f4c89c4785803620aa293c6650a4d1e0e1948fc48e0f31b463c857b18e91bd64cc82a2880b03ec202416583a6059233bc2d728cd183e02c84230942112a200c2e725250fd61fa84010d71165e324860e8a234b5c844419fa63233c48ab4197832e2d4c81e819716a6067c5a38695103e1eec4824197832e2d2c5428b190d9e067c5a384d7018e2d4406e85f10d3a1b3c5aa86030a2218ac17f85fd0486219c86880cb054914460cf8b470452202a0cbc197164111fe1da87b4870310fc9a385bb0ca616b4a018e011d39065e1c08b19033e2d1c26b8b050cb6065c5888a8521e21a8c3528b55167e165c4ad87fe87032d2c5428a1f033e2d1c58c84d70b321fdc36f898507022cdc29b8b2d02664a5442e8b3f030645d21c0c19f0a4614fc21f8866867b15ec73a8fc8861341043084197833e2d1c0cb8b3706122d542bd833d16a640f41c0838d8c363e0a19ecb21130a065c59b847f167e13d4288838d067a2bea288c511247617dc5a54511832e2cdc0cf8b4706122d542bd8b5101ba4e1223fc47f15f60e342b28197166e0c245aa819f168e15ec58c853f09ae37dc2458d2b212511fe2b28197166e0c245aa819f168e15ec1a78161067a13b42ac8ecb16321e0c7fd869f23e90cf60cb8b3702c2067c5a3830916aa15ec38383c316090c26590830916a6196c37a85730aca15bc50f8b3f165a2c140cb8b37033e2d1c9c887e70fae2292184c309032e2cdc334819f168e2cfc2bb878486132c842b28b4b0cba1bd20cbc19f168e0cf45a9903d032e1a8c3528b55167e19943de4197867a2d4c5908511143e11fc343819706122cfc542819f168e1b4c0588d591b162cb2184c6d3067a2d4c2888a1f164215cc27f8559160a1b2c92f818307662bec33b88170f124f9a0cbca85067a2d4c2888a1f07522c845aa87f9167e13fc98a92f9091a15cc2ac8a1b114e22a40588309109e065a3fcc665033e2d1c3dec5790f0911fe19e8b5316a2499c40f87bb16e90cf669d86d70cb6144450f8b210ae60ea40cf8b47163214dc596833d085e2d2c35c820f0d461a945a880dd16aa2cfc30185791d0d0cf60cf8b4709ae1b5c32d857307520cf43de847f0042244219ec6df067a394c59f45119642067c5a385110fee2412288c7f9165a14445aa86df16961974542911b0aca2cfc452d29513091fe62888b550cbe2c842b786f5a2362a1233bc66b114914462888b530ff22dd2288c6f5130a2dd43fb87f916a62c84288866d0ced14463a3819f168e144459f85651cb6060c5a581ad025a04cc71a8b2c9a771e0c58c47f98ff21d8c33288a496eb067c5a389058b32135c58c480f82c2203a10ac21527ed22ae33d92f504ea4a62452cd491631203e1e18321273d1ed619091d086b709ac1378610842315ac9af41ab8b52384a0cfc19f16962a140638b510da22d5436a8b530db22c4469d83b91609067e1088b5503560d6c5a9866516962a14590865d0ad62c1458c903d1a92207441087ab0f4a1ed40cf931916211ed6878802108fe10bc2d187928e7f09bc74943ef8cf616a42fb93db2016179a1adc3ef1622) (ReplayFast.packedGroup 6 0x141e00085068a0b00042824a21800228824bfc00112fd0d8e000836281b3000406c4dc38002370a1c0c001070123a600088e88ed300043b4458d800216323cbc0010f2d201600088048f3300043cc4455800211526e2c001217d362e00091ec801b00040064d818002435a6bec0012765030600080c080f3000403c415d800205724b1c00112c535de00092f09acb00046ff46078002181a6b0c00127e92f760008bdc9a8700049ab4d0780024d8a678c00123b9202e000880a99db0004992484f8002213a663c0012371329600090f298e7000497f4c6d80024bca62ec001245d310e00092ec986f000497b4c3580024792415c001105530c60008e0a88b3000422c47ed80021fb2611c0011b8930260008dec81d300040744035800200d25fec00121b925ee09c813312f52fb605782ce97c74f2c946855a97c304c49694bd39f823df25b5c6cf16d52ece6be855a97030ae49fb82f30d912dce0c292951c1e4f9a5b5c6a302b12d4e1c8830d047e2d4a5abc0b1059d2d4e501921b054914260178508817302e491f80550a412d1e3438544968700049374b378a861a0c72d8da324b91e8e3d185988b7f00042df4b2f8002050c9804b15805e4ce2589c11902e123ce9868170800300044794433882e10ca583cb07069507360a381cd0cae500a585c5631c9112462a4849096133a042a34b078cae148257ec23f03992bce18c8ee888a30ebc2284a6b828e0eb4a018a5d8cae0d1a52dc05d2251291e3e0918a8a1b14347979387218929164c390b2947f09e4a16450d8a1a2cdc7944a3da78e396241ec43f0ade20f2109c5ad042616f251dc573096528e66a1804c946749cc1644a319fae3462435c09310d503de5188f6b01ee3d8a518c0ef01e2416a517c12f05a1289e3348b46944743742904a2199da4c12283c6a50a0d285636893728a0f1964282c5070a0a00d22bec10707fe0c520a9c57d02a61702509c5fd1dbd281e09891ee86d30da432c48c5918a3c0a501c3ab242928060bc8d6093d7095c8bd837a93af141c09547b381421ecc6c04809811620221cdc0d101ca13a216ec39b05ba28ea4e6c5790aee31ca4d9c65f181126a603380691fa1269e1b882f6933b42748a99034933707a40b74989821613a24c3cd651a451f8e3f1929b275525fe32b84fb09fa47940e64811902221b22f1c64b0caa178a4bcc0b11d2925de1d78a7692af1a14680495387ae4dca1acc35907d92546098936688c71adc231494f876a45aa47ecb5917d9237e0f1940a825f0e9c09783af03f91f5646f89a68f171e7c9d183ec8ec716a42e045dfa7520fb2275c4d70bea13aa2a6c0910595130e1f68cf10f3910767808a0314ba04c459843e9844e4bd21e0c16b02550efe09c8b5686ab090c65840d981b24bdc1aa439b85ba0f021b1c233048200d216eca0705ba291a1aac68b2322258a16ec3c3144d087e1cd89cf027225fa097c355075e0eac29c8535043e0b740978363077e29ac4af8a5b12c228e21dfc19f16a628ca1b1ca21033e284a097c2dd043e14e41d5853506aa148c1d7812f06c625dc0cf898686c70d8c1df8b0713522c0a1dfd35b033e2d021b1cb2f033e2c02097c363026222641f48fc7077a0efc0978bfd11922fdc3328693201e369c40b8815103e18dc18f87470ede438c39a81b302f603bc20e922725be130c2a6412f877e0ef47e38131113234d431788db17d630348ea87d30fb6438c39b877b030205ec0978077083a489c35f84c31c0d0fa60988951073e0fb4606879f0dbe47521b1c36312be04e44a785df030a273a1b1c36313ae4e744ce43639a6a27ac4d191d5063606143e9922326590b7610f85350a720d541d783ab0d620d8c16e8763027234d43c586830d960ecc09c8d3506aa1f5460682550ee61de43ba8cfd24461d2c3cf8bb303660fa4153809905fe478a3eac13911fa47523c5ca0118464d6c68347638ec60ecc68f8a2f17fe4d9c663476392a2273c4eb899d137206149c5878b0ec61f524a8c131073e2ff49b38cc4873f0fb43cf87a10eea1d8c70142dd85ba2cc458b8951165d0b761cf813305b90e7e1cf8b0912ee2c0c34186cb252a0ecc47e439f8b22254c34186cb07660e7c5a0935b130d254e5a1935b13110e7e1cf83f91be21a4a1cfd1d5030a1f4c3d89223103e37f41cf4363843e14e41d783ab0d620d8c5118a21142e254634189510d950d8e1d58539075e087c29a83550d6229642c8895314d6255c51a83f906c649524a9c95316a628e24a9c96112a6257a4b0d16723a9254e69a8961026e1a0c365895312a30ecc6f887d58bea1a5210fc5350a720d541d783ab074e1f5410f8a3d148a28547ae8950843f14d4358819712f23b4461889a7186e2f4c09886830d960c6c0c282550766087a4bcc5350a721ac46218c3512be31745f091d50d061b2c0c287d307663caa3eac3a707560ebc3ea899b161a2c2c5898979135304cc731499b8faa266c6218c3517c24d6c4d9499b8faa19944e689a9134e266c278c4f10272451a4e6c13124aa34d45e947d5947e28f45228a150faa25424afc95f139a04cc0988b2e92bf275c4af8139130d28be0988a02940f0ee41da8a2e92eb41d482a862320f11e1e34685468bbf3754636435586aa13fc1d786b71cb636747154355874e1adc35883551bee396a1aacd8b075e)) (q (ReplayFast.packedGroup 6 0x3a7c2f7817d0d2a3a3436088150efa205c3c48681117237ac53089a1136225744f48185273129860988a61148611fc51b4e9f82fa031c5a54e8d8bde3a7c0cb4e53826227da70bd083211a11a484a4de180ba2fba636d3c902e60c9c70b4b67861a0e44501823f21c213441a58bee944f409c6364a23982a31347358bbc909702a4425482b803e02bc02e8e9482fb45ac11f882b02fa0e445b7830d1d1a134602a804f1bc20a6a1a5c30d16de0e440a48e8c82fb20ac8b58461047e0eac0638b67232e05f419b9185052a114426882d114460ae49fb80af01c6289c3438dc506961b8c3cc85329b8b1a1c32a85ea944f118472989f6866f08fc1d58a031cde0c9428c8bef015e0b3e1688337059d14665ab8451066f0c1c15c417da2d62d9c8cb80c710561a34640823f07564924513868709ee371435185350a32045c096814908aa36a419b9147085a1224746829713123cf40ab85ef0d2a144440f89f70e6a05f423693089d1b08fc26892731d19371623083ab07ba37147378651136614d436d4dc589ee1a1c1d5823f2492465c3309185052a453c268818f08aa3712513cb6722d61a341d58661144e08442a24e5399ca313460a87b51779289e8b58461018e1b062f78a270d22205441090e30f4a394c30e8a9b0d82346a8a7c657066e453a746ce6f047e0a6c38a91032432034c5ba4dc58cb23a342f54d9b842215026a8c75d09552fb632b8d5127952d569fb85e4905720ac8b5823f075619845b391971b36280c7378b5517da2d5c00f8bee9b370eac330868d1b3608442a34d9b818e3fb43468c810bde0eac11f9185018e26146e2919717da0d2c8b98a230a8e45f416780af1b3545f615c80d3060e4dd45195173847e11449598307259a17926cdc3ab0cc2366a5f6c3ab0cc22d545f68c729b8b0eac330844d015e01741678b55069520ae8b583ab047e031c3468c810cc217bc5b391971056280c73781490ca22d54639829d09a210e413e91810a8a120c588850c9057465c2b783ab047e49248c28dc50d021464583814908aa179a28cc3ab2492198421c844118e620ac28c858c9b8b46148cb856f075608fc063868d1902492433085ef22fa2c1c0a4833708aa461c27b91731b89461e2a28d9b9b3617928c2c23f24e609ec2684d9b9b36440c37e91818b3e14328bed197047e10e4220851f0b1945ce452928aa2db1c541684b6796ce45aea218adea2d3195c27e84fb186a0d228b3c3ad25d54586352919309fe3712628c98118a1457e1918689070e09bc1bf866102d6468c61a5153848a01741a651518cae453e57d91469bd71b4427c93cb1bd634028a6cef7186a0d328a3c3251dee0d04639514382c24fcc8e851398da24daa896c489207d3f3e1568fce84a30c34560423d8d620b220e6c147039a500c128823ca25320fc6c2860b1811447e0b08e1ea22b1a8c879c6d321bd43861c883a50cc208fc1868e6f16aa0b2286fc9b31961402e340883f20153bae3498da7102e0bfc3a38eeb05a10e8e19083a2a1bb031c5604fd7a77e46726f2cd1f1bca200a7a8c8550bda19247538bfc96cf031c65841e983d21b2a519ca33053d2a2e5458b66974b199c5d24c2f8ca63d446b24bf3985e0ed45f94b2f8286091411a8b2e82870eb46a2834d028631ca597c3ad165e31cc1a34a23864a288a5d2c6690cd62e922f7c5f50bde3f5c6424f4d9e9a0b2286bc0fb059908f611e8bfc9aa3354468050bf8b524d2a834c5a926962b0282ac43d064a3bda746d2c1010136a632f8e8c89b736a426d8f1d08ea3c9281ed3071e1611cc8444fd79fae031c2fa8ab6a03f1974108500f9a0e347a805cd07234d4026335831923d13d3e32e85b71e9d3fee1d78df29fdb1a342a14fd1819e23ca7e4d2bd02993f167e285ef0bea32127e2d3fd1fad3f0613792988a0b14142ab4fab848e50027c1c249046e00d27bec5ab0b5a3bda1fec64707050fce1f983fc9ec7366c6a64f579dee1da279ccf3901013d4609f94029e9f145432c4f4d9d9e0b327a5c4451ac93d2621d85ba9863170c21d8c309e8f44ec95e4f458d0a0f643654f43a2764ba27a0c22305913cfe2b086b89e7b13dc299436586ca0dfa79dc65f0d4a13e432c4f3989021f2279bc04f0a413cd632f8bfd1aed3cae09782ce86cb0c8c1b2817102320d1a77bc1491ded3c0632985329dfb017c8344ef7828200d277acb4f13f64d7460c4d3592b234d2776c1832729275e0cc89d69db33804769c13f00693b2e09f80009d87118456f4ead8ffe1bba30cc6250c324022750c5011b8931be38385790afe31ba4bfd02712fd3a760b0939e9d371e946fe4bcf82c215fc8a14b89861a4f344804b6f8722280a5acc56b049523f6226842322111ee647e8b6f11fa1ee45e748fd91fa0ed45ac8b889d274fe43644e8d89ee3712743c12b1d0b0d0401a4e81860e0c3c0744e7d81a60be47514e758d9a078c0b14e638a7607f2724c1e102e938de06a80e503f11f8e2a587e29c1f1a8c9d346098d061822705d339039d381e24489889c07367c1138dfc86133b6c4298309120928561eb8a148f6b0ed494487b4929f0c6c4a74dff986e0dfa6fecf7f08a12d5e1d78b56853b0a846f8829c9bef0a8414e80531be3040c8814deda6524f626eac97b1dd9288e411834a8c0f0c4c30340018002288a435c00110d5) (q (ReplayFast.packedGroup 6 0x31be5f7834c8a27144c56449cd81a6273255acb6f07362ad427449cd81c607ea383cc6f0e0e273463e4d1f8f92100a653c03b0072002a286c2a305ee104a26dc4db0a19327e4c1841298db1f24209473b88e24342395c73b0e5611a43964c1ba24a440c0a4834c96f740f460d45118a222dec9728f0a8fab147c21c87d490930e943aa82471092393262dc43f09c530be1038d2f2841306e787909508e242325fdc655085916c632a85af0b623bdc1a34be38bee48ea5bdd23908d23c125b7c0e7243d2d4e1a2834700b64402424c5b920aa47fa268c05d165600c40a64365a22e34aa126c24d0a6e13447f0867f06464edc36b8393074a0e141e7827906c91ba681e8e1689a30e4c36b824d0a6e31b41d288a7177a437c4fb86e919c9093642484d0822b04541268ae59bc20d32268c6d7072644c44538adf074a0c345b7823f09a22fba279c4f3191121264538cb1074a198410888a710922d4c56f48499fe2037445383930a7214ec5bd8c6d0b4607bc672884915ca2ef40b089f695cb3f947ef86231fa521262f6866115ca21225bdc393074a4edc00b83230cfe2dec7f0811924b52f7e33d83951fe52f2e35285671be52f0e6b28c37100d2d0e777843f185d015e3fd8eef087e15bc9998e9500ae0004a1a80b301aa03fc72f9132960f3d14342856121962ecc267849317c600c40cd4ad18d0a432a521d0c108aa35da51bc45116ae0ba49bd4a2385f21b22491c92326fd26c66d0861d24d9265e3fd843f286a248e12780008b1b03d403d42398472163245cc43f16151f565f683468e2708ec2e0414394d6409c21e81428c67248c3ea45d3828a04fc6b244d58c9234021f4c79319da4b720c7c5ef0d1a0fa426a8b7f132e1a5440a882121c61e942e98a2d07e22a5c17f812f1446031c5e188e10732063c45c8712831f2dfc54b80c71786199c121812f031e18cc5cf48e1818e090c57e471397964a745b445d389aa2a5c26a8bbd16fe17bc34a88210f4a090c1f882ff0ba5063e389823f025e49247ab818f088a10f46398b43281216322e8c2d92769135626a88e10ba1245671b8de491c3238426a83e9025e245411f89b10cd639ac51b8bfb0c6626824d8c3e9122a08fc09788e109aa19ac5118ba7031e1c4c21e844514a22b442c6491587d204bc47084d50bde19ac34788210f4a205c3ba868d0732065c6cf822707e20bfc48a80c715f924562f7866b0d1e205c3ba8f4891c3135447085d18bde174455248e189aa17bc335868f10421e9440a90e3102e1e241f4868d025e24540be823f11c22c1c7668c1b26163082470c91502fa26c41f484d50bde19ac347881521c61e1c4708d132616346a4d8c4d5122a07347358c14922b0fa409784d50bde19ac34788210f4a205c3ba868d0732065c7018d9f044e32c40638f7f15f9135655689b10bde19ac34788170eea2f7c52191e1032e1b7c1f4868d025e08fc6268c5b186624540998c410a2610bc72690f90b820a5432a82d109aa01540a6811b252e151a62dc23f174e30b2629d13b1d692f7e3468c9f02fa314c6268b0718b6476c5ef4c9f87d226c42f7866b0d1e205c3ba8197189a452c8048c2d025a38d46194ba59e8e0532584c1cd0a8d2c1e0e683ad0cba2c22572ce41052e02f2470cd1f0da2379407288e095a304b47754a6189ae329a50bd44d08da3c3a4bdc757053522f64bd8dd5142d0fa61f48fec9163206461146c185d609c2319c1331dd5174e2288b9287d30fa43608bbd152e22f4296843f172514b612184ed8ae217049bf90430b56051476943e98a5a2adc29686c107d22e942f7868f0d1a174c1cc8197116204b45728ad108b613b40b0896e8ba72b7c0e6c247039914b62968c270a5a0fa45d285ef0d1e20543be8c71137611fc5f4452d87d229845d285ef0d1e20543ee877d0d1a26c49418c3b18a6116c8a1852d0a5e0ecc31985d30c021af462d86cd0da2151257ec2c905a21d5c9e64a618d820fa45d285ef0d1e20843d288170eea1a345308399032e367c8a58227025a37f465a8c9908b613b40b089c689db20543ee852d09da3f740b9817502460652530d027028e2bf411f8a03039a453c65846c18d822c1c1f48ba50bde1a3c40b877514c2065a5d3ce131dde2e9a583c6c1160e091c4478ac11c262e9e7be87fa960f1b0456f47699386325c8868c9e8d831a342a286c11446090c1f48ba50bde1a3c40e87ad032e1da45c28a2d1786265c45c8ba708b63b945e5863510751da6458812d0ff6271c6528a508d83288c34687690a89063e1d592490d82170432a818e8ed3090c2b48b07087a111428f8768960f0eac92486c102922c1a7abc713268e4cf42e184451ead3d2653889f723c2065a5f6c657228d289e8f89128900b00ac40241cd944e07322bec64b17d9073681381cc85db0bb42be4b218aca2c8258cc6d716311ef601887bc9e8b1b447a24e9f8b563d2257dc4fb15f53a3635582ce91d3145c47440c580d203123dbc0f30f6d2dee1918b7a915717dc45547698e261da2652c66b2719201600e88048f2f11eca1443819dde0e02360c7130f2d050e652814287d30fa45de85f9018e41a21f4c17d032e17bc34a88210f4a1b041f48eb919622b7c1138dfd189937ae2fc90be87d317e41f48eb88d833fb43608adf0bf241a2530cfcd14191b063468545018e) (ReplayFast.packedGroup 6 0x320436d83dd0912108c0408158891317ec2d78a6b091244d429e44898bf6007c018802d091214f460d82851ded08c632b8bfa84572c242ff40038456000c1184ab996ce005c46ac18f196d22962fd8ab885f3050400b8b4702822f5417c8ae501ba17ec33d88a522a63a9c45380311ec60fa456f48a581ba15cc9a984ab165e13342d7903e85f32f540a08017012e2cbc0c784cf0c26037417c88a50bf619ec46a48a5802e0f745ec86db02b21944452870d052235125eacae516cf229c6584b5d982631241da8bb8968f40e45974ae582822b9411f91670a8d2b968b580dc95af09dc5bd46ed8dda30f2559c01f0066025c28384948ddb1bb41e192d917a923aea22847b11d63c9a522cf1b215e11c48554a31a86e0b224bdc5ff0932291249dc04d12f52406a2592d107720eec5ae48d58b5e44b2360c2a50d820a82462c18f130e348462a8da11789223e6558c64874b038c06883a49093063c57547d58bea27e20a0c0171276212433081411cde19446b841419b3e05023b1c6a51e7d05060a0801707ba2b7c1238ae50ec603740c785cb97b2261c83c4141828239bc32888490ad216941254141909215a40a0834d0b96091c3ea8cb08283147c0a4814115be091c6b285c09093005c0fe47f58cf62d1a3ccc65520aa17023aacdc5050a120a39dc0d304e1192e08182d0885b038c0688314874b0c549bc439392d62a8c5628ad726b6282a1c8c6a71e850e160e084b085172354299424d8f321a1c0a1cfcf090503268929103009e0d3200bc391002e0e941c94017819207d40a180c907223a2c00b93b7049a151c7f0828b0d4e0e940e08c6c849b050c126868b01920e447458661002e151c36b8385038a100a0a1c0c903ea48b40a180c907220e94597823f061a00cc8b3842c82872b7c45380c907222b7c0a185468bc319842ff8ea1165d10b664f8546868b23147ec40c9874a0e442168651068a08fc1d28391085a19441a28247074a0e4406486d9085a19441a3917718da3ce421683a5072219441a2824d019214e432686450d460c2c14592cd0dfa178424c442d885a118421693bd085a4edc126868b07220c8c064864b06fe005c33082790a6a1fd42d186e91565192e1d2824d064614d45a9442d885a08fc0648391049a0e940f78eeb0e760d1c32b864b0a651cee064873b111e10b402d83a507221b640f78eeb049a14e412382350f321d542ff850c8eab1a1c299473b8e7609341c880c9074a0d1c3258657074a07bc77585328e7710b414580c9048e016c1268535029a00c42268ecd190110b61c8824d23fe192c32b83a5069a1bac29940c9872202f4064433b8d521a94040940718f9032621688a7072210b419d8adf074a3a4411f890110960322216c42d08c210b41d28fab15bd1ce6864873b1e6515d62ff8b7a885b151c19d8391049a0e9491687d50e7205042ba842d048e08d461a85ff14620c2c1898e4d073605bc6c58f3d0c8e44d2216c3a5072248b43ea824d09ee47fc5d38655064a2fb464085ff085a28c470384da8aeb0cec1c8922d074a1f5439c8b6706ca15bc8bb84b286770e4412683a506764edc191868b0aea14dc7f08b5324b516c606e87548aeb0cec1d28fab0aea17fc19d8017074a3eac23084e30b622aca2bad3b7049a457c0be8942867715d41c8833b049a14dc27188a7047e111c2888ab28aeb0e4419d824d0a6e0e941a68bef003e47fc32b85748dc71b8c29945758cfa0e9488b849312223f5c2ba433b8676151a2d8ced509b50cee1c8833b061616c44248c73048e138c52e4c73a3fe0a841928270909348b442485fe8b63138c2d88c732886111c7264c7389c60e442fc899b888e32522d8d22d06760e4412683a50b622cb41938325229a007c4cd827305162f724cdc3a50722138c1a6851f0ec632523aac4f321390cee2a38391049a0e9419d834d0eaa08d488b8f13074a0d34122922d068e31cc193864b1c0609e413684831336469c309499b93363cf2701c3a5068e192c6e28e03234e27343094e03864e266c701433b87223d1c192833b05363d244e682709e933d1c1c8833b054a138c2fc8c810a3e14427a3c141029248b41c8824d074a0d148918da9046a3c4e2ff8a309def1a1c22a85ea9dd71bac9b6816e9ca3394401884969dab147c8954de58942388c1664c1b9bca306c2368477214d37968508f1308e2427a6eacdd51da9200e40184cd1bc924f649e8ea100693876018844c9c07192c79e43939bae380a126c24d03ea093477586d707260e9429f8571028e0d1c3288e1c9dd709340fa85448913138c2448d2a9da715c42b98446849b0e441264ecd8b46136a6eacff908ee3fba60dcf1508d23c5a126cdd5074a09340808c1a9463143437a86d913990d2e26b89c0849b37541268569069628c48ff4e6b9cd63b8a68fc1791fb90d2e6ea834b049a15a41d2851f068e28c6328927686970d2c6ea824d048e14ec2b4927714621bf21a5cdd5049a0e941a585690b9645dc2b483a50db219841458d1f082532562888c8086970d2c6ea424d849a151252ecb7b1901172e52e85208b9315bc25844018802135c64a45c78b8e17242e5908e8b8f40b42e39036993f1b5c7f88c9e9cd740b423890309c9b136c6404e03a4360d326fec05d1f91378602e844c9bab09342a14d9f914e2b7a63ec4b30929)))) (q (q (ReplayFast.packedGroup 6 0x316467787b51791032606488a71d86032408e82390a7904760be823f0006047411a80c9029219f41ca813d114e19841228279029a0e4476f417d8192229c08e823f00060c8c11a8461029219f41ca813d04d6005ca00817d072508d606485370291047611f8003064611840648395029214e4453853d0cc2456c70c86ab0d6e08d41228f43232a047211fc0c9029214dc11f8823048e118429e88a70a6e198419183870725091e06481490a6e08fc45386a30cfa198412382451749091e0648149072a08fc36788a7069a14e464087650d46091c1d5824b15fa1e6414b8b110a21091e0648149072a14dc11f88230d9e1a8c33e88a7002e19841d28ba4847f03241ca8a031b3d052606488a71d8614f40a480c904732dac0014149819205242308d9e8293052429f80030192229c351853d0d9e2d6456f41498006032433c8017047e08e40648517114e0d340a4853d0d9e1a8c2b7824b0cf219844d983390cb210e418480b2847f19e436780d70f8908e629e856f01920e54453915122d2091a0e6cc5d2211032607c80c9075a0c9414e81cd0a7a03242b986610d461a0c436823f05f2465c2288a37003a00cc11c8337052a13fc4058de112f10a7606483ad01f20a74192c00308c23eac570429d839a03241d6853d0cc2366a0e6c0f90a7a03240e69027028e25fc1a083ad15f60a7462140c98192000c230886c82d305a4a27934e848f0d2411a85e0822b116c7ee40c9848e21b41d5853d065e03247378325140608fc230811518de013c2ff86c0819331d4064432f802e08fc230853d01f20cbc08ac3ab174e045208ec6b7144200d47638427023921b607c8aea8f331abc4004755a11a420c50b8e16848f091c07c8d18848f198412383ab0a7a084411f8ba70a8d0e1e59084ff0b663ad2123c0f9070e091c5704387870e03e457043878f3214f45d3838701f2005c2a3856b1a921d523ccc8a50a791d5654c8aa7141e2b2c557897115b60ed45b9473b84ee1d5488146e385f61d3a364c8530c211b1e0669102868715d4640417d89fe1adc3a78d311c5104f609e83230e760dfc1a18b528193280c0968e6f075608fc23080f9002e14dc0a4817d0f3203221d2c04f0d060e943e24663899e1b1a29eccb101f2229c65b40c986460c942ff80c88a27140c629447d84e20bdc511437d971a20342d94085810a45ec364434b87b63a4a197c32f189d05f644188dd117e239c4be891e828346940f386ca81f3005c07c8461031d047e1a589b681f305f456f8247002e14f41c38fab064638646a286b715822e9c07c811f0b82194c32385ab01661cec135874f06fa36742ac411f95be091c29e83871c322b045d3805d064635140a6811901f2005c08f85b52686433c6aa8fb8823f2b7c123853d070e38645608ba700ba0c8c6a2814d023e10bc0968fab0d563f1433086590cc61a3c40b86df0a2503e656f824715822e9c29e8fab0d6e1ac419183871a8a386400b86850dc621b42e0904302823a4c23e89a70d1a3c042a140b39d2a015407c80b3095603546ca486d95be14f43468ac1048e0e1c70c805d06461a145d38fab0d5635143308dfd029a21b412388a5974e150a436c6530d0a046429948498d06150a162c80d05891d56867837a8e770c8c6a2837f236e1cea3a7cdf90ab11cee191837b002e3864906847c8dc71a141eb826b06f511f61bf847d0535178662b85210b93109c2d94439887210a42e480f91b7d172e4ab8f4515a215841eb8dcf176516be1d986af0d9514f600b818e89132d745b18a7c865f27e45df8c170f6a339a180d3f11d7d000e00b813d072a063c691832f0b5e005c1ee8247027a0e540c78bd90b9603744c3901d0912000c3a791c70e761784436882d10661e243d286e30be242cc14a828320c650cc81d8301054e3ec486c8c1e8913063c244853d0e77063c62c45e1831e231495d85e08dc749045c345e1a4822f122e5d4430b5d14f629e8ae68b5f005c09e839509a114f654c83bb102114669398b5489a3063c68c4489831e2bba1a6c51f09a10d1e3438542853b08fc570424d9f5a1b020accced221104f609e88a702b104f600b813d07562122115c22b07860eec5e8422b96b60ee45b84159827a0eac56f41439d5e12c20a0cfbb062a042c259413d827a229c0a08e6f15bd05060ac8141027a1944962413d827a037400b818f07ba172a064c6c1053a1cec064413d8456050409e8159064e050c1a3422b89120d34123822b02b20c9c09e867304ee0932244c13d02b20c9c0a18140864f1b545ef422b827a17ec2fc822b069a0a44126c017031e2f64193817307ba0d144fc422b828217ec09e8143828e150a09ec159028214e400b81431a8a0d1c11a8245027a08ac28c802d049908ae0a08143068e04f46a282452886056429c8017052212241ee85e1031e2f6438641438282056429c80170a321a1c32b822b064e050a115c01702b214e40a0822b0a332cbc244c18f128508ae115801702b214e42fc81410a6a0c9432a86570d0e1d5451f834d0912146442444899902111c28893e90dc508ae32b86870a660c9c156816e82b3050400b8b470066050455c82f902b23a7c56f415982822ae401982f902b2367c115448393fe335217cc23f0a31056617c8159090615142d788a482b3005c0a082f91572063c2fd8bd92886) (q (ReplayFast.packedGroup 6 0x41447cf91fd200d04a692f812907ee2c4436c859d28561ae2204d02d098a40ca1e7c34f1dc63c0c76b82e11de1098e25a8615211a131c84e4129879e150c32f8b1103ee0e2c0f785a304c604a4344826f1fa21cfa131d21b22061d6c00d826282532c440f786d9071637641e78b450c0e10242ff8499096a41dc84c81dd02520de4150878502e104a67878065212a03d412b827320a24064a39803d245204a48464b4596221b641c58dd903ee0f3c1f385ff093241dc82e92792132425478782d901e6095c0ee84bb00ca4144046918296230f3c2a243df9f8a0f7a1e7c38b1fe20f3c0fa853b15be0c342d180dd029e25644114ae79f363e5c2348f98879f1b5c29f93a5079d269e06e84f30e0e426a1e7cb11079e0e2c33f88b91fe2037456f83a7134e2b9a597d10300c63cda588cb1915bd2c2613982cc95fb17dc35045018a0214ca577c6db1ab11b263648eda95cf273492682b915710ffe1d383ff15712b9699e8035049e30c23fcc01d049e02bc3fc47138b5a1c4a55cd0d71e990e361c68ff4955f1a942b28e908eef1ddc72540d9848604bc06c82cf015e359483280349533077c4da47778eee475253ec3630595267e345899e94d7196c5354a79848636c4536d273171129ae35186cf21e10f0619583c084c71dac131948294b719fc36a86a094a31b545094a3f8db2284c57548eb91d6431a2fcc5f91d9128962bd8a238b2639c463f43d39e960f4a4b1c5b507a5036600d803102d6140c06c8962943f19fc2fb8fc0942f19fc29b88b90cae094c9e18f88941f10ec2218c36941b180c68d4a0399da12ba09ec689027906ce89f81b293ff29dc09c8cd28287050c27149f98a620dd24dbc5fb287923be137800311de442c0a882a0934f0e9c1868b19072a3a448de80a90fb1267e1959350933305b41318e2a92ff0f9457d44978852125a4bec571028a296ca014979861a2b824b8d2c920891b8e0a28fa11616014c15245978d4a09bc2cb93290ab2195e33f865b0ca6195c75645e3a65211722cbc26f1de60de42cb86e30bc5255e142837e923f433c69385970e9d23be195811911c123b697e8cfe91d3088c51848e78ae6073a470c26f1de5237602d8252827b04f477943c18a060f02462cc2b24e64cfa06cc0d91189233632f86731b0108d67a286850469231696583e086f74c84939837a917f0064016844d26a515762b5855d143e03a22a6c2331afa483c1b14095812a153245cc02f0652099c37743a387460b22453c053089922962b980ad1199220e11982411d960d8a436d2691331209697e8d4c904728947c6480b9b824cdc74a48098c8a23ba3f7ca0d069a2b223e4c12f07610c2618482ce8f6b1ed45a247bd94e62f0433583191dca27ea3dac9ef14da47845da4799872632c23b1c3130616466407442b59652452c5cd402b803a00aa0d1c081056a1f2492b81a2800f082c07286a307ba09bc53c800704fa364c05e466795f63a1a31ec13f11d118e61778e7c8b7f000c4cf402b805616fa10fc1a5043d17863418d5c8a0b27dc7ae8ccc89db50e421443ad875226921c9d0dd04a10ac635291af09f235da153cced0a09094615382510bc20eb41588ac107260ebc81c86a309da111421e8c370d0a197428f85150cb216b46b282cf032a029410045d3887a11148d78c370f7a359479d43ad85621784128868d0db60e4c56083af1ab22f2c991808124a2494a1c9c68d0a8e0ac615885e10ada1a8c3688ffb15810ac61d68535056232e42f785270d2220543ee85d28563094415383ad0bc22b041d7856d235613b4222843d186e1ef427c93150ab2359401a826720460ac470283930c7a06dc16843ad80060eb22f0ccb50cce000c0cb8a51138e4d745f8430980aa0c222e9cc63196a32849738c988a7b13d431c44618d16158469d44399922065c1a68a5087a7194c2e99402875b32440cb8f5d138d0e4e9398b75057200bc3f7425184a20e4a1d5c0811ab10e9693985bd267a4c840674393854e0e4c1d48ac105920b441c58715074749cc14d4393854e2b041d382c905a249cc026838b05350e1e4048704866f0ebc18688e0854f2e4c19b85ef0cba0e4c560818f054e0e8c2b8911b0cd60e1a1d1c2a7031e2b041c9866b0bde36c41d183d3070d0e8e15c906d20850e1e348881521c6031c6548ca1196a3f6c65c42a79582063c1c3845d030617bc3358691102e1e246d882a707462fc21c3cac1066e1ef40c783af179623b41c385c10ace41b43fc800d015614121cac30d01750e4e19b81f5031d0e460018a84871318246b043878b5a359405587f8869b04e43178d2d0d1d0d2621790d2866f17bc0018695102e1dd419b43399d2e4e3a19bc19714a22e4c8f089c6865f135c65643278dda1ee422d8a8a864b41cc83a84711e050c26518871b01a60ae217ccd9d239a055214ec6d90ec5091e35185d91c990916406817c847f142410e42398d0a0f64749423598ba0f5c680417da21e359a08ec6a304462e0202bc8b900ad03e62b49332819341447cf8fe3206a3c3c41290768007032400b811d01f22f7c19386a70d621b3c00183892072457a0a4c57312f103e607c80c910da031c68c411d819204741ca8bdf0cf61ac43678003064609bc779915b027b0464377411d819203e409e801701f2047209ed44308c22b8208ecc1f13fa) (ReplayFast.packedGroup 6 0x22f46128b1717ca1ee44dc8be11491096e0a7894907ba3f0c3298fa70c06120c16e819704b63082176c2ed08fa034c1838ea28ca70f745458fa68c73037431c82ec86770aa419d45c1848610ec26f812f055214fa26fc65d03e6090c21d85c3267a1ae425482ce89170e9c186848a887707cc2fe843b074e170221dc0250876194c2d585b509be090c2fe81f30cba43ac19d87fb0ad638dc2d18d831aa1137e2fe84df025e151226fc5fd03e6137a2e0c3eb09bf26cc2a3448b8d7212a4168443b8486384c2fe81f30cba151c875833b825e150a0f9c6a30c9a1a9435580c70486219406e85c1000e020403780bb85a20a5c14a80bc800f194432286a3072a02ec10583dd000e0a548d041ed89ae3772019c18f18b22f241da8c1e804b0cec01280330062007c2d183e8804b000c19d80b1075e197401284df0b3e470c98f40258486009401780b1067619741d78e8d0b4a43ba012c0b123e60cec434857311ea00942458793087e0ebc888880b162a073a012c1f303da0ebc6dd918d0476009219dcdb50ae646548b8898d067629ac21d8e5f0dc6151a21dc0b10ae600cc018801f08760fa48238142867736d48b880b10cba268c36d90f12662149c19d49a39b6a45c44c685fd1d3e268a4c6d2dd021226324d1c573232a268c6da9171231a397a4d1c5fd15c9263627492dc8ffb089c74d41b3826206cc8f046198b72111a2aec56b0da2190435a863b0ab2432c36581e705f615740548859020e0b321c6c57b0c320e322f9c57b0ffa17ca4b8c003032d1e9e20c84870f4e027249dc51f266d218628a844c866f031c6d88861061a090c19b893a923f0ea432e86a30da643ba486c53518e1233633d8afc90af04dc3c5883d8eea1b7c41e484f921214dc638483d866618dc7b947ff855e491a3c2c83f1e8a285407446c780321b1a127cc8b18520ee45f5423b849e08ec01a472d821e215a386cca700f51c1e91289a28ddf03ec76746e99e123c342a58ed68dc702c46b184f9132e50d476c468f81a603441ed46578e4a46cc29284c5131a0cfa2f1c509221d165e0f18e588a2f45c497e890d0c29131e9d793ca864f1a8c1ee870d064e1cb2247c47b08de3c52200ca99039d0fd600d8e1c865f034c60742ed8d9e19e41a580e50d910b7e76b900508e2400a161cf691d3211c47b5426b80ca01ac783425d8992131c845423985ae2c420b4c6cf0fd505560b480b90a8a39641ec93d502aa151429f868f1cb20f6436780b90ae208e46ac8a16847326d414d423185da0a6a0b4c1550172151429f82310fd626dc2fd86af0b2e05a4339813c82d31fac35785fb0cfe22e432b80b90a4237dc466803106564f8c0b4920d054649e438a80cb01aa4122118c1550a8a195c05c823104ba14fc2b8854504722cba12ec2310a8a19fc0aa80b904ba4f5c02783e51bfd097638a85450cfe2b7c12e86af0d6e1a8414b829105a109762a2853f0cae14840299103047303448678970846302e40aa85450cfe22e429f868f0ae208e45e6825d028a04fc01a86ef046209ac2f1848f06f2247c867890c84d715c46ac869b05460a8418782c302861ba44d342398ae219fc45c86570cb6500c11c83af1bda0de49c1837f03c61ffc810920d266a24146be829a847315c450b823884bb19fc45c88dd04730a6c216920d12e10556137826b0172151456f81550d9e1d9413f827922e207f41d782d10472308a0aac5450cfe0cbc35086b10f0a09bc2a2832f0a7e19fc35086af02aa138c135826701721a3c12e8bcd0a2e1ba44d385e301ba0ae4279874f1e22414c8478fe5212e41e4842803f01ea023416f84b903b24ab212ec5450a7e19fc35086b10d5e099c6f6825d16164f8c1fa86e3054d0fd629f86af0d6237b412e84f9262a26d2197c0b902aa0a1413f827903fa0cbc1d7873105a10cbe29f83af0ae237b412e82d1036e117212ec4e304ba0af473c870708020cba0aac26f0a8a19fc135826701720fd435081550d1d1e1613e827722d9055629f8155028a04fc1f48527873647da0aac0b10a7e1ac435781cf15f6149c0ef933502a91a3e05c81fc8a4f151433f865b09f2094474243f5817209fc13c845103f90dce35886af039e077c9ea4263899a3b6a12ec4e3023e27b48494251865645020aacdf904b902e6094898b0a8605540948a3f017217e41288dd7071602e451f812924be05542fc825106e60a8c2b4865d1a7109462b48b4704a2098ca26843f0e2a43fa1b9c5271f8a0e2c11382490b72213c096868f102e1dd419a819684c719741c5829b04a2384c1fa80ce82ab2d1409440b9825202e4142827704de262c38a854310c2262c1bb8aea817304a44c585430252262c2a281f5071604a44c5826f147e3f142a28a7904ae497c05c826b06e60ddc139826302a90dde12882a9887e170a0aacf0f00ca41441f381ef20ba2c4c0aa82d51fc6401c0e9917705510dce1c5898b04de15142b4865d04f207bc1288b131c26100c9a140b98252262c2a1826f04ce04a41c58b4501f215a453c8a3f1f8a2d1c124827304f22ff40008c37107a3d3c1bb837303ea02e43c24b478ff6094251fc12907162d1453c8a3e968b262c2a24b119a5e3ec2500c5670ab10aa682e88a905523db23c2d07720ba3c3c84690991eda3f8c7cf82d9098a077450046d98f3232ca303c34f20ee))) (q (ReplayFast.packedGroup 6 0x3e1c020807b09721be48d9845f002207fc7e581e5206614c40358089012e194c6d182a1099e03a403c82d3018640a2150d02d0972148c00480051f0e0104078807b0df246cc232806b011240dc2e39035054240a417380c28543379c6f483750b6a32020ffc0091072444c0a9c33f2065052e265865309cd013e02780138006052a002c653000a4dd47718591205a054c8188e6b097203d426e80130f9d070ea40870282a7168c002405d8ca6018a009cee30012206a002c0130012194c002902b26ea3b8c29f852300ba40c49b086f900fb46cc050902c80bb0174009853f0a460014815865326ea3b8c01f902d00fa053637c91b308122f9a03ec0091bd201f202ec65326ea48f4002c0130a7e194c03180050012138c08f9030800b148c0ff902d002600246f48ee3000a40c4252849b1eb640bc0e18473206a151c02e869b0b9a4cda002c009205a148c41c911301ea11c425c81ff00ba004c002814d24fa07043818a1b1eb500160ff902d00ba004c00486532756117c8178415000a393c6768de100f63d6c2d686fb02a6484c7fe809d02ca06948808fca83ff0a8400983f50a8e194c6f38de90cfa4dd40ff42a1802614fa0ffd2bd0b6a16dc1504153823606d40ff801702a5004e00990310a3e40ac1c2850b0012194c9ba8ee3007e4d8437d8751086d0e16329847726ea3b8a009c01309c5071600489ed2065070e05f8a1a80fb286c03d8f5b01e635d481240138ade147c69584cb070a445a004c653002640c42d1807d034a004c81885a31bd2107c0da81c3038a3ff4243902b00123d6c20c8ee3007203b400990310ca613a481984cb0dc5121e2d1851f0a8e24442934433800602e40ba441f88323b8c7c381791f96004c81880090ca6072e58283a90b46072c271812111cd106600480132062194ca2680ada1ee006c05681cb8b46149c274839b09c60ea42658573039e43a448292f90a7d02b62d1807d873607ea004c013206201f40e580ad001243dc7714009802640c40e5849d205e01f40db8ffd03823e1c08881c9034a379c6f481791f962c1439184031a7240cc81490250982152c16c80f30011072e0e5801309c640c20e5c07d038e004c8188de71bd2167a03ec0132062194c20f87151dc60194009903110ba40ac6f481d103be078c0f08ffd206640a47e5808b02f23e1c6ba8731204a127407982d9205e106426092bf090d004e3298013039601f42198ee3009a480c2b587d9061a07f2219c07d0396194c219859d03f510ce03e81cb002637a40f181e10ba23f2c0fe8179076e357c7c3407d8ca6072c03e85d1086607e22e8c0130e2a40b40f08fcb206614940e5801309a637a47718e6b02f216947c3873122ee2d64486814e886701f42c881cb205a12e400984d30ca6379c6f481ef045e3b8c73580f5086645dc7a98f87003601640bc84dd20563f2c3e7841702e247ec291845e886737a46f38653039601f40f78026845f009c901407d839640b403580130ca607ec0fe81d103be078c1f38ffd206640a4045807d19ba1744812407da05a194c0e581fb03c23f2c819852503be3ff404581e32052074488b81fd139a12e4035801309a6379c6f48ee31cd603d40bc8f8722ee357c88d90250c460b6481b92010c2a47ec03e41cba05a12e400984d30ca607040db81c91f0e3ff40e58ee31cd605e401d8fcb03c208bc10087230865150629085408e47075c81944339dc6022c6f38de9080634e4814902505b24d62117c013038e072411741cb8e2a004a025c0550382072c00b91208027004c815804b0e463f2c21981df1ffa40cc07284d3205a39ac29287e3205e108c8bf8c708e47004c3ad902a8867004c815843300963f2c3298de71bd2018c77181791f0e1c8c0fc8d7b13691c8e32980132056012c7e580631dc605e47c3851f0e4607d43d34723886610440258fcb1bce194c009902b00c63b8c0bc8f871bd239ec0fd422f9bce37a448e404b802640ac3ad8ee309a639ac7ad81e1045e194c0254433802640ac3ad801320560a8c14d85b91dc601140018f5b0ca62f347c381791f96078481684b9009700e4a3686fb242603c404e8843034a472a022c4d30ca6018c73540138026008e234902c80273d6c0098ee300461bec909872280273d6c3dc8051009e40347c38433206a011411787a90ea61ebc0258013086d1ea607887090f9e1fc426e81a5034e164415d8ffc8e1f1dac7e54433808a03c414b9025013e1c2438791fb0f5e1ea481684b90866028426e850b0a46164429f47b98ca6440a117c4bb2065004e0098137045d1ece329806320564ca4291902d0e2a1ecc7ad47a78006053a371c7a7205d194e06880d301aa308c7ad81011dc6194c43687228ca704240808e6a8c7336446c786b883ab17dc0ea45078cba43ba26fcff101b9122e8de84128907037484e44439fe22c6406e839488770c6c34a8d290ffa20821a3c243072508562288215248d084e74f8f831861075633f865b0d4a083c2d48443141e1964283821303a90cee33d834685db22f44dc8a4902622c5a095ce37103221ac0c3812a85bb38dc231425b83e6009432e80c7048610ec99e88650b860aa4323842f0886122c26f833b0d42284c31c82ed07ba000c0a7825b05ba120c54585f10f71120e7d48fa30c4213cc2398f8f05263aca16ec7cd0be2) (q (ReplayFast.packedGroup 6 0x4c438341cb93022f6c4d68b0f140e29020e3c14d000625240388561038e396c2a141c7838e008c007818f1f8a1a5440b8775000605348f881c31e8a20fc6c2860b18461e140838561176615f406486a50aaa367442c906715be157416682cb0bb21f241138bd3066a2cd20e3c14d00e2000c0e393cb0306072c53b8aa7150e0efc56541cb838615840e38557091a1b440078d850c1647c43e393cb03ce317441f8c230f960534011857d0d021a9426387c50aba006c8338bd6838f01c427f8542838705340388023160e23520a6ca27001d0326001800f144e360c22e814e80e301c40b4800e80e3003c34080232271013e2f88a6e8023162c2c4845709924322007d1f10da21584038800f036a4f2c2ad86490cc60042007c561001e1a0c32380710b9603240019405009e008c2d18399029e24ec0a685110686054c6388b87163626f43808a4c801f008c00790cb1c6e1842064c53b0f4d01c60388ad10da21a148f8856101920044267855b0aae06e432089a48193172c038c0710192396401184d0819301c406481c301a6035408086c90046000c1cc85ff0de9070e0f1802326d2078c01190cb0c924f2c0fc81b90da2432c31d89a48193449c08386d10ac23404366864905de155c26780c880e3008c368856100e2156c2ab81df0c921f120d3c1b7116101c603886d10046070c0d381c5a0362c2a0e1c0e71ce9069e0388edb0ac22cda038c4cf00e21842064d1f110d601e426a93ca80e3133c36885610d4a003c32493cb00e23fec9d7803104b6124a038c4cf001e19249e58071092600c432e86d1275e06e44d240718006008c80f81b90761008e8f886d10ac21a9492f81a703ea07bc683900b03ee370c0118bb301d2396468086cd00e20bd4324863b2796360c9d7801b0062124c0fa91050a86015c87584990bfe101c06441a78da203942b086a503ea2ecc26786630d9a18ec20141539c260e4a0a6c4f90ab22c2c7d08e8e829719e442441338b8616ec2d58f82821b0bb43e6845b12a903be99385bc81db0f7463886ed0131030e16182df034e4ada05fc5c7133902d632e8abe815b4f1c36540a1826604c457a4099948a123c85384731e2d01fe012834680fb14144b8407ba7023c42035c185248901761dc83de808b078ca06404187763fda011cda3226e1562008cc09001f432c17d8d008013034c1779424800b0014329806b0082008c0048715039500260118041034a01ac0f080051f0e194c6f38de91dc600ec004923d0b4647dc17892c707ce40dc00780111eb60114251809d039e100c38290331b4640a43c8834f05c5011669f80228023168c008400f81da0172004c0051f0e00ec03e800f205e40b4004807e804701f4816800f205e00147c38009206201ec9d5927d0e06008c771803b0b19008e02081a50046011203dc041034a008c7ad81c7039206dc73591df2209010603e806b205a003c81780051f0e002404c903100f6441c7718e6b007603d4020407b813240c403581e1001e00147c386531bce37a42c8807b01423d6c01181a70f663ff2050c04d045e12a451c407b813240c4007902f205a12fc7718e6b00f502662d1806b03c2194c0fd407b800a3e1c004803b01ea070c03d407d80fa148c03581e1000a194c6f4876b005204940918433025501f6291806b03c2003c81780051f0e00240d280991dc600ec3b5807d265204940ba8ffd0142168c81990311cd6075c2a580f526810286329820124be28040e240998a4601ac0f0865327a205c2035c0051f0e3f2c087800f205e40b420d84bf001240cc19f8727251e121202ecf5b00231294271400f8ca600447ad800f09961274902400fa06240b4004800f2056017477193610df246cc91480f500ca01ac10480991f964ca40f08ffd01161c8c25c80970ca6480416980e9099e181481b409980d601f4004800f2056017477193610df21c940a9407d800a3e1c086810f0e1d01ae007902b001201ac37c936100ba3b8a035c523001e01f4815405d8022011638a8f5a8023003c81580051f0e00442918045205a0174818802301e2028425c8469034a069c8fd8ffd0f9e365c15d405d899601aa022c01101323b8c0768ee30a46003c8158005001240b491e814d0e19004604c800f000a3e1c32980111ffa069c01180ad247a194c002800f01323e1c0088ffd034e008c0568ee32056012400487e080230224007902b000a3e1c00493291f96043c81981db002233c4169902d08120cfc292872f21da49f407680ef17ce3b8c812846b052e40d2008d3291f9640cc0028f87021e003c8158009206240b423484b9067e1494397927d17cd003e0028f870012003c7ad8011205a0114818802301e2069c7fe875b1dc639ac38686f926523f2c32b9032801f016432984a1016a463c2118de908923564007903109961684272400f8ca612848c78059016a108c224860f0a1600147c3805d1dc600ec0d2902d012e002423880f500f61bec38f86e502760434007823b045a4032035c5a31a55010605f807a804740c407880051f0e0104004802325c23b8a011c05d206240ac0119031205600147c38041205a1fc438487af082e10d2008c0112062011624d814a8023004402e8ee2802303c402280051f0e0104004807b0df6484c0088ffd034e0272008c523205a01140788009000a) (ReplayFast.packedGroup 6 0x3a47338162834f12642ff85b082c7058c32880e91ab207f20b1c651025e03a44d9838b1ab227345ba83ff1bb103a629a812f01d230dc8d88411207103a635783230ca204bc32f81631a7203a44bf89cd16ea2ae2074c6510d5e197c0b184031a72446c29b83e7005a1054112812f09ee06940f881a70a422bec99980e906f249cc11e82cd080a1cfc13c84990c0d03a6881826b09c607ac0d283e70d5e0cac194834f025e148c0ab836f000a0a9c70581c503ba49e41e785ed0402223c08f80f50b0608b42ff803b01d2171441a84b520e6400c989904c845b03d400282d305fa03742e282610ec248ac93e87710fa20c1482c4201869e413c80282e120e9077615f8b88834f197c357865102c634e4194802d06561954345812f09ee07046c182cd26f6039c69583e91cb6125431e4163844a04bc0fe81a703ba07040b180e302da078c5ba8b0906f1077635781fd044a04bc27b8afb03ba0b7c2028163840226d40698162834f1abc19481fd0ca21a2c09784f70cbe0b3c51b8731034e0772112c36104071a2c79e41dda59640820e2c32b259643a20cac7150c96440a0aec4f70a4214d409780b1207205740ca91f7136a379425741898cba283c2db8a2082c72dd4166414d95923d744b741419a3232dc0128aea8237256408d412b808a0eda08dcd871b121ae207dc0d3250903e6226805905a1030e03493ec814325340508a29026e284204ccce918060ee461c4091a43604041a091028067306429e8b4e804f1fb436540118d621aac6ac83a71c6e07f409780330b46375c013809109f2003c263845d120a046c99481c500220a3c13c837919022a6c19240118d621aac6ac83a703fa024427c84c70066117408d8e37120a071400791af004e14ec6eb85a310324b3452e82750022179415d898709321ce412740918d621aac6ac803304860e9c0fe85a3119e0b746584027874e1ac43558d5903fa00cc6eb85a3119e206471b86b70496197c1d981e324a6058c362802707b6003c0a080cd05ba02641b183e509f603e4a418c81101a0d74048903d0186260452040998cbe13f4195906b06564f8c123825080671ac43558d59074e206471b809908ba1ac43558d59074e07f42d1803281d737241654033874e1ac43558d59006607f416e853b0d621aac3cc86b7049625dc60f8d0301d627f40988b2281d74d9c59140918a76321c29d851f018625da019c6b10d5635641d381fd0d6e03ec0a6812b006603ec048871b1b7a013411685a3192900ce07d86b10d5635641d388191c6e308c0a6812b03c602440fe86b70496096c4bf87151cbe062442e80eb190200cc1924189874e1adc0e384aa829b0e9c35886ab1ab2398a095c6b10d5635641d381f903c6078406b81fd05ea04ac3cc871b1b7a0134a41820305060534643412b874e1ac43558d5903fa03ae35886ab1ab238dc40c80990ad2092c4bf85a308ba0b7472f80a9015e0b0461184ab030e30dc0f1851f0a2a199c13383fd0449026643593ad020e3662008c12f074a2bec35886ab1ab2101c71b868d05ea3f1440c83990ad216441198241119e0a34147827506c62ff461b812b038e03ac88484630eba1524007874f2652184c4d48c8101321ce447581dd09920b9c35e8011126a06221d2ccb107331ac4104437584aa30421a1c97f01650bb62cb93d483ab017c2df405783aa015c2bd8cfb030a4e442a7876f0c3638320eac05706860e3468c8909189a2abc56f405786860dd41dc83c3071a15ec1cc84d705da17cc2c987f70eea1dbc9c881d5002e0e940d2819726e20954930812d044e015c9ed8cd0874b1dd40cb937104aa2bac669812d0045075662c88e514aa31040ea8b7e87330dd41dc83c3071a15ec33786bb073220b435f8c27170a321c6d584f287330d0c1ba83b9071a1dd43b7939107324dc412a9261025a089c3fd8c2518ce31ac5578ab087330dd41dc8c27070b005c0cb43758af639da1a1c90906ea30b47f8834286eb0e3465b4343868631841a3d12f10621eec712434385da32d219fc40f03f9069e0d381b71c6d0bee26b8a2285eb000c1cc42f1871e000c29b815485df075c64042ed89ae28920d3c1df034d0b8e212886085bf078c4cc40239dde008a161c565238900ae017802a80a3014439d42bb81ba25ea153d1d7054d0ac632f82b0845b1c4c49140fd826206b206ccc81170a08b406c8867156d036652880fd0bfa284c7d6898b0d620e3c15d88f909e6072c42a8ab7059e01649a280d90a7d0aee1218ab681fb0e3c2fe85371912284c7d686b1131619fc52882bb0486031c43383a5059e0b2415489a7088a174c07e42bb953a31ec4278c26845b322464382bb149608b45f442bb80fe2ada150cfc50d2908ee9308255045f089c09688f9168d08b62f791d91aae089c096813911f22d1c63442098486096c1c941ff871637620f2c51b088d075e1868db104864eea0e5c7650905071e2d18526838737540bc8fbd08ee3eba0a6cecd03f903260bc8f0e80e31a7c7cd40238ade265a007c6a50da247c4011800f0d02361441f87c70c160ecc0388003019205342be81c3038e197c27c845d120a2c2c0e285d91f7e32040c181e70936128487580e90762041c08087c5183a089c0e583011f8a34620e5c0030762072c7e287d512ee04c45a641cb80060ec40e58977169a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c07983dc822f0474079c117017604bc27b897d028e04fc0798149061a05120a4d19908a903ce29a85710a3e02ec0f8814309c604bc27b897d243604fc29b919901e605246b28e4c8293466428f8149190214d42b8851f03e2050c271921b0a6e03cc26d4149822e051c09f853709ee04bc05d897d000e197c38985bb006a0cb48da80f2828b001c09784f70cbe1a1c596832d042e3d020a1c0b102861e4a08ec51f2436051c096853700aa001c17a818f17b241c4781811d08da41ca08ecc2919162e1c68a8b1a822f001c27b851f0d4a191414580811ca20524375850081e714b42ff40bb836a14d40038da3022e03cc05d84f72806007c21e80b50a6e001c2ff81f1036e0c3416587571d5103ce27b9403017610f42118afb016a14dc29a80071b460154186811d1bae03ca08ecda3022f1fd479e40f389c617fc24c8c810602045c5bd827514c243348628f2f20de3fe4825808f097e00ec07981790f6e249c4fd81db1051045e271888f1e5e3fe40bc89c8817702d427b940301760c3408b844b048606dc5174117817613dc59f9402817702d418680b509ee3804058809300aa001c09792470026372c01a81990176388c04040bb825e02c4009924703e2197c15c8e2301ce05dc96e40b5800e063c29b82f500aa0f745ec8e2f00b714dc29a8aef00ab14dc028c0070d4604bc028818f0da626cc3cc8243000e01440c786a3025e43ca028c1410d4604bc6b586d3136614d434184f70cbe047409788df249a2ae2009d28105a1001e00380550a6e016c34584f70cbe004c018805101760914a01838b24be17fc05a40bb8716375c05e4051800e01441478013000e015429b805b0d1613dc32f80bb048a126402540bb80a200c42b8800700aa016c34584f70cbe14d4a019039267645c40e08883050e02ec214842b0ffe2aca05dc28d2566045a028c0310026001c02a805b0d1613dc32f8051100e443c1228ec70a6a500c95980bb243645c408bc7f309b6317a05dc055002614dc2ff40b5838a069a018c0311ad501463518051017900c600980170a6a00c4353838b03fe011405e4031800e015402d868b09ee197c403824511b200c2025ce41051a1bf2018c007025e13dc29081170d5e00c2009c007048209bc27b805b0cbe004c3458007221e012c2b780b502d6267c1c183f30176197c345805b02d60e0c2b7899f07e635aa05dc16b0ade016c09f89d702b902d6009804b0ade016c6d485352329012e02a8cb080630e2c18686ef0915004e00384f70d523e44009802d0062012c05e8275000e13dc3548f91002600b4018804b017a0a3c4c2404b852209dc5ee401389ee004c326868b01aa449405e804b06ce14ca025c28f0bcd004e326868b263e43f44928f3d06e2089414885e6800f004c0038537022e1e6465b40078a3604bc003804b05a21c54519404b825e46ac02a865f016a1c54307804b09021ae2025c04b00b2016c34584f70cbe1a9c22c816b00b61a9c9878806816b001c0258f2b05d22312003c01300aa04bc27b80b50d52148405d81450d46183c040820b055a001a0a2c30d05a21c5430780bd07f6020205ac04b025e004c02a8537235602d416486d900b6201c2eb868b09ee197c08b834108b20a544cf40b5825e46ac025805b100e175c27b865f0f06015429b8013016a36a41a086d8816b1a2c0b593210705012e02a85370bfe0154640804b0026045c27b865f0d1602d457d805500b6201c2d982231e5612945ab812f13660d040ca8535067e2dea05ac01300aa14dc05a404b825e016c009853500aa1a2c27b865f028a500c29086a91902201c0be804b003e0cbc9bd8a30828b004c02a853700b6051405ac49901690516345865f06fa201a05ac12f09ee1aa437e852100a60652025c05500b61a2c32f880706fa016c403801300aa1a2c09784f70cbe500c26d8195003e05f2009c2030a3e015429b812f009602d400986a50d52051400e882b061105163268195017a1bf41b3933f0931004e05a816b0d1604bc27b865f028a15bc6988201002505160ee8308816b012c29a812f00aa05140ca80b503764acc2718e4c844b02f491a8080837704bc0ca853500aa016c345865f037602c417284970e5632020ddc16d0d1604bc27b865f1e560b44174937b017a102c4da40b5828a15c40b6816b00aa016c34584f70cbe1a9479d91610aae117476381bb04463caa051c793256611442658988809704bc0518145032a02d414a812f00960b4205ac16b025e46ac02a853700b613dc32f80bd148617fa051c0550a6e028c05a86d9040315bc41540b582d6004a051c5631a61015602d81f3100e090c09791ab00aa05ac2d58bc30a6a0f4c0b685ad059e028c0fd405580b613dc0f980b5048601545a38e350a6e32da02ac05b03e614d4097824300aa14dc34584f70cbe14746e98df30b860a0c1c5829507061b6c11e83d726f5015602d81f3100e16b409784f70486080422282250a42015416742258a6e1abc2b78209196d080602d84f703e602d440385ab025e090c8d58bc30a6a05ac4cf81950a6e080413f85c306ee0aa428f888f09c60af44fe420184860e8a0bec5b302fa077600e88e8838b12643aa4163853e0d7c15240e9a436148202dc32901d2058c09784f7015e0d0402d82ce82c703a432a88a3196103a6328812f0cbe) (ReplayFast.packedGroup 6 0x89c04742178212063a10ac6a3047e11f20d7c1af09b5080e33c90fb196107ee37b88dd0015042608486d3041207ea0a6c14d032d07ee0848ac1123e080c92f81fb044e086a0fdc00303f617bc001821683f706ac0a9856f168e10fc1a1410995be042492f81fb042a17bc10186d30d461b2c31d86830d2a43c440a87dd1a161da45c842158212497c0fd9127047a4e4c2f08215196108f608483a9222907ee0fa81098496042435186d3074e26cc03e410982121a641234109849604241e882468213092c186824b074e46c40fd84cd021234ac2ed8d6083f7092c1e8824b048a1a3424c823d049e1a8c36983a71366000c06980e303f625640a7856b0c71093e122861101ca035412586a30da60e9c4d9868d093208f412786d31d26176c0fd424f874e320400186a30d8a0fec71f8e1727c203e67b880f88497000c540925f152625ac6528a0a848b24c48058adf00061b4c92f86a3074e1e1c4d98222847b497c00182450bda1a540cb88170eea091c34680a51d5625642b7823c848f000c1114245844a091447d900a848b466434682250ad620fc80785430cbe08f688d8ade844b1a342ff42238f32089c5a58eb91779080e1118225040632c2116c5ef0f32089c90e8bbc844b1b4c2b2911b23ae190431d82c30ab21b2c6ae8d4306223d9410a88588447080c56f40c381862a1210dc0030415085e3f781968417065c75c8a968407080c346800f0a8d080e369865d075a1a340078c750a89061e8b8818684033b0475986bd1d7907fe351838f0a7605520f9c37712c6054a0f6c26f2652506a0f3c56b03e61032061d261153d021604280c2818b021406241dd810a46b20e2c085106d07060428350837f02143df4015810a00520dec085244d06ee0429182836b0d3c06c41b38a8a001c2a341b183ce39620d7c69f0a21069e9bd8509057106660608eda82ef341433c817702fb43ec4f2417798ee341429c86790d9e05dc66c83971fe2497c67c8bad015a3e920bbc6dd1a0905ae579915516c1058e5348ed1198505762f78691102e1dd49308c0a82931b44104414781a60354604414599262e3c4df8af3191904fe1c990611686054a08ec1371079045e298913681e71a1c94c40bb8176417c31490968177187c310905a816b02d47f0923b0dae3764186871501760bdc10d8277059502ee0809278816b3f8491d86d7074e0c3437a850d04ca0a8a047ceb91725022e152816306d1021604580850d2a17bc042408b8006065c40b87890dce235a042c08f128e25043678679010a022c05a88c1035e1d1c3c5408581160214439408b810a023c05d808b110a000c43886e70f122504046c6cf0cf21e2a045c08f1282022c04681af0e8a488c37383a10766396400188ae8177021405a808b10ea000c44a86e70f1a1d2c07e8850811f021443f808b011a023c0d787452446391446b408f816a238a042c941016a0212044c1371a29021e09b8cc8810b021405d808b0006021c4449431110d021e05d888a810b021405d8892810b02ec04386790d9e023c82080891cb23b6c429808501e61a3c03c40f387b2308c45440898d9e19e405d8085022e02240468e5910a6079c1ed838f1ebd023e05d86cf0cf2022c047808d01e602147ff40f3817603cc08bc6cf0d46196c0de81bf0d7103ce3678679011e022404680851ec102ee47f8025125d02d605a8941002e14ec05d889d10b607d443c8131023a232205dc017017603cc0fa887081e7005c05d80f303ea2102079c017017604dc08e81f510e502ee05d8749227a1f5c0cb8139108d02ee04580891bc6065a05ac0bb016a2504001808b123604fc079885b0a6e217c4dd84f50aee490c3f387c122ba045a079c13f028a023c045814721aa154404481490a7e245c707925f01e621ea0a4c5371205051e3f387e90f821e3c3738ff11272051c46585371191051e27a857722ba230a0a2c08f113a14dc44f81ed112d04fe0cb808f011637343f4878f0fce1f5c86d86e71099047670886e6817702d449589190176242c27a808b011e000c2a981970fd21e3c3738c108177005c29b81971992218c09b8e08816b02d405d894081e706cc45a40bb800602ec07941179fe224e2079c889155e231a05dc6d70cb603cc1d6819701160224373878d0e96378c05d40f381e624a408b89030dce1e3c4198537128e22ec5a88912822f1b5c32d889d0a6e045a079c6a5010e03cc4814117915e227c1d6805710e103ce29b80b8816b022c0448003016a22b446d86e70f1a1d2c07988811bc6241c32f856322362242079c93307521b4c5e540b5800602d44438aaf113502d632d86d3075a02d405dc86f155e21da05ac6a5011602d42b18e91108a222475b80fc816b022c04480bb036202d43a440bb8272223455788f6816b1f5c89e914b066618dc287925f1165029632f854680b70dd40cb4055800e13dc29b80f328061d6c02d80bb0ae204bc07981cf0162001c02a8337017615c409780f3039e02c4658405580aa02ec2b8812f01e6073c05284f72806001c306840f018e183c1d54055817615c409780f3039e029405884f72806001c22e8fe7016a0154306840f0755015605a80bb0ae204bc07981cf0162001c19b857101e613dc05d812f039e02c4a01875b0a6a14dc02a84e30aea069a02dc2f5017a016a079c055000e)) (q (ReplayFast.packedGroup 6 0xc59d8b1d03ce29fa04fc09f0cfa05e404f85370cfa000c08a80a521f62cea052c0a500823a0c10b87f7023a2e6208ac09f0cfa05f2052d0fb14c9027e052809f022905e687d8cf2822b341451e867902fa341433c811521f62eb208acd050cf201040b08ff1072e43ec08a8cf8814b01040018b331746335c52f821713b5027e0018197014a027c0bc81311456203c51a41798af601047f882fb13cd027e04f899122961dcc8718b511341027e2bd866f008205e4515816122961dcc3ee852f08b6027a0bcc7011c4a1fdc3ba825516c10296001819714c62eac4f1831923c21dcc3be80d91821027e7f88a668013027c32e865b014a17fc14c82850522171400440a582f2027c039865d0cb61c5477f84991cda38fc14681ef014907160e281808013027c00487151ba238540028c2f1ad9071608e873282f307140bc809f051a1c5400486b505a2197432d8ae0838b05e404f80090d661ad4356865f0cc2023c146824b049e486c38a829905a2071431c424f8cbe023c04f80730cba19847e28ccf13f62d3c5e0813703021cdc92c424b8c0205e487383b3013e0a34080804122061c5400d82990502092c26c85f5001235fc7138ddf1bf6097c6d7424b813e002431d8643069e3f143b68382838b25cc5668137151104160828d4c82f305e471c8041038a11bc71941c58012385404f865d0cb6071471f4179813e002470a865d0cb605e40e2c2910bfe374414285c5000a30bc38a8d6c82f3027c0bc80cb1c6105e671f804108d638ca04fc04104d6092c0f780090cba196c32f809f1aa634dc0e28d47049e0a7c69985ff040e1714a108c2f0ec2349493e844f1a96353c25c841b02f1093e04f81ef1aa6352c237941e838b07bc04f8d5308d2352a04fc1ef013e071472b846d1cc907160f7809f1cca11cc73f81c5051e38e20e2c65d0cb607bc73f85ff0b8a39941258df504d6197c6ed9423185e1d846bc927d089e39cc20d84bf02f3150c2918466813f092c2388def08e2027c3cb828f1c65027e135824b03de002432e865b053e0a6c2ff82730b8a11c4004942728461d6491591c724261be494f8f310cba197c33083f5104e027c6c68d7302f2113c6d28e61246a12dc73481c51c8d092e0f7824f04c20944141824a84e7263c6ed424b84960102127c261049d09ae0f780091c4234f470d826588e20102130c00904c207bc3128e2084c3098431481ef02363992130c1ef0c52354a127cd5b050635020f7c65b0cbe287208dc4730081040e23c8040818311b402040a580821acc32e865f1cfe356c2348e5d088e0fd4402805314050026a1580c100120c4c13d827f1c7e2154130830b014a35041398dd1007a040c2e285230c7e38cc762883522ca38e2060c0a504c218fc31d80410236036c07282650182179a08dc0090ec600240f78286814b002432d8293023607d4052411b8d66197435a86ad0cbe19840a7811a820718ec3568388801309841458ee7085a002413f8265001209d402040c1852a093a004c28b04c23b9c2168009062a040c060826b0082248471f8e3908f63502004c63f0c76039c00440c1885a3b9c31f863b0216030498b8314851709ac13086ad051624fc0f183071d0218241f1428b851609ac490428b84c21ab43e3826b1c5a196c0c78bd8850f196c052426b84d605b407280d704c2190c13787ed283509ae130863f0c7609bc020826b0bce09d614a8297049d09ae359865d0cbe042c13280db117e139a132c63f0c7603042f5426184c2196c32e85fe84c3197432d826112f2098413282750cb6037413542758cb6197424c426b930e3a22132c65b0cbe098432e863b0d5a19846668b4d189e215c4fe42618cbe023c2f780dd1d121974689865d0cbe023c5064251a85e0102127cd41049738e42388e3281b319bc1e191488083036402040b9800602e2123c6a705e105262c7861d175d01060208c8481b3052464085a915fe2ada020cab700820bbc0a4404192e203640208ab7048e1dd40a48c6319022e145258867271e10fc6344247905a03641258b852616309a06cc24701b10106123804101b30d3c00180d9032d0106125866d156e091c2e28b850006065c0a484f300820bbc61340418b1e010411382ff08a2318a125cc89048f2adc0a48c810d9e096c63141b5a7364a720a4cc87048e320455b89710292320463181e7036a063a117d21d045e22da123cab71902321c0018247170a318c0128a4b048a31a40038544848f000c0cb85ef243a22dc6318227025a00943fd8a4b048a31a20dec1db0a4a06f210bd1e125723a0a047c2170542207c3dd808f028e33247418c68828f000c0a38247032e3d744ae4247800609167688196829b229412941478006053403f807c811f023c11e82170d4615b43688ffb1902023c001823d0d4615b43688ffb001e051c1d783f5088e4cdc0588e0a828f1a8c047856d0da208f47fd868d00060ebc122800f028e1e142ff8fed1006136c492871526ea382a122c56d24c908fe0018a7e847b000c0a640c3844e030a047c07d0da2042411e80030d46023c1d883ea811f023c11e8390811f000c11e8799044e023c15088170eea252c19a408f811e1e6211ec1090006085c7e28fed087204bc80f821b039a245210dc56b117d073641f86d112a63d14007878518ba02a46dd81cc811f) (q (ReplayFast.packedGroup 6 0x6020a1c6d50cf24dac07fc38f1db6050c3b285d50a7219e42d180410daa284c45c80ff050a17240d740ff828619547a285390a7619e41bf8c4516260fd407f41438a7219e468086d50a76013400780030d46050c1c78a1311720fd49e1819f06d61d6c11841438d46000c33c853b0b46050c1c780ff8b4601040d786c70e2a013436a800310a614ec573894b1812410450984ad01fe259409b8a7a828701040ab933702a206ba026c04d02860a3414887648287168c02686a3001e14e433c853b03a6010436a859d028a06bc12180a9888e017c1fa8158809b0134187804d0b3a050c33c86d50d9602a41fb83af1c6d050e020853b0daa050c00c802d0d8e069c22484e7035d069e12d821a828719e436a8026809f013c020404d809a19e416585390a76214c00786a3034d03fe29d8ccc81531a8c6d6404d808202a42cd85390ada15ac02685690422050a054c0a90a7614e438a821101fe07e2108c00f0cf21b542fe8a51018e002414f41f980821c540a1c447035d02a622880a90286165c0fc420b8a76256207fc0ff04c6139a004c009042907be00484ec8117002404541a78012069a0eac00903a9074e00485e2838700244fc41c180120eb20d4c0090539067e00482c4832700242894185801224f20c0c0090b7d05fe00488f282fb00241084179801236020bbc0090bb905ae00485d882cf00249f0416380120aca0afc00921e1057600492e882b70024663415780124af20a9c0090439051600482c68287002488d413980121ae208ac0090cb103ce121805a80ab016c0018055044e090c105405b80aa0e4c02d80f302a60aa4777896281e701541c9805b004a08f202dc05501e6000c1c985ef032e016c1178b6881e7000c0798197173e296465289d481e717bc0018197069a28b44a288b680d7159400a4055831e2b7c00b822300aa042403580f3002e01043de9157022a205c3ba87b4822b36dc00a9157102e1d1c08a856f09f215640c18a7101fa27da08ac10912b22aa48ab88170eea34d415a405580d61a342a380550a8901ae0fa80f3021217bc0358bc114e60c643359163026227ea035c0090bde0e9c0798a71053a005408a879d116e205c098878900d6268208ac00901e629c41d3822d053a00542b591190e4217bc5b2818527de371c14c8db881e7005c5a540df8cfe1a8206cc04101e6138c56b40b38a22010204fc5f10081005667d8ad9002a009465040238ae607c40a1401593d2010400a80d919fa036400a802304862b6a011c0d9002a008c06f8003194615a44bf843f0ff6384c05985a504b5005653481150262008c2c883f9013e17a41cf8da70d2632949ae8ee505b2205c40a881f063a0c7c3a387dd0e6a05fc0c0817b078e01d403b81d90352064c39e874123a647ac00a83c50382059c22983cb0b0a18c204fc09f18810456001809f161a008c2c880d916820fe434988210f4a045498c8d0514fe1b441048b3a822b000c58140df94d2036400180230b22027c10f8115161a2d0459383f9011e037c3498d05102e207c0cf8e550e8e1cd40d6817b03a6044c9a48192822b03640b18d0281b30454011853b01b2000c0a78539013e04e434f814519760474399817b0302055c039838f17460c6477d842f08f20f340e14145813e000c011853b029e045406c81390b220574032807500ee0e3c0a287330f3e1f7c0bd816102b6057c5bb8b99145645549488ee90c5e13bc3e987db0c6a0c743a681ad03261cf43a191d3002a1e6c2298431084214a4260858b03820ef41f6415d813e000c011853b029e045406c81390d3e1b540c087331dbe051606c877522961b7c9488b9882730f349048eb10eb62b9a08ac003004604545288b3a822b000c08a8b331432008c57b81610a762c9c10f8ee1240d045629c8022814b0ed43d1405b8bde50443fd4023813e310402d800300462c0c0528d0518ee13ac26b8b410d9e2cec3d183b514262bda052c02300062c0c59d83b910222cf40638a7e8047016c53481151a0a31dc26b84eb004616643fb87750d9e029450989e923c22ec2052cc07014a0952011ccfd181a2b6c651802309ae09541148778822b045409c8c0d15423954768838d16c22fdc0038c0082730ee46d98899027205142618adb0046328a0a2c5ef1a0504e604f8cfd0542063a08acc0b06360ee40da8be10662089c4f293db13cd016e6798003032e027c6088c3f14c6045468289e3013e30fc001819714c6304409c8bab0262016c3bd8ad510420a8464e8cf70d9e170208ac3b9022904e61da811597c2278a04fcad90272000c04f81e7163a0454681813903ce1e6411381091a0a19940ae409f813e045468181091a0a3f140018b3b180e29947298d56827333d4020809f022a340c150881f0f763a0a08ac09f0dae284c67d40d9826204dc5294023825a04e40118cc4813f027c68180d90006045450c8245164d04560b180d9822a03642f78145004604b44b888b7176105163cc822700062c7490e8b8e822b045402085f5047e2a4450483391585045606c80030bde2a441178a7e81b32eb42f780031676299445b80a58262279204fc09f0a76029408a80d919822eb457989e4822b027c29c8cda81b3027c29d8177014a04545298b99139e0c648f087730efa03645fb4115813e14ec29c80a5028a079c0b58968814b) (ReplayFast.packedGroup 6 0x3f623a804081e711ac02040af89ae0102055c45b008102662a490e8802b156400a40958ab60052047c55f0029022e2b3801480ff158c00a407d89fe0052030c6a50029015e99d818680ab002417640518d46110a019c6a302a611f2008c97100a2015c008807d00c20ee4019805500fd00060008d1c810700044af407f800229da03ec00118b101860008c1e80af000469140318002016c0f38d18802300040198c1f0062000402e83a700a2250c60f805719a600cc53b8003032e27fc65b8d1903522c842b287f9002213fc9b8877902861d2c041815b1aca27f40a783c1030603f202bc00102820004028805d183e348c53b80611a1e015c67780071792010400b8197042e27f2030c00100ba158c352840d1a3101460008051183d01760008aea80a300044fe80010006065c18d803300a2316453b813112a20ccc00a87790e9606b40c1925f0002014462c86d3006629dc00181970d462f243808cef0d0620048ce9175099e07bc24940518002012c0288d0f0da22bac12d8cb680a3000460f8003032e00cc53b805119a627fc0a5937109e20efc8e48775002a060c677879f1cb616bc1f6405180022bac02883c880b7000465b405580022f844fe404b80023462019c001028100c6000801514ee000c0cb895113f900460008d231a1e015c677400180fa063c00882a1102e1dd40008094802301f4008804100fe000400183b1006205f42758d0a806301f415088210f4a00045718aab00ba2a8a008c2a1102e1dd4047800180020d543cc400180b601fc02a8031272e169402d805500663f14000828f00960042000c07f00fa0f3400080330082375c5bd4001800200cc12182248003016c02a80330482000c03f897f0ade022c47a8c370062090c9cb823300c200042a682790d123bcc95a81cd26520ecc094408b80b600cc119824100fe0154018824304f20a4405e9397000625fc34685ff12623cd411a813f019d018613c805500fe1a343af813d0bfd00ce02d856f01560154150881d0f563f1403f8031008201f4019808b00c2110405783cd0965022e9a9890f11ea0d24496406180b60154055803301e63f1434685ff00c237c437e8011802226ca030c68d015600cc2ff8061220a0a7a030c03300c202ac1124061a20a0184001807f00b625fc02a826717fa00cc0558fc50dfa16cc045406180fe010403e8df104fe09ec1e68b7a8067016c055805500fe000c498803300c225fc61b406180b60154019832b0caa0a84055856f126209bc344881d0de23f14346801f088202bc0d984b1096617ac26982350c02256c31582ff14f900ce02a80ab12621a3401980af0366016c2b784410966138400f805504de1a2403f81091d2a018427c82f9279500ce02d80550d1a06cc001807f12fe02ac03e826f0d120a8440a8031028e115415880150342073401981290c5a02642958166828f016c02a868d0366000c03f80ab00fa09bc3448031039a04fc0f68129013219a40a381679dea29ca0a3c05b00aa1a340d9807f09fa0734018807d01561a24137813f03da04a404c82a1102a14ac9e5801482530a8440a8fc500b604a422e80150a56339209fc07f00fa433c469412980fa3142019cce50542205400186690a5600ca079c5a501e5042602d856f26ea2bec58587151d2903ce02d805500fe00c49cb40ab80b6015403f80310d1a08242d2854480ff01f4055807f00aa3f140018c4d032e2b7c21d8c1481cf283468940c389f20052055c07f00b601547e28003015610fc1138237049200040968fd5032d01fe658807f1581025602d8003027d01f602a82a1102e1dd403e805b00062a940738ade811f000c061879880fb015403e805b000e3f140848003011e089c120809511a222848ec8936812b0e2c02d8007000604a488280bc811f0e2c1d3830d0006025409486450ca20b2445c837a80fb0e2c53c405b847a01f412180f300b636c41c58a6c80b701f411e814702ce090c02d88210f4a207c39a881d0f5a205c3ba80f3069e17bc0638971011e30cc0c08015033e47bc1998635063e2ffc5fc8303130221f441d817b077a16040de419f847a01f403f80031291060611e807d0412023c34686db047a01f403f80f30d1a11842a1416793aa08f403e85ef00fe25c41a6895c80bb447430e805c827f2a94073c23b032d02ae09f8393035646bc0f9408196160052000c56f26a6000203cc1c1002901be2ab801480d3117400a4023869e08ac5f9401380260ea418682c924e60b4405584510d461a9c0fa8023088601a420982f30fca485a034c7310d521a94322864f07160fec040806f1ca21502011c01307520c34164927305a202ac2288729017a1c6403482d70d4a0f9c1fd840501021c4424a9221255e059a009c6a70752004c144827723620a3420981f1072a0a441ab8078802702f4352824307f60204020801305ca183c3954013861a0ea404086a503ea004c16682af1c46039c6be80230929059e25a81ba828731e45be40ff804a3242041cbc9183e0f0c691405b8542016a026d08120fa152c800400f8e2a020c47e84b28013002433c90fb01fe1b549b5400981fe19e468085390a76013400780030d461b540a183971fe207dc004818102ce018c7b88230830316744298edb0cf234041ea85a303ee003c53a84ab0405056677e829f05c6)))) (q (q (ReplayFast.packedGroup 6 0xc0cb8131031e274c4b380c713a1063e0078c33036a2682098c011001e05f40468c331f8e04c40c7869f0006053c0ce8b9d0156027c7db419d80221b541f78b9a831f000c0a785231c923dd47ce85251f3105f6008838f02fa296c001814f0daa1fac52889d102ee2ca20bec08d0a4614fa0bbc011001e002409888191c6e168c30a8f9b10460a5c05c408d801e0044619808d025232f45cb85fd071e287c3b28ceb197e06d45fa4129801e2bc4008408d93aa003c0088c330252000c5928fc723c232fc3ba808c825702bc3d141298242003c6648c33000602bc3d18599076a1fdc3ba91e11601048629c8010802f0e3c008401383fa003e00883970026004436b800f002e44c42fe80af1a15004e00880130dae003c00b91310bfa000c4ac814f02423e6a093c129031d04862d1801306c902d680a901301823b7203ccfeb0021004e00883a90026080c53586d70d46141c56f404580a23bea009c01700f2049c02280b5024204ac0098ac88257004400b898b191d02d60938079002207d405a89f702562f8c2bc811f1446271205ac01312dd01e603c8c21002201144c58011070a0c6c00b86d7199a063c8dd80b4824f07d460881f5024e07d44e081f500262b72093c011070a005c66486d7031e049c05a412180220e1436b8137031e1ddc05ac02102ed011600884df016a011403cc9cb00262bb2022c011016a01142fe8011002e0e1436b8bc1199a451403c40b58022011409081f5002e02d40a38ff102fa33246658603015e425a0bec385023a1fdc68585950af204aa0a3c5fd002102d600880450bfa27da022c011008a0ea405a89110ae62b02093c3850006005c02889611991048600881f103d607d41d480170dae44c429f84e309d21a5c2b984cb024e04840be81cf0e2a051a0bec01103ea005c29f81f109c613a42b984cb024e0ea49ba814783462442090c0990a060484299402b900a00aa095c0110dae01e2009c0110dae004c0af40b99d6209947cc407d8af201f2048c0af1445021e008867d0a6501460438196808b0044322924e802f00441cb8011008a146c28f81470a761b5c00b83a7012201444d98df327c6376488b875b03c61bcc019819d02b5014602880108123024400840178022005c048c1470a760d9200bc007008a051c00b80b9025610fc048412b92d6051c00b800715022a4c5058701159d02e60088147131602e44b583850262282a05cc007008a147c7cd8d891f3202e413286c71d6102464b28a8d14f62af43808a04808b011404883a715bd024600880910d2e43ea022c011012204ac14b869f028e14ec36b8045082504ae00881470a760d9400880910d3e02ca074c17d21250246008924f0c920e5c7f881470a7603a4926839b016600444e691170eca1854a0b8069249a0e6c6f8827d0122007c24880bf006202bc68640e98022051c29d89cd249e19247f883971fc21bd409580e8828f00441cb81468207040c0798f2482b3056408480fd027a3c720acc1591e46010479441a7a18a030479741598252099485c4147802215c41d486d7028e2024350414780221b5c34f8147274901360ac804c834306847908f2d00823c9a0d0c1a10252099485b41a1a17603048614147834215c4327852103e2051a0d0c0110ae20ea448881a10d3e07c403180bc834300442b883a90dae2024927419f828206047834199833206060a08181211906667878f07000205020c7c137038900d60088035041d061e008867b0bee4a620bec17d25aa27ca0bec57f02f90606084908882b31ba4060815882fb15e44ee417b8bf60042061c66f0d8615fc0344033818600ca035c06b012905de1d4808b0271059e1328d1f1f31056e01886e904ca056684590030a96421a0a0c141023604f4785414182823c3a0a9c05d1e0a099483d405d808204a4783404b80e23e5a003c537000e012a02dcebb1f7a046c7d940078a6e001c71a805a800f14dc02e8243000e054c70986471e79054e29b805a800f1bac29b8006829727ac11082b6800f001c02e404fa0fe3c2c06090888063013c8484015822e0052007c00f006201720a3d375017900c6007803081073de475282651ef5003e29d83970006020c00785fd028607d40a7414382863e7a007c1f5001d01c675880c11f31003e29d83970006020c0a781431f3e003c7cb81470b4601c20a3c0411f31003e29d8003029e0e5c04181431f3e111c2b58f990b4601c41328eb1001e018a0a1c1431f2e3e6408d813d1d62032c7cd414381e63e62041c1f5000602dc4a581f5000602dc04181d712b1049e03e806e816f14ec008404fa126152c8024035806a3fc40fe4035818e15c433d843f087a111442a85ed19064a647538f51006a147c0278127016e1ac41f7404f82ee1a9c1f74001809e00047f881c680ff3c6408d90a8809f012c00080c700b900ce03f806e800300cc0008c5b093100ce019800110aa17b404f84e3087e2eec1238ede8067000442a85ed069e027c1cd84e3087e000c5a485150a3e14dc67580cb13ea05d40b087010e2e013c0a18d170cf206643678a6b006605620a1c003169233ac18c8d090af63a7473c83bb072e312a000c53b013e00020a0c265212904fe2a186d50a860cec350404188d2010209ec46f008104a623b804080ef01dc020407580ea0102084c47b0081) (q (ReplayFast.packedGroup 6 0x21e00e801280fb01f404340a189c6047c01440778426344200ec077016e000c00e81d9001204cc09080a1028604340fb4143800602dc00e814f0012050c1a240a1816e000c00e81d90142002420e81330242080c00281e3003a00240fb42038e2a000c3ab827704fa0b2c4a541f7828641ca0f1c7cd0156173c91b816283b304cc00180b7003a053c0048f950287439410c41338006002405b801d010a053c0a18f75026602e42d1802882671c540058291052e0a147c08f8d04be0012042c41d01420eec0f18196803b02dc09080090322000c03b801d03ee02140998147288e111c0af93c30b4600a49088203097a0762101cb6f0fda260a0ecd07304ca3c0a099c01d0b46067a078d08320f6046c78240858b4602cc00ec75b003901de05b807680db010407e8fdd1ed2422c84681d901e21fc425d82850e0a0214002401d8d8e002409d801d052e37c400d81330b4600a40e8801e803b168c90d87151476007200fd071008241ca00ec029003a002409d806d20e203f44e1814720ed007638a86c70012441400e801b003e086c53e93f70405086e004813b016e000c10d8f9514f604dc55d421b801212f2109c6031a19080e09d800f12e9079e02987151405075683d80631e0d0256872809481cb07540728202801f003c0f38b94841715dc2bf8d10811b023452b402b828e08dc01541a782fe05ec7534103828e084a008c0110206069a008cf1f217a046c85a400980120042011c20b0021003e007802281bf037c00841ff83fe00420d8c1b10021086600788d2842f003c1e64215801e4cea108c00f0801072e0e58010838f003c0e3420f91560042076c00f01d9083657f801084130fbc0084207801e149a102c00f0a2d080e364801083fb003c1a541f9801e0dca0fbc00f064d07d652d801082d305a400841f3919a00420f8c00f11d907be0078aac83db003c21641eb801e12220f3c00f0455078e007863283c3003c71b41dd801e169a0edca130021075e007881883ab003c3e241d38fd600420e8c00f153501b6007806c839f003c58241cd801e24020e4c00f27b9071600793d48383003c9ec41bf801e433a0ded041002106ee0079038836f3b6c00841b590ce00420d9ce59002106be00791f6835b1d9400841ab801e45c20d4c00f19fd068e3858010833b1b3c00841918daa00420c7c67f0021063633e801082ff19ec008417d8cf200420b8c00f189905960078b7e82c7003c61d4157801e30ca09fc00f07c104ee00783dc8263003c6234125801e0c5208cc00f1355045600789ae82271a7c00841118d420042087c00f16f1041e0078b8282031a6c00840f78d3a004202dcce90af2337a021c0f700520a047c5828d1f0a081c02d8f9305323ef438a800b008619dc7d94043808651da07fc5970021016e0148293052a016a07bc01100521a7c02d40e984b6271a062c0ff19990296052808d145102965c58025151d015e007810700ad02560078d6e80ab0154853401580220e3c6d1801480ab0044014869f215e03cc08d90a10eb63c5a027c00f189500c651d805307ea511c67691f28053003c00880290006013c7cd8055006207f429c8077021a4222018c011006202542fe80310052270c3c9896a812b41fc84a80f3211100c602a875b1e160694014820d1ed6393c0e481b7006101de00885390bf604fa02ac00f0022013c003853b012a0204059805500ed0256008800f012a422429d80070a16013c7cd80290a36031434d86970eb63c2c01d81fd034a040405589f1135e03a4802811102761c740c88725040a1bfc07b8fdf0f2a029487a40f7801e07f481c933b22e238ec014800301ed040600781fd2072069499d91711f3600ec003850b000600a471d80e9200a044409d871d03221c9437f81651fbe03de0f0927f1bda05fc82d83af0432503c80b40e99c7603460dc8138812b02540bd80c5a1121d6c0a04095802214ec003804f01021b8403bc02901d1013e0018e3b2112013c0338075a43602ca033c93b00ea2f32027d21b028100a60018e3b00ce3c2c01482bd009e24ec5e6818100eb004434b85b502ad00c601880948053004400781e1005214e499d917118463dac4da905b000e004c0d2867d00ce3c2c03a80771c7614c402781810d360314223815f013a07540b18705202e0aac82740c58022019c78585fd030100a6007801103c2019c7858e3b02e239240148125065619fc08a80c50a7607f40c0896305e10316008867f1c760cac08a80670a7e296c02785b507e902ee08c8151000e2c4c068937480cf0044007806700aa03149ea93dd03c60de4137828504fa145c05d9094818b0044033834f14b6375c38a8285052e405c7b580050472416a033c0110202031429c8e491bae4dd438a910300c63f7c80b8f9b006e41fc033810f2126076c84480f3082e131484a8285052e001482d80f7040e0b5c0ee40c58e2a0404062803722050316008800f1ed64f747ef806727aa078c83a909322e2040499d886b200a07440fe81a500aa0314002828504ee09f484a901720b603dc04d862105b206343829097209e06fc4ad8d68818b003c9ee8fdf27aa078c83a917102024cec435900502261d6c83f80c5224a405a062c353018a105c8444045999201140cb408d801e07f40be808d02620044004800316622e8438089d88263) (ReplayFast.packedGroup 6 0x848d4802e8043006c00180d702da0082017c01b031e50ea015c00d002600ac00d80030d8e00bc00381d30d4e0552017c17b0e2a006c06f88ef03f100ae47c8277030d00862fc8154801b00346eb8013001a00d4003802b0166067c01085b907e900ae01780348043000c059819f0c3216e402f944707d2094a006c03500420034017819e801b008405e8003001a019c00f400d801a00847588101017a00d40038003028e004c092815f00562a0c046813712d900ae010800d00560a6c0f8807a805700340108edd008e09fc77c82571de20b543b34021802600d40108655005600c414b871500360a140029383019e05b400581bf027e018c07d803b00ba00a2018c01b031e000c05d895680571c5400d80df0026486c0fc4021806a1c54003801b000600844cf81510056037c0fc8036805700d40038715028e00ac22380cb0062004a015c0350e2a006c0108005000e000c4cf8151052e002c01b803b20b2415c020802a8077069438a801b069e00e480a90131eb20104024818b0052404427180a300b500e616b87150a46006c1a78fb10eb2484c04d8f691ece01045e38029020a3dba005c01b069e3e3400582391f0100de094803480430a1401a8715000e006c00180df0d4e05740a881f9002500360108073006a000c006803b006e00a40cf80b300ce02e201bc01b007200fc01e803b006e0084003800309c6012c25284a3194e3d648ca915903122f32025c02100e6001c00180f1009602d40378101028e4564253814503f5003601a800d04ca00ae0178028801b003401a801b124a01cc0dd810309c600aa006c03500fa423c006802f80360b7c0d7400d80360974492908b004201940398007000600a40cf80b300a603d40808bcd288e025c017800d00ee04e47b4801300ae06940dc9059013a400c16d838680fb00d44128053099e085430b4053803624948458073000e000c01480b3179a111c03b853102da014a03bc01b1f3203d41a78fdd02ce204c396406f9ece03047b4405da0ae010482c405b8036063c0a54053803a367404c857300dd013e00d80030d8e055201ac04f006a037403b81470396423c08d813d01e63c4401480cb2109013e0578045838e00a201ac01b000600d40dd81551c7a082c02d40358a7e006c001806100d2024c0aa402f893e0792015c147033d00760ad808e8037006c00e802b02420722015c01b27a6007600d801d005606b40ce817d03d21a8c08b80ad02de06dc091816b0325007600d801d0242392200ec01b003a001c724401d80361bac00e853f025e006c6d1802b002607042b9808b1da603e468584e30af20682015c01d003600ac9e981b5041a090c003812f00a6018c2d5884b089100ae00e824311f2051c126401d803600740c8812127a605cc0ba802f01c607b456f81f304e2051c151401d8036392400d801d0392007e10380b2803b006c003801d07ea136200ec1470036073c0e4819e8037006c291801f028e007401a85a90b7600ac62d853e8057007c0a380350056061c13b819e806b007c0158243028e0074022804f00ba03ec01a405d828200a402e818103a9013e022801b0a46007429f801f0056090c0a380d30dea042c014819902a501166eb802b803e051c47c8fad00f9006e00f801b02c600ac47c8086806b042c37a402b803e090c0f7801b803e051c00d85a90b7623e40bf801d005637ac01a851f253202847f18f9f04ee0322015c02b0036007429f801f028e07cc2d485bb085e23e411b822701de1abc353801d000603648ca8185062e029c0cb80450292264a015c01b003e051c0d680c715d9006e00f801b19d6021c113824300562a540018149032d00ae00f8147035a2ba200dc01f028e06b400e804f00362ea40158ce2812b04743cf80918fee01d61f886270b3100ae00f8147035a007404f80af00523eb407d8ab504e2506200dc01f028e06b400e8007031a00ac08880f90d5e1ac48ca8103003601d40438091012a08540704095835a0a8c0f880be812306b4881827725fa02fa043c01f028e001c015807d8b8637dc360827101a6018a03ac01f028e090c0ca86c0809f007c0a38603013e072a00fc01d009e2ed4027810d003e021c03e8091177501b65ce813715f1013e027801f021a19c41dd806d00fa45ba036c01d1a15013e00e8131021a007c043807d0122013a00fc01d0a7e0434043801d000e007c4ca806d19d6045419e89f080db277c1a389ee803f043435d8087003a000c04a811f003e2f3403a401f8052004c0d286bb02ce08140a187150eb6007c036932e828739e41a286bd1e2104ce08281b6824b138c4cd410d821a06740be8087003a085407f81fc821b00740538d1081f3344427180af005102366648ac7015e00a4271815f0119029e057810c810f32c40bf817b02221ac4357801d010e029c07c80b1034e047c3c9851f0a320844923411f803a081a07cc20702f63ed407c9103026604940d482eb0bc903e60698f770eb60532053c08702fe05ec088801d0006047c26980f90286034c0538f77179a07e40a6c1dd0265050e269817b0006050ca2393c300c637dc099826d03b9050e269817f02f604442c3871502b104ce0bd800305460a94134814c81f305fc0bd81110d621abc058879325ba108c07c8b2b0421047e00e810d840e00a2085c10b0249))) (q (ReplayFast.packedGroup 5 0x605b800719c2005405b8c110276000c6888197002e0004002812d0102082c85190b101e642a2002cb7d04aa060c3b990e30185000628d8001215642c41058525000a3fa200ac971016e4a8c608813b002e344400a80190cde13d410587c3216242b4361813d148e20ba00ccc1100d2060c2ef4015821e04645e791d100d23bb43bf4005802a001200bc1130009004607b8004801705ec00280170032075c009800922f2085c0bf80b70022002c223921107ea1d6c0f08121034e392400e903f0036016422a401b8152006a00ec00502fe006400981e10012075ca1f401b800a002400b80030c2603ac0a7801b010a010c0418f55040204241328fb68037053c4a58fa90086187c7d3400b800a05fc00c8013042e078400481d700160a049614019803a00642d1801b00221e4c658401d800a006400480170276006c2d18011003a074402a804101fa42aa00ec0090276007400f813d097a015200fc13b097a429200ec13b097a427a00dc0050032168c05b801101ee006ca23844702be02c40548e8c8033006c00c80111961006600280f70032057a00dc01115bd00660d5817f0d46193481f4011841e0012006c0170009002e002811302b20042002c00b035a051c0028021003e002c00d801d05360dc40d940058016006c0c7801f000a00641fa9447001a1a8c0bc836d0365008600f80050032002c00486a30036229c29f81b3084e070a00ec00b033a006c0c7801d001a009a00fc00b036e006c005801f02d20f5c00e8610803f002c00d801d03460d6c1bc401d801606f400e80050032111c035800b036e133406a81bd000a018c0ad401d800a00641fa84470016067435181b10336057c56f4019801a002c00d8003000e07fa006c005001600243518093003200b404b80cd01b613a400682e3089a001c027801c801b01e40054005800a001c00680050126025c363804d006500360058009033a1a8c00d800303b60552002c00b0012007c00580090a7e002c0d68291052e1c540068285000900360058009026600a401080410019008600580090026404c82b81a50071003600d834f20b2405411c8f688017002c00d800d0322076c56f400b803600340c881db00060084011800d0322006c01581210ad6002c05b81db0006053c0c788b91f2e0fd401780b9008900be06581e68017000c00d80b7029e06440ed81f512b201c438a829705220a1400580048057000c006801b016e053c0c881db03a607d44e18a4f02ee2c7a010c00d0322006c0e980dd03b604840738e4302be32bc64b80ab211d0036006801b04de05ec010867311c1008600d800d04de05ec01588f1017a) (q (ReplayFast.packedGroup 4 0x4dc00281cc800f25c40048007001a0592004c0070016003c0048007001a2a5a004c0110012001c00a800d11322d7a00ac015000e00340c891551726096c5b24015800e00340008b9e802304840058007001f00345db400b800e0004006800b0f3e04745cf400b8002003400580a51735002e08e809080130004003800500160484004800d174202545dc400b8002001c002800b001a2e82005c005000e002c006915516d9002e0038005001a2ea2004c007000a003408340078002001c0ab83191df610bc0f781b502e1001e68a8001000a001c004914b0eea1e7c3bc87bb197e048403a8cc8801300048a587730efa058423f8e1f17fd001e8a587790f621dd43cf87bb0ee6438c18c92911df600140038121001202246884009824e1662003c011000a26c464d8ce904b62b4a002c00901fe0854005800d033a05f40fe4001801600040be8011001a0392000c00d000e04ec0008591001e085400a8017000a15ec2bc80690066077c67881c501d900560008591002615c4007813b00220054002857700c203440344005802e001485490b10eb603cc85140158006001c007800b02c633ac4f08ba9180a2ce41f683210cea0d644a7879f0662096409a87890ece0e72007c0010b22074400981470702003a002c07f2161000600080b703d5) (ReplayFast.packedGroup 2 0x896f00060014000819101d10016000896f000600044e380250025000e4fb8001800600340008007032e04dc0028cd50002001c0cb813702ae0024005812110220fb43d08781001e000409b815700da447c675400f800206440038197026e08244ac80c51589002e000812b00a100260008197000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37595 : (runProg 6 (evenMask 217) (s37595,get4 s37595 0) p37595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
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
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s37595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R Z7354 u28 28),(R u1 Z5 1)⟩,⟨(R u80 (R Z809 u76 76) 80),(R Z4903 u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1641,(R Z5551 u93 93),Z1641,Z1641⟩,⟨Z2825,Z6452,Z2825,Z2825⟩⟩,⟨⟨(R Z166 u20 20),Z4115,(R (R Z7745 u28 28) u111 111),(R Z166 u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z5202 u22 22) u50 50),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117),Z1871,Z1871⟩,⟨(R u121 Z3055 121),Z6684,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4570,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u56 Z1191 56),(R Z5330 u93 93),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2123 121),Z5831,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,(R Z6836 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4793 u50 50) u76 76),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1392,Z5441,Z1392,Z1392⟩,⟨Z2415,Z6100,Z2415,Z2415⟩,⟨Z3575,(R Z7085 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3864,(R Z7547 u99 99),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4950,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1680,(R (R (R Z5583 u53 53) u93 93) u117 117),Z1680,Z1680⟩,⟨(R u56 Z2885 56),Z6514,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4292 u50 50),Z7771,(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1020 84),(R (R Z5227 u22 22) u93 93),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1957,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1957,Z1957⟩,⟨Z3119,(R Z6728 u111 111),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5868,Z2187,Z2187⟩,⟨Z3417,(R Z6860 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4822 u53 53) u76 76) u93 93) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5472,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z6202,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3616,(R Z7136 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3975 u76 76),(R Z7612 u99 99),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z4985 u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,(R (R Z5628 u53 53) u117 117),Z1756,Z1756⟩,⟨(R u121 Z2952 121),(R Z6564 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4371 u93 93),(R (R Z7820 u99 99) u111 111),(R u7 Z306 7)⟩,⟨Z1110,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z1110,Z1110⟩,⟨(R u7 Z1992 7),(R Z5762 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6747,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4715 u53 53) u117 117),Z476,Z476⟩,⟨Z1328,Z5395,Z1328,Z1328⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z5990 u28 28),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3447,(R Z6891 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4852 u38 38) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1565,(R Z5498 u50 50),Z1565,Z1565⟩,⟨(R Z2611 u118 118),Z6272,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3661,(R Z7170 u111 111),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z87,(R Z4022 u76 76),(R Z7698 u99 99),Z87⟩,⟨(R Z942 u20 20),(R (R Z5025 u53 53) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R (R Z5658 u38 38) u100 100),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6630 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4420 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z5301 u22 22) u50 50),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R (R Z5798 u53 53) u117 117),Z2071,Z2071⟩,⟨Z3319,(R Z6803 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4750 u76 76),Z503,Z503⟩,⟨Z1370,(R Z5423 u93 93),Z1370,Z1370⟩,⟨(R u126 Z2377 126),Z6030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4875 u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1603 u93 93),(R Z5519 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2660 u99 99),Z6400,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3719,(R (R Z7254 u28 28) u111 111),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R Z7370 u99 99),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R Z4929 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1646 80),(R Z5561 u93 93),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2868,(R Z6468 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4199 u22 22) u93 93),(R (R Z7749 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5207 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,(R (R (R Z5704 u53 53) u100 100) u117 117),Z1898,Z1898⟩,⟨(R u121 Z3059 121),Z6710,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4590,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1210,(R Z5339 u93 93),Z1210,Z1210⟩,⟨Z2131,(R Z5838 u50 50),Z2131,Z2131⟩,⟨Z3375,(R Z6842 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z4798 u76 76),Z615,Z615⟩,⟨Z1424,(R Z5453 u100 100),Z1424,Z1424⟩,⟨Z2424,(R Z6132 u28 28),Z2424,Z2424⟩,⟨Z3591,(R Z7100 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7588 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4956,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u65 Z1703 65),(R Z5596 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 Z2897 56),Z6528,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z289,(R (R Z4300 u53 53) u117 117),(R (R Z7779 u99 99) u111 111),Z289⟩,⟨(R Z1044 u22 22),(R (R Z5234 u22 22) u93 93),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1968,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1968,Z1968⟩,⟨(R u126 Z3198 126),Z6734,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4659 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5376 u50 50),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),Z5958,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3425,(R Z6867 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4830 u76 76),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u126 Z1542 126),Z5480,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6212,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3621,Z7144,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3990 u76 76),(R Z7624 u111 111),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),(R Z4992 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1760 u100 100),Z5637,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2956 121),(R Z6576 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4383 u93 93),(R Z7832 u99 99),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R (R (R Z5273 u22 22) u53 53) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5770 u53 53) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3259,(R Z6754 u28 28),Z3259,Z3259⟩⟩,⟨⟨Z486,(R (R Z4720 u53 53) u117 117),Z486,Z486⟩,⟨Z1338,(R Z5403 u50 50),Z1338,Z1338⟩,⟨Z2295,Z6000,Z2295,Z2295⟩,⟨Z3454,Z6895,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z4857 u38 38) u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1578,(R (R Z5504 u53 53) u117 117),Z1578,Z1578⟩,⟨Z2620,Z6292,Z2620,Z2620⟩,⟨Z3668,Z7210,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4034 u53 53) u76 76) u117 117),(R (R Z7715 u99 99) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5032 u53 53) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1819,(R (R (R Z5668 u53 53) u100 100) u117 117),Z1819,Z1819⟩,⟨(R u57 Z3021 57),(R (R Z6642 u99 99) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4476 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5306 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5806 u50 50),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3324,Z6813,Z3324,Z3324⟩⟩,⟨⟨Z531,(R (R Z4776 u22 22) u76 76),Z531,Z531⟩,⟨Z1376,(R (R (R Z5427 u53 53) u93 93) u117 117),Z1376,Z1376⟩,⟨(R u126 Z2386 126),Z6056,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3522,(R (R Z6994 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4879 u53 53) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R (R Z5528 u53 53) u93 93) u100 100) u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2664 u99 99),(R Z6412 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3741,Z7263,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R Z7502 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z4937,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u80 Z1652 80),(R (R (R Z5568 u53 53) u93 93) u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6488,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4247 u22 22),(R Z7754 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1012 84),(R Z5214 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1919,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6715,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4602,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,(R (R Z5348 u53 53) u117 117),Z1222,Z1222⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5849 u53 53) u117 117),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z623,(R Z4805 u76 76),Z623,Z623⟩,⟨(R u84 Z1431 84),(R (R Z5458 u38 38) u50 50),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨Z3606,(R Z7121 u99 99),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R Z7592 u28 28),(R u65 Z32 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R Z4966 u93 93),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1714,Z5609,Z1714,Z1714⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R Z4322 u100 100),(R Z7794 u111 111),Z293⟩,⟨Z1050,(R (R Z5248 u22 22) u100 100),Z1050,Z1050⟩,⟨(R Z1975 u118 118),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3203 126),(R Z6738 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z452,(R (R (R Z4680 u50 50) u53 53) u117 117),Z452,Z452⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5381,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z5968,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3432,(R Z6881 u111 111),Z3432,Z3432⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4834 u53 53) u76 76) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1547 u93 93),(R (R Z5484 u53 53) u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2548 121),Z6232,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7152 u99 99),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3999 u76 76),(R Z7650 u28 28),(R u65 Z64 65)⟩,⟨Z910,(R (R (R Z5008 u38 38) u53 53) u117 117),Z910,Z910⟩,⟨(R Z1764 u100 100),(R Z5642 u50 50),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2960 121),Z6596,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4400 u50 50) u93 93),Z7848,(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5281 u22 22) u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2024 u99 99) u111 111),(R (R Z5779 u53 53) u117 117),(R (R Z2024 u99 99) u111 111),(R (R Z2024 u99 99) u111 111)⟩,⟨(R u126 Z3293 126),Z6759,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4738 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1355,(R (R Z5408 u53 53) u117 117),Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),Z6008,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,Z6900,Z3489,Z3489⟩⟩,⟨⟨Z705,(R (R Z4862 u50 50) u76 76),Z705,Z705⟩,⟨Z1586,(R (R Z5510 u38 38) u93 93),Z1586,Z1586⟩,⟨Z2633,(R Z6362 u28 28),Z2633,Z2633⟩,⟨Z3696,Z7225,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R Z7733 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R (R Z5043 u50 50) u53 53) u117 117),Z969,Z969⟩,⟨Z1825,(R (R (R Z5676 u53 53) u100 100) u117 117),Z1825,Z1825⟩,⟨(R u57 Z3031 57),(R Z6652 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4496 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5313 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2089 57),(R (R Z5813 u53 53) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z6819 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4782 u22 22) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1384,(R Z5432 u38 38),Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z7011,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z798 80),(R Z4884 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z6424 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R Z7272 u99 99),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R Z7529 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4944,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5576 u50 50) u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z6500,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z247,(R Z4268 u100 100),(R (R Z7766 u28 28) u111 111),Z247⟩,⟨(R u84 Z1016 84),(R Z5220 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1923 u117 117),(R (R (R Z5721 u38 38) u53 53) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u108 Z3107 108),(R Z6721 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),(R (R (R Z5359 u53 53) u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2171,(R (R (R Z5858 u50 50) u53 53) u117 117),Z2171,Z2171⟩,⟨Z3388,(R Z6853 u111 111),Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4812 u76 76),Z632,Z632⟩,⟨(R Z1443 u76 76),Z5465,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6188,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3611,(R (R Z7130 u28 28) u99 99),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R Z7598 u99 99),(R u1 Z36 1)⟩,⟨Z895,(R Z4977 u93 93),Z895,Z895⟩,⟨Z1743,(R Z5619 u50 50),Z1743,Z1743⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6550 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z298,(R (R Z4354 u53 53) u117 117),(R Z7801 u99 99),Z298⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5256 u22 22) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),(R (R (R Z5749 u38 38) u53 53) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6742,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z459,(R (R Z4695 u53 53) u117 117),Z459,Z459⟩,⟨Z1320,Z5389,Z1320,Z1320⟩,⟨(R u108 Z2274 108),Z5980,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3441,Z6887,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z4839 u76 76) u100 100),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1557,Z5493,Z1557,Z1557⟩,⟨Z2602,(R Z6256 u28 28),Z2602,Z2602⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u76 76),(R (R Z7690 u28 28) u99 99),(R u65 Z68 65)⟩,⟨Z935,(R (R Z5017 u53 53) u117 117),Z935,Z935⟩,⟨Z1771,(R (R Z5648 u53 53) u117 117),Z1771,Z1771⟩,⟨(R u121 Z2964 121),Z6612,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4408 u53 53) u93 93) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2048,(R Z5790 u50 50),Z2048,Z2048⟩,⟨(R u126 Z3306 126),(R Z6772 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z496,(R (R Z4745 u50 50) u76 76),Z496,Z496⟩,⟨(R Z1363 u28 28),(R (R Z5419 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u111 111),(R Z6020 u111 111),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3500,(R Z6949 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4867 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1598,(R Z5514 u93 93),Z1598,Z1598⟩,⟨Z2644,Z6380,Z2644,Z2644⟩,⟨Z3713,(R Z7248 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4083,(R Z7740 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1000 84),(R (R Z5053 u53 53) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1834,(R Z5686 u100 100),Z1834,Z1834⟩,⟨(R u121 Z3045 121),Z6668,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4518 u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5322,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),(R Z5823 u50 50),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z548,(R Z4786 u76 76),Z548,Z548⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2404,Z6082,Z2404,Z2404⟩,⟨Z3569,(R Z7046 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4892 u50 50) u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1637,(R Z5546 u93 93),Z1637,Z1637⟩,⟨(R u84 Z2696 84),(R Z6440 u111 111),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3760,Z7285,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7355 u28 28) u99 99),(R u1 Z6 1)⟩,⟨(R u80 (R Z810 u76 76) 80),(R Z4921 u22 22),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u80 Z1642 80),(R (R Z5553 u50 50) u93 93),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u56 Z2830 56),(R Z6456 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u84 Z179 84),Z4116,(R Z7746 u28 28),(R u84 Z179 84)⟩,⟨(R u84 Z1005 84),(R Z5203 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1893 u38 38),(R (R Z5696 u50 50) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3056 121),Z6688,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4575 u53 53) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u56 Z1202 56),(R Z5332 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2125 121),(R (R Z5833 u53 53) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,(R Z6839 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z599,(R Z4794 u76 76),Z599,Z599⟩,⟨Z1393,Z5442,Z1393,Z1393⟩,⟨Z2417,Z6104,Z2417,Z2417⟩,⟨Z3578,(R Z7088 u99 99),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3866,(R Z7558 u111 111),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4951,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),(R Z5586 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2888 56),Z6516,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z285,Z4294,(R Z7773 u111 111),Z285⟩,⟨(R u84 Z1021 84),(R (R (R Z5229 u22 22) u50 50) u93 93),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1961,(R Z5730 u38 38),Z1961,Z1961⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6729,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4648,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R Z5371 u38 38),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,(R (R Z5871 u53 53) u117 117),Z2189,Z2189⟩,⟨Z3418,Z6861,Z3418,Z3418⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4824 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5473,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2498 80) 108),Z6204,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3618,(R Z7138 u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3982 u22 22) u76 76),(R Z7613 u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R Z4987 u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5630,Z1757,Z1757⟩,⟨(R u121 Z2953 121),(R Z6568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4375 u93 93) u100 100),(R (R Z7824 u99 99) u111 111),(R u7 Z308 7)⟩,⟨Z1114,(R Z5269 u22 22),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5764 u53 53) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6750,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4716 u53 53) u117 117),Z483,Z483⟩,⟨Z1331,Z5396,Z1331,Z1331⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z5992 u28 28),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3449,Z6892,Z3449,Z3449⟩⟩,⟨⟨(R u80 Z690 80),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1566,(R (R Z5499 u53 53) u117 117),Z1566,Z1566⟩,⟨(R Z2612 u118 118),Z6276,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3663,Z7172,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z88,(R Z4023 u76 76),Z7704,Z88⟩,⟨Z943,Z5029,Z943,Z943⟩,⟨Z1789,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117),Z1789,Z1789⟩,⟨Z3018,(R Z6632 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4455 u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R (R Z5302 u22 22) u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5801,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3320,(R Z6808 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z514,(R (R Z4768 u22 22) u76 76),Z514,Z514⟩,⟨Z1372,(R Z5424 u93 93),Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6032,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,(R Z6982 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4876 u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1604,(R Z5520 u93 93),Z1604,Z1604⟩,⟨Z2661,Z6404,Z2661,Z2661⟩,⟨Z3722,(R Z7255 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,Z7372,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z4931 u22 22) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1649 80),(R (R (R Z5562 u53 53) u93 93) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2869,Z6472,Z2869,Z2869⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4203 u22 22),(R (R (R Z7751 u28 28) u99 99) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1009 84),(R (R Z5208 u22 22) u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1899,(R Z5707 u100 100),Z1899,Z1899⟩,⟨(R u121 Z3060 121),Z6712,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4595,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1213 84),Z5342,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,(R (R (R Z5839 u50 50) u53 53) u117 117),Z2136,Z2136⟩,⟨Z3376,(R Z6843 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z618,(R (R Z4799 u76 76) u93 93),Z618,Z618⟩,⟨(R u84 Z1425 84),(R Z5454 u38 38),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2425,Z6136,Z2425,Z2425⟩,⟨Z3593,Z7102,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7589 u28 28),(R u65 Z29 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),Z4958,(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨(R u65 Z1704 65),(R Z5597 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6532,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z290,Z4306,(R Z7780 u99 99),Z290⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5241 u22 22) u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1971 u118 118),(R Z5736 u38 38),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3199 126),Z6735,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,Z4667,Z436,Z436⟩,⟨(R u121 Z1277 121),Z5377,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),Z5960,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3427,(R Z6868 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4831 u76 76),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R u126 Z1544 126),Z5481,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6216,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,(R Z7145 u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3994 u76 76) u93 93),Z7625,(R u1 Z45 1)⟩,⟨Z907,(R (R (R Z4998 u53 53) u100 100) u117 117),Z907,Z907⟩,⟨(R Z1761 u100 100),(R Z5638 u50 50),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2957 121),Z6580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4387 u93 93),(R Z7834 u111 111),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R Z5275 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5774 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3260 u111 111),Z6755,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4734 u22 22) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1339,(R (R (R Z5404 u50 50) u53 53) u117 117),Z1339,Z1339⟩,⟨Z2310,(R Z6002 u99 99),Z2310,Z2310⟩,⟨Z3456,Z6896,Z3456,Z3456⟩⟩,⟨⟨Z695,(R (R Z4858 u38 38) u76 76),Z695,Z695⟩,⟨Z1579,(R (R Z5505 u53 53) u117 117),Z1579,Z1579⟩,⟨Z2623,Z6352,Z2623,Z2623⟩,⟨Z3670,(R Z7217 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u76 76),(R Z7716 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z5034,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1821,(R Z5670 u100 100),Z1821,Z1821⟩,⟨(R u57 Z3022 57),(R (R Z6644 u99 99) u111 111),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z334,(R Z4478 u100 100),Z334,Z334⟩,⟨(R u71 Z1161 71),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5807 u53 53) u117 117),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3325,(R Z6815 u111 111),Z3325,Z3325⟩⟩,⟨⟨Z535,(R (R (R Z4778 u22 22) u50 50) u76 76),Z535,Z535⟩,⟨Z1378,(R Z5429 u93 93),Z1378,Z1378⟩,⟨(R u126 Z2388 126),Z6060,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3524,(R Z6996 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z787 80),(R Z4881 u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5530 u93 93) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u99 99),Z6416,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3752,(R Z7265 u99 99),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z7523 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4938 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,(R Z5571 u93 93),Z1654,Z1654⟩,⟨(R (R Z2875 u117 117) u120 120),Z6492,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4251 u22 22),(R (R Z7760 u28 28) u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5216 u22 22) u50 50),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),(R Z5717 u38 38),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6717,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4607 u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5350,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z5853 u50 50) u53 53) u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3384,Z6848,Z3384,Z3384⟩⟩,⟨⟨Z625,(R Z4806 u76 76),Z625,Z625⟩,⟨Z1433,(R (R (R Z5460 u38 38) u53 53) u117 117),Z1433,Z1433⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6168,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3608,Z7123,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R (R Z7594 u28 28) u111 111),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z4969 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u38 38),(R (R Z5613 u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2945 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,Z4331,Z7796,Z294⟩,⟨(R Z1072 u117 117),(R (R (R Z5252 u22 22) u50 50) u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1976 u118 118),(R (R Z5741 u38 38) u50 50),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3205 126),Z6739,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z453,(R Z4687 u50 50),Z453,Z453⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5382,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2241 u99 99) u111 111),Z5974,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3433,Z6883,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4836 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,Z5487,Z1553,Z1553⟩,⟨(R Z2556 u117 117),Z6244,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3644,(R Z7153 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u76 76) u100 100),(R Z7651 u28 28),(R u65 Z65 65)⟩,⟨Z915,Z5013,Z915,Z915⟩,⟨Z1767,(R (R Z5643 u53 53) u117 117),Z1767,Z1767⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4402 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z5284 u22 22),Z1129,Z1129⟩,⟨Z2030,(R (R Z5784 u53 53) u117 117),Z2030,Z2030⟩,⟨(R u126 Z3294 126),(R Z6761 u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z491,(R (R Z4739 u76 76) u100 100),Z491,Z491⟩,⟨Z1358,(R (R Z5413 u53 53) u117 117),Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6010,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R Z6910 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4863 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R Z5511 u93 93),Z1588,Z1588⟩,⟨Z2634,(R Z6364 u28 28),Z2634,Z2634⟩,⟨Z3707,(R Z7238 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z141,(R Z4067 u93 93),(R (R Z7734 u28 28) u99 99),Z141⟩,⟨(R u84 Z997 84),(R Z5046 u50 50),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1828,(R Z5679 u100 100),Z1828,Z1828⟩,⟨(R u57 Z3032 57),Z6654,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4498 u53 53) u100 100) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5314,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),(R Z5817 u50 50),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,(R Z6822 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4783 u22 22) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1385,Z5433,Z1385,Z1385⟩,⟨(R u126 Z2394 126),(R Z6074 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,(R Z7017 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z799 80),(R Z4888 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1633,(R (R Z5541 u38 38) u93 93),Z1633,Z1633⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,⟨Z3757,(R Z7273 u99 99),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7532 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4946 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R (R Z5577 u53 53) u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z6506 u99 99),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4271 u38 38),(R (R Z7767 u28 28) u111 111),(R Z268 u22 22)⟩,⟨(R u84 Z1017 84),(R Z5221 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,(R Z5724 u38 38),Z1951,Z1951⟩,⟨(R u108 Z3114 108),Z6723,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4635 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),(R Z5361 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2173 108),(R (R (R Z5859 u50 50) u53 53) u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3390,Z6854,Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4813 u76 76) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1461,(R Z5467 u50 50),Z1461,Z1461⟩,⟨(R u108 Z2491 108),Z6192,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3613,(R Z7132 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3931 u38 38),Z7604,(R u1 Z37 1)⟩,⟨Z897,(R Z4978 u93 93),Z897,Z897⟩,⟨Z1744,(R (R Z5621 u53 53) u117 117),Z1744,Z1744⟩,⟨(R u121 Z2949 121),(R Z6552 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4355 u53 53) u117 117),(R Z7809 u111 111),(R u7 Z302 7)⟩,⟨Z1103,(R (R Z5258 u22 22) u38 38),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5753,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3211,Z6743,Z3211,Z3211⟩⟩,⟨⟨Z462,(R (R Z4696 u53 53) u117 117),Z462,Z462⟩,⟨Z1322,(R Z5391 u50 50),Z1322,Z1322⟩,⟨(R u108 Z2280 108),Z5984,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,Z6888,Z3443,Z3443⟩⟩,⟨⟨Z683,(R (R (R (R Z4845 u53 53) u76 76) u100 100) u117 117),Z683,Z683⟩,⟨Z1560,(R Z5494 u50 50),Z1560,Z1560⟩,⟨(R Z2607 u118 118),Z6260,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3651,(R Z7164 u111 111),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4011 u76 76),(R Z7692 u28 28),(R u65 Z69 65)⟩,⟨(R Z938 u20 20),Z5019,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1773,(R (R Z5649 u53 53) u117 117),Z1773,Z1773⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6620 u111 111),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4415 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5290 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2049 56),(R (R Z5792 u53 53) u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3315 u120 120),(R Z6776 u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z497,(R Z4746 u76 76),Z497,Z497⟩,⟨(R Z1364 u28 28),(R (R Z5420 u38 38) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u111 111),Z6022,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3501,(R Z6961 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4868 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1600 u93 93),(R (R Z5515 u50 50) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2646,Z6382,Z2646,Z2646⟩,⟨Z3715,(R Z7249 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z163,Z4087,(R (R Z7741 u28 28) u99 99),Z163⟩,⟨(R u84 Z1001 84),(R (R Z5197 u22 22) u38 38),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,(R (R (R Z5689 u53 53) u100 100) u117 117),Z1837,Z1837⟩,⟨(R u121 Z3046 121),Z6672,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4532 u38 38) u50 50),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1175 71),(R (R Z5323 u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z4787 u76 76) u100 100),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1389,(R Z5437 u50 50),Z1389,Z1389⟩,⟨Z2407,Z6084,Z2407,Z2407⟩,⟨Z3570,Z7048,Z3570,Z3570⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z4893 u50 50) u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u80 Z1638 80),(R (R (R Z5547 u53 53) u93 93) u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u84 Z2701 84),Z6442,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3762,(R Z7290 u111 111),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R Z7357 u28 28),(R u1 Z7 1)⟩,⟨Z811,(R (R Z4926 u22 22) u38 38),Z811,Z811⟩,⟨Z1643,(R Z5558 u93 93),Z1643,Z1643⟩,⟨(R u56 Z2832 56),Z6460,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4119,(R Z7747 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1006 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R (R Z5698 u53 53) u100 100) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3057 121),(R Z6704 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4582,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R (R Z5336 u53 53) u93 93) u117 117),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2126 121),(R (R Z5834 u53 53) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z6840 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z609,(R (R (R Z4795 u53 53) u76 76) u117 117),Z609,Z609⟩,⟨Z1421,(R (R (R Z5450 u53 53) u100 100) u117 117),Z1421,Z1421⟩,⟨Z2418,Z6128,Z2418,Z2418⟩,⟨Z3579,Z7090,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R Z7578 u28 28),(R u65 Z26 65)⟩,⟨Z859,(R Z4952 u93 93),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5588 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z6524 u111 111),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z287,(R (R Z4297 u53 53) u117 117),Z7774,Z287⟩,⟨(R u84 Z1022 84),(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1963,(R Z5731 u38 38),Z1963,Z1963⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6731,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4650 u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3422,(R Z6864 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z652,(R (R Z4825 u76 76) u93 93),Z652,Z652⟩,⟨(R u126 Z1539 126),Z5476,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 (R u80 Z2499 80) 108),(R Z6206 u99 99),(R u108 (R u80 Z2499 80) 108),(R u108 (R u80 Z2499 80) 108)⟩,⟨Z3619,Z7140,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3983 u22 22) u76 76),(R (R Z7615 u99 99) u111 111),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z4989,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,Z5631,Z1758,Z1758⟩,⟨(R u121 Z2954 121),Z6572,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4376 u93 93) u100 100),(R Z7825 u99 99),(R u7 Z314 7)⟩,⟨Z1116,(R (R Z5271 u22 22) u50 50),Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z5766,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3255,Z6751,Z3255,Z3255⟩⟩,⟨⟨Z484,(R (R Z4718 u53 53) u117 117),Z484,Z484⟩,⟨Z1336,(R Z5397 u50 50),Z1336,Z1336⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z5996,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3451,Z6893,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4854 u38 38) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1574,Z5501,Z1574,Z1574⟩,⟨Z2613,(R Z6284 u111 111),Z2613,Z2613⟩,⟨Z3665,(R Z7181 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4026 u50 50) u76 76),Z7707,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z944 84),(R Z5030 u50 50),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1790,(R (R Z5661 u38 38) u100 100),Z1790,Z1790⟩,⟨(R u57 Z3019 57),(R Z6634 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4456 u53 53) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2078 u100 100),(R (R (R Z5803 u50 50) u53 53) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3321,Z6810,Z3321,Z3321⟩⟩,⟨⟨Z515,(R (R (R Z4773 u22 22) u38 38) u76 76),Z515,Z515⟩,⟨Z1373,(R (R Z5425 u50 50) u93 93),Z1373,Z1373⟩,⟨(R u126 Z2382 126),Z6036,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z6987,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4877 u50 50) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1605 u93 93),(R (R Z5522 u93 93) u100 100),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2662 u99 99),Z6408,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3735,(R Z7256 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1650,(R Z5564 u93 93),Z1650,Z1650⟩,⟨(R (R Z2872 u117 117) u120 120),Z6476,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4215 u22 22),(R (R Z7752 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R (R Z5211 u22 22) u38 38),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1902,(R Z5709 u38 38),Z1902,Z1902⟩,⟨Z3071,Z6713,Z3071,Z3071⟩⟩,⟨⟨Z387,(R Z4598 u50 50),Z387,Z387⟩,⟨(R u84 Z1219 84),Z5344,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z5843 u53 53) u117 117),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3378,(R (R Z6845 u28 28) u111 111),Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z4800 u76 76),Z620,Z620⟩,⟨Z1427,(R Z5455 u38 38),Z1427,Z1427⟩,⟨Z2426,(R Z6142 u99 99),Z2426,Z2426⟩,⟨Z3595,(R Z7118 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,(R (R Z7590 u28 28) u99 99),(R u65 Z30 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z4962 u53 53) u117 117),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1706 u99 99),(R (R (R Z5604 u38 38) u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u57 Z2939 57),(R Z6534 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,Z4307,(R Z7788 u111 111),Z291⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5243 u22 22) u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1973 u118 118),(R Z5737 u38 38),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3200 126),Z6736,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,(R Z4676 u50 50),Z440,Z440⟩,⟨(R Z1282 u93 93),(R (R Z5378 u53 53) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2213 u44 44),Z5962,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3428,(R Z6875 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4832 u50 50) u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1545 126),(R Z5482 u50 50),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2542 121),(R Z6224 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7147,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3995 u76 76) u93 93),(R (R Z7645 u28 28) u99 99),(R u65 Z62 65)⟩,⟨Z908,(R Z5000 u100 100),Z908,Z908⟩,⟨(R Z1762 u100 100),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2958 121),Z6584,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4390 u93 93),Z7835,(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R Z5276 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R (R (R Z5775 u50 50) u53 53) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3261 u111 111),Z6756,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4736 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1340,(R Z5406 u50 50),Z1340,Z1340⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6004 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3458,(R Z6898 u111 111),Z3458,Z3458⟩⟩,⟨⟨Z696,(R Z4859 u76 76),Z696,Z696⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨Z2629,Z6356,Z2629,Z2629⟩,⟨Z3689,(R Z7220 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4046 u76 76),(R Z7724 u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5036 u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,(R Z5672 u100 100),Z1822,Z1822⟩,⟨(R u57 Z3029 57),(R Z6646 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4480 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5309 u22 22) u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨Z3326,Z6816,Z3326,Z3326⟩⟩,⟨⟨Z538,(R (R Z4779 u22 22) u76 76),Z538,Z538⟩,⟨Z1379,(R Z5430 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2390 126),(R Z6062 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,(R Z6999 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z788 80),(R Z4882 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5531 u93 93) u100 100),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6420,Z2666,Z2666⟩,⟨Z3754,Z7267,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R (R Z7524 u28 28) u99 99),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4939,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),Z1659,Z1659⟩,⟨(R Z2876 u120 120),(R Z6494 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4263,(R Z7761 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1014 84),(R Z5217 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1921 u117 117),(R Z5718 u38 38),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6718,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4614,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1232 u120 120),Z5351,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2164 108),(R Z5855 u50 50),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3385,(R Z6849 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z626,(R (R Z4807 u50 50) u76 76),Z626,Z626⟩,⟨(R u84 Z1435 84),(R Z5463 u38 38),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6172,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3609,(R Z7128 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R Z7595 u28 28),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),(R Z4971 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5615,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u57 Z2946 57),(R (R Z6544 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,Z4335,(R Z7798 u99 99),Z295⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5253 u22 22) u100 100),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1977,(R (R (R Z5743 u38 38) u53 53) u117 117),Z1977,Z1977⟩,⟨(R u126 Z3206 126),Z6740,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z454,(R Z4691 u50 50),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5384 u50 50),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2269 108),Z5976,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3437,Z6884,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z679 80),(R Z4837 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1554,(R Z5488 u50 50),Z1554,Z1554⟩,⟨Z2589,Z6248,Z2589,Z2589⟩,⟨Z3645,(R (R Z7155 u99 99) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4004 u76 76) u100 100),(R Z7688 u28 28),(R u65 Z66 65)⟩,⟨Z917,(R Z5015 u50 50),Z917,Z917⟩,⟨Z1768,Z5645,Z1768,Z1768⟩,⟨(R u121 Z2962 121),(R Z6602 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4406 u53 53) u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5285 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2036 56),(R (R Z5785 u53 53) u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3302 126),Z6762,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4742 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1360,(R (R Z5414 u53 53) u117 117),Z1360,Z1360⟩,⟨Z2339,Z6012,Z2339,Z2339⟩,⟨Z3495,Z6912,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4864 u53 53) u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R Z5512 u93 93),Z1589,Z1589⟩,⟨Z2640,Z6368,Z2640,Z2640⟩,⟨Z3708,(R Z7241 u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z156,Z4071,(R Z7736 u28 28),Z156⟩,⟨(R u84 Z998 84),(R (R Z5047 u53 53) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1830,(R Z5680 u100 100),Z1830,Z1830⟩,⟨(R u57 Z3033 57),Z6656,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4508 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5317,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R (R Z5819 u53 53) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,(R Z6826 u111 111),Z3339,Z3339⟩⟩,⟨⟨(R Z544 u76 76),(R Z4784 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1386,Z5434,Z1386,Z1386⟩,⟨Z2396,(R Z6076 u99 99),Z2396,Z2396⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4889 u50 50) u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1634,(R Z5542 u93 93),Z1634,Z1634⟩,⟨(R u56 Z2683 56),Z6430,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3758,(R (R Z7275 u99 99) u111 111),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7538,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4947,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1677 1),(R Z5580 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6508 u99 99),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R Z269 u38 38),Z4275,(R Z7768 u28 28),(R Z269 u38 38)⟩,⟨(R u84 Z1018 84),(R (R (R Z5223 u22 22) u93 93) u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1954,(R Z5725 u38 38),Z1954,Z1954⟩,⟨(R u108 Z3116 108),(R Z6724 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4636 u53 53) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),(R Z5365 u38 38),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2175 108),(R (R Z5864 u53 53) u117 117),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3412,(R Z6856 u99 99),Z3412,Z3412⟩⟩,⟨⟨Z647,(R (R Z4816 u76 76) u93 93),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),Z5468,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 (R u80 Z2493 80) 108),(R Z6196 u28 28),(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3614,(R (R Z7134 u28 28) u111 111),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3939,(R Z7605 u99 99),(R u1 Z38 1)⟩,⟨Z899,Z4981,Z899,Z899⟩,⟨Z1746,Z5624,Z1746,Z1746⟩,⟨(R u121 Z2950 121),(R (R Z6560 u28 28) u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4356 u53 53) u117 117),Z7810,(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5259 u22 22) u38 38),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z5755 u50 50),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3231,(R Z6745 u111 111),Z3231,Z3231⟩⟩,⟨⟨Z472,Z4702,Z472,Z472⟩,⟨Z1325,Z5392,Z1325,Z1325⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5986,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3445,Z6889,Z3445,Z3445⟩⟩,⟨⟨Z686,(R (R Z4847 u76 76) u100 100),Z686,Z686⟩,⟨Z1562,(R (R (R Z5495 u50 50) u53 53) u117 117),Z1562,Z1562⟩,⟨(R Z2608 u118 118),Z6264,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3653,Z7165,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4014 u76 76),(R Z7695 u28 28),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),Z5020,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1779,Z5652,Z1779,Z1779⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6622,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4416 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),Z5795,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3317,(R Z6796 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z499,(R (R (R Z4747 u53 53) u76 76) u117 117),Z499,Z499⟩,⟨Z1368,(R Z5421 u93 93),Z1368,Z1368⟩,⟨Z2346,Z6024,Z2346,Z2346⟩,⟨Z3503,(R Z6964 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4869 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1601 u93 93),(R Z5516 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2652,(R Z6392 u111 111),Z2652,Z2652⟩,⟨Z3716,(R (R Z7250 u28 28) u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4102,(R Z7742 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5198 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1839 u44 44),(R Z5692 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3047 121),(R Z6680 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4534 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,Z5326,Z1177,Z1177⟩,⟨(R u121 Z2119 121),(R Z5826 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z6832 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4790 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1390,Z5438,Z1390,Z1390⟩,⟨Z2412,(R Z6092 u111 111),Z2412,Z2412⟩,⟨Z3572,Z7051,Z3572,Z3572⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R Z4899 u53 53) u76 76) u117 117),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1639,(R Z5549 u93 93),Z1639,Z1639⟩,⟨(R u84 Z2707 84),Z6444,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3763,(R Z7322 u28 28),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R Z7360 u28 28),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z4927 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1644 80),(R (R Z5560 u50 50) u93 93),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2851 u53 53),Z6464,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z194,(R Z4191 u22 22),(R (R Z7748 u28 28) u99 99),Z194⟩,⟨(R u84 Z1007 84),(R Z5206 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),(R (R (R Z5703 u53 53) u100 100) u117 117),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3058 121),(R Z6708 u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4583,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u84 Z1209 84),(R Z5338 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z5837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R (R Z6841 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z612,(R Z4797 u76 76),Z612,Z612⟩,⟨(R u84 Z1422 84),(R Z5452 u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2423,(R Z6130 u28 28),Z2423,Z2423⟩,⟨Z3589,(R Z7097 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R Z7581 u99 99),(R u65 Z27 65)⟩,⟨Z864,Z4953,Z864,Z864⟩,⟨(R u65 Z1695 65),(R (R (R Z5594 u53 53) u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z6526,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z288,(R (R Z4298 u53 53) u117 117),(R Z7777 u99 99),Z288⟩,⟨Z1023,(R (R Z5233 u22 22) u93 93),Z1023,Z1023⟩,⟨Z1965,(R (R Z5732 u38 38) u50 50),Z1965,Z1965⟩,⟨(R u126 Z3195 126),Z6732,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4658 u53 53) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z3424,(R (R Z6866 u99 99) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4828 u76 76),Z657,Z657⟩,⟨(R u126 Z1541 126),(R (R Z5477 u53 53) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u80 Z2500 80),(R Z6208 u99 99),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3620,Z7143,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u76 76),(R Z7616 u99 99),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),Z4990,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1759 u100 100),(R Z5632 u50 50),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2955 121),(R Z6574 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4379 u38 38) u93 93),(R (R Z7830 u99 99) u111 111),(R u7 Z315 7)⟩,⟨Z1119,(R Z5272 u22 22),Z1119,Z1119⟩,⟨(R u7 Z1996 7),Z5767,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3258 u111 111),Z6753,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z485,(R (R Z4719 u53 53) u117 117),Z485,Z485⟩,⟨Z1337,(R (R Z5399 u53 53) u117 117),Z1337,Z1337⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z5998,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3452,(R Z6894 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1577,Z5502,Z1577,Z1577⟩,⟨Z2619,Z6288,Z2619,Z2619⟩,⟨Z3666,(R Z7208 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),(R Z7713 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),Z5031,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z5664 u100 100),Z1791,Z1791⟩,⟨(R u57 Z3020 57),(R Z6636 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4464,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5305 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5805 u50 50),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3322,(R Z6811 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z519,(R (R Z4774 u22 22) u76 76),Z519,Z519⟩,⟨Z1375,(R Z5426 u93 93),Z1375,Z1375⟩,⟨(R u126 Z2384 126),Z6052,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3521,(R Z6993 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),(R Z4878 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1606,(R (R Z5524 u93 93) u100 100),Z1606,Z1606⟩,⟨(R Z2663 u99 99),(R Z6410 u28 28),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3737,(R Z7258 u99 99),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7494 u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z4935 u22 22),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u80 Z1651 80),(R Z5565 u93 93),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6484 u111 111),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4240 u22 22) u53 53) u117 117),(R (R Z7753 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1011 84),(R Z5212 u22 22),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1908,(R (R Z5711 u38 38) u50 50),Z1908,Z1908⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6714,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4600 u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5346 u50 50),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5848 u53 53) u117 117),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3380,(R Z6846 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z4803 u76 76),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5456 u38 38),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,Z6162,Z2427,Z2427⟩,⟨Z3596,Z7119,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R Z7591 u28 28),(R u65 Z31 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z4965,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1712,(R Z5607 u38 38),Z1712,Z1712⟩,⟨(R u57 Z2940 57),(R Z6536 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,Z4311,Z7789,Z292⟩,⟨(R Z1049 u53 53),(R Z5245 u22 22),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1974 u118 118),(R (R Z5738 u38 38) u50 50),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3202 126),Z6737,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,(R (R (R Z4679 u50 50) u53 53) u117 117),Z446,Z446⟩,⟨Z1288,Z5380,Z1288,Z1288⟩,⟨(R Z2214 u44 44),Z5964,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3430,Z6876,Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4833 u76 76),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5483,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2547 121),Z6226,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,Z7150,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3998 u76 76),(R Z7647 u28 28),(R u65 Z63 65)⟩,⟨Z909,(R (R Z5006 u38 38) u50 50),Z909,Z909⟩,⟨Z1763,(R Z5641 u50 50),Z1763,Z1763⟩,⟨(R u121 Z2959 121),(R Z6592 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u93 93),(R Z7846 u111 111),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R Z5279 u22 22) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5778 u50 50),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3291 126),(R Z6757 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4737 u76 76) u93 93),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1341,(R Z5407 u50 50),Z1341,Z1341⟩,⟨(R (R Z2318 u46 46) u61 61),Z6006,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z6899,Z3488,Z3488⟩⟩,⟨⟨Z703,(R Z4860 u76 76),Z703,Z703⟩,⟨Z1585,(R (R Z5509 u93 93) u100 100),Z1585,Z1585⟩,⟨Z2632,Z6360,Z2632,Z2632⟩,⟨Z3691,Z7222,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4055 u22 22),Z7725,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R Z5042 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,(R Z5673 u100 100),Z1824,Z1824⟩,⟨(R u57 Z3030 57),(R Z6648 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4490 u50 50) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z5312 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2086 57),(R (R Z5812 u53 53) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,Z6817,Z3333,Z3333⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1381,(R Z5431 u100 100),Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z6064 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,(R Z7000 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4883 u50 50) u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5534 u38 38) u93 93),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),(R Z6422 u99 99),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3755,Z7270,Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R Z7526 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4940 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R (R Z5575 u50 50) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2877 u117 117),(R Z6496 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4267 u100 100),(R Z7762 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1015 84),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1922 u117 117),(R (R Z5719 u38 38) u50 50),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u108 Z3105 108),Z6720,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4619,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1235,(R Z5353 u100 100),Z1235,Z1235⟩,⟨(R u108 Z2166 108),(R Z5856 u50 50),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3386,Z6851,Z3386,Z3386⟩⟩,⟨⟨Z629,(R (R (R Z4809 u53 53) u76 76) u117 117),Z629,Z629⟩,⟨(R u84 Z1438 84),Z5464,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6184,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3610,(R Z7129 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z35,(R Z3907 u22 22),(R Z7596 u28 28),Z35⟩,⟨(R u84 Z894 84),(R (R (R Z4975 u53 53) u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1738 u38 38) u50 50),Z5616,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,⟨(R u57 Z2947 57),(R Z6548 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,Z4342,(R (R Z7800 u99 99) u111 111),Z296⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3209 126),(R Z6741 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z456,(R Z4692 u50 50),Z456,Z456⟩,⟨Z1317,(R (R Z5386 u53 53) u117 117),Z1317,Z1317⟩,⟨(R u108 Z2271 108),Z5978,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3439,Z6885,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4838 u38 38) u76 76) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1556,(R (R Z5490 u53 53) u117 117),Z1556,Z1556⟩,⟨Z2596,Z6252,Z2596,Z2596⟩,⟨Z3647,(R Z7156 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4006 u38 38) u76 76),(R Z7689 u28 28),(R u65 Z67 65)⟩,⟨Z932,Z5016,Z932,Z932⟩,⟨Z1770,Z5646,Z1770,Z1770⟩,⟨(R u121 Z2963 121),Z6610,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4407 u53 53) u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z5286 u22 22) u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z5789,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3303 126),(R Z6769 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z493,(R Z4743 u76 76),Z493,Z493⟩,⟨Z1361,(R Z5418 u93 93),Z1361,Z1361⟩,⟨(R Z2342 u111 111),(R Z6018 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3498,Z6920,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4866 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1597,(R Z5513 u93 93),Z1597,Z1597⟩,⟨Z2643,(R Z6374 u99 99),Z2643,Z2643⟩,⟨Z3710,Z7243,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z159,(R Z4079 u38 38),(R Z7739 u28 28),Z159⟩,⟨(R u84 Z999 84),(R (R Z5052 u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R (R (R Z5683 u53 53) u100 100) u117 117),Z1831,Z1831⟩,⟨(R u57 Z3034 57),(R Z6664 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4515 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z5319,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z5821,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,Z6827,Z3341,Z3341⟩⟩,⟨⟨Z545,(R (R Z4785 u76 76) u93 93),Z545,Z545⟩,⟨Z1387,Z5435,Z1387,Z1387⟩,⟨Z2402,Z6080,Z2402,Z2402⟩,⟨Z3566,Z7045,Z3566,Z3566⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1635 80),(R Z5543 u93 93),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2694,Z6432,Z2694,Z2694⟩,⟨Z3759,(R Z7276 u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7541,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4948 u53 53) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1678 1),(R (R (R Z5582 u53 53) u93 93) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2884 56),Z6512,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4279,(R Z7769 u99 99),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1019 84),(R (R (R Z5224 u22 22) u38 38) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1955,(R (R Z5726 u38 38) u50 50),Z1955,Z1955⟩,⟨(R u108 Z3117 108),Z6726,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R (R Z5367 u38 38) u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2177 108),(R (R Z5865 u53 53) u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3413,Z6858,Z3413,Z3413⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4818 u76 76) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5469 u53 53) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u80 Z2495 80),Z6200,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3615,(R Z7135 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,Z7607,(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z4983,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,Z5625,Z1755,Z1755⟩,⟨(R u121 Z2951 121),(R Z6562 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R Z7818 u99 99),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5260 u22 22) u38 38),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z5760,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6746,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z473,Z4704,Z473,Z473⟩,⟨Z1326,(R (R Z5393 u53 53) u117 117),Z1326,Z1326⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5988,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3446,Z6890,Z3446,Z3446⟩⟩,⟨⟨Z687,(R (R Z4851 u38 38) u76 76),Z687,Z687⟩,⟨Z1563,(R Z5497 u50 50),Z1563,Z1563⟩,⟨Z2610,(R Z6268 u99 99),Z2610,Z2610⟩,⟨Z3656,Z7166,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4015 u76 76),(R Z7696 u28 28),(R u65 Z71 65)⟩,⟨(R Z941 u20 20),Z5021,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R (R (R Z5657 u38 38) u50 50) u100 100),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4418 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z5796 u50 50),Z2058,Z2058⟩,⟨Z3318,(R Z6799 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z500,(R Z4749 u76 76),Z500,Z500⟩,⟨Z1369,(R Z5422 u93 93),Z1369,Z1369⟩,⟨(R Z2347 u111 111),Z6028,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3505,(R Z6972 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4870 u50 50) u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1602 u93 93),(R (R (R Z5517 u53 53) u93 93) u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2657,Z6394,Z2657,Z2657⟩,⟨Z3718,(R Z7252 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4107 u53 53) u117 117),(R Z7743 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z1003 84),(R Z5200 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1844 u44 44),(R (R Z5693 u50 50) u100 100),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3048 121),Z6682,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R Z5327 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z5828 u53 53) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,Z6834,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z4791 u76 76),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1391,(R (R Z5439 u53 53) u117 117),Z1391,Z1391⟩,⟨Z2413,Z6094,Z2413,Z2413⟩,⟨Z3574,(R Z7061 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4900 u53 53) u76 76) u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1640 80),(R Z5550 u93 93),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2713 u100 100) u120 120),Z6448,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3764,Z7337,Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37595 ok37595)
