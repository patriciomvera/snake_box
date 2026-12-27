import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102262634921991) (lf 57349) (lf 57349)) (node (lf 12148056227) (lf 1035926878395613236) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933595545776) (lf 828755799856988180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 811091)) (node (node (lf 79174032212100) (lf 100062001020952) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758563) (lf 125357211254848) (lf 12550758563) (lf 12550758563)) (node (lf 13893198019) (lf 936849887898239002) (lf 13893198019) (lf 13893198019)) (lf 3326217)) (node (node (lf 14027071633) (lf 100060390408220) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 7674512142180183867400) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577716423) (lf 882806693846089776) (lf 16577716423) (lf 16577716423)) (lf 3359031)) (node (node (lf 1279039888305635348) (lf 125356809224250) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 846779546229620890) (lf 8560226073697495678984) (lf 846779546229620890) (lf 846779546229620890)) (lf 56631493189671) (lf 3539321))) (node (node (node (lf 1597573) (lf 9329115208) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 125358017265718) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235375299) (lf 7674755343157132083220) (lf 15235375299) (lf 15235375299)) (lf 17114783927)) (node (node (lf 112711552835717) (lf 125357210992664) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 8053850184) (lf 3288719403) (lf 3288719403)) (node (lf 990906280989720716) (lf 882806692772347936) (lf 990906280989720716) (lf 990906280989720716)) (lf 3277077)) (node (node (lf 801725406134829203) (lf 112163071459356) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 846776247694688404) (lf 7674539163777948139528) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999920078253801626) (lf 1044942878038360132) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 12819112095) (lf 139651668344958) (lf 12819112095) (lf 12819112095)) (node (lf 96111964126363120197550110) (lf 7674512144379207122956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 135805726941383) (lf 11543863320))) (node (node (node (lf 1409392645) (lf 102258473926680) (lf 1409392645) (lf 1409392645)) (node (lf 12416589991) (lf 1026926280639512634) (lf 12416589991) (lf 12416589991)) (node (lf 56630151028807) (lf 7305658333195195957270) (lf 56630151028807) (lf 56630151028807)) (lf 1720444884563509310)) (node (node (lf 1302673) (lf 1144034160575987736) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 139651667968120) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 855785095276511268) (lf 13893198023) (lf 13893198023)) (lf 3391773)) (node (node (lf 10256632912558071889926) (lf 119853210615836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841239) (lf 7674593206973476683784) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070879) (lf 7674737351848366751806) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 53328528744465) (lf 7084387492795500675124) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866543) (lf 7305676342096147333132) (lf 140200551866543) (lf 140200551866543)) (lf 15638257893) (lf 8053260299))) (node (node (node (lf 7231862348606289805445) (lf 11543511064) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 828759099600830600) (lf 1035930176930496570) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 57729796874309) (lf 8560181045397803286550) (lf 57729796874309) (lf 57729796874309)) (lf 3187075)) (node (node (lf 3288473613) (lf 126455380754460) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 5460866824533992112136) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199888) (lf 7305766428382346068006) (lf 114912791199888) (lf 114912791199888)) (lf 3326247)) (node (node (lf 50031738740763) (lf 981883686356729908) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1071957875511640072) (lf 1531963) (lf 1531963)) (lf 15369789603) (lf 3514795)) (node (node (lf 2886000675) (lf 112162266415156) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421873) (lf 7674521155976508391444) (lf 106115691421873) (lf 106115691421873)) (lf 16040911055) (lf 13691617419)))) (node (node (node (node (lf 548869) (lf 105562176553024) (lf 548869) (lf 548869)) (node (lf 11611185285) (lf 8043618185729653817398) (lf 11611185285) (lf 11611185285)) (node (lf 9445602263833815416992) (lf 891813891221798932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2023651)) (node (node (lf 614411) (lf 1144014369366392856) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 125357211451456) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 7674737332057157451802) (lf 114912724082885) (lf 114912724082885)) (lf 3260685)) (node (node (lf 1543675923) (lf 125356539822108) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 5682272789415183171592) (lf 169328347742228) (lf 169328347742228)) (node (lf 135254830006422) (lf 7305766433879904206896) (lf 135254830006422) (lf 135254830006422)) (lf 3391803)) (node (node (lf 2214846491) (lf 981890283426496576) (lf 2214846491) (lf 2214846491)) (node (lf 12685107373) (lf 5534689831825006821388) (lf 12685107373) (lf 12685107373)) (lf 108203214782563847118798886) (lf 3359103))) (node (node (node (lf 1204363) (lf 139651668041854) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1026940574022451254) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1459205866317692932) (lf 5903651740395191353366) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 206716307161192)) (node (node (lf 253969) (lf 6443040792) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 139653278580808) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 1044936279357980704) (lf 6376005711) (lf 6376005711)) (lf 3277079)) (node (node (lf 29139004465157) (lf 105561169854492) (lf 29139004465157) (lf 29139004465157)) (node (lf 34638307581975) (lf 6493974564656153624584) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1044943977549987910) (lf 14832853197) (lf 14832853197)) (lf 3162439)) (node (node (lf 14966579355) (lf 1144034163663290458) (lf 14966579355) (lf 14966579355)) (node (lf 106115691405495) (lf 828744804203675660) (lf 106115691405495) (lf 106115691405495)) (lf 9076870068535266394310) (lf 9060286488))) (node (node (node (lf 4630683653) (lf 6442680344) (lf 4630683653) (lf 4630683653)) (node (lf 15637880999) (lf 102262635036730) (lf 15637880999) (lf 15637880999)) (node (lf 12027736546106405347334) (lf 855785094336987158) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 140204310388959)) (node (node (lf 1433739) (lf 139646433230872) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 1144034160576036954) (lf 1450033) (lf 1450033)) (node (lf 16040714439) (lf 8560181053094384680996) (lf 16040714439) (lf 16040714439)) (lf 3178785)) (node (node (lf 12282224791) (lf 1144034160575987740) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 7305676339897124077576) (lf 135802505322647) (lf 135802505322647)) (node (lf 17114587295) (lf 7674737355146901635140) (lf 17114587295) (lf 17114587295)) (lf 3342673)) (node (node (lf 87046200935750735069642768) (lf 837768493180338228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9371810785588751548590) (lf 882806691430170636) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 16040681643) (lf 11543863324))) (node (node (node (lf 319495) (lf 837768490630152216) (lf 319495) (lf 319495)) (node (lf 1044936280432230536) (lf 125357211058240) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12101532530700077006856) (lf 8560289131788860375062) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3293443)) (node (node (lf 5435957257) (lf 837768490630152220) (lf 5435957257) (lf 5435957257)) (node (lf 3959873587) (lf 828739306377019400) (lf 3959873587) (lf 3959873587)) (node (lf 6107586627) (lf 7674737338654227218470) (lf 6107586627) (lf 6107586627)) (lf 3260715)) (node (node (lf 120407194820755) (lf 864791195556511798) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814563866) (lf 8560145008904202862600) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1859779) (lf 3260783)) (node (node (lf 15235063971) (lf 1144026467618766900) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744825) (lf 7674539170375017906196) (lf 141300197744825) (lf 141300197744825)) (lf 1144045712428351662) (lf 11543863416)))) (node (node (node (node (lf 286739) (lf 105562445381696) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1026926280371077174) (lf 15369281669) (lf 15369281669)) (node (lf 5033746499) (lf 1071957876316946452) (lf 5033746499) (lf 5033746499)) (lf 2023543)) (node (node (lf 1663115) (lf 981886979388424216) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 119860458373192) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 7305649331493499338784) (lf 112713566560397) (lf 112713566560397)) (lf 3211535)) (node (node (lf 3422740499) (lf 102259413696540) (lf 3422740499) (lf 3422740499)) (node (lf 103915996995749) (lf 7231799291609604079624) (lf 103915996995749) (lf 103915996995749)) (node (lf 1558297154224275482) (lf 8560289146082511536176) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277119)) (node (node (lf 2080595991) (lf 13691617352) (lf 2080595991) (lf 2080595991)) (node (lf 864795044787683500) (lf 6124985642184786214924) (lf 864795044787683500) (lf 864795044787683500)) (lf 135805726957799) (lf 3539327))) (node (node (node (lf 1597587) (lf 126452897726560) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 1035953270835429430) (lf 12282355879) (lf 12282355879)) (node (lf 15369543875) (lf 6493974572352735019030) (lf 15369543875) (lf 15369543875)) (lf 2105565)) (node (node (lf 385035) (lf 15302492184) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 119860458618970) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 7674728328156437577760) (lf 7449731147) (lf 7449731147)) (lf 3490073)) (node (node (lf 12147925139) (lf 15301410844) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091763) (lf 7453205256490795139080) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701915) (lf 999913478834339920) (lf 69825498701915) (lf 69825498701915)) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 15302230136) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372719) (lf 7305604284502109274124) (lf 106115691372719) (lf 106115691372719)) (lf 9076870068535266164902) (lf 9060483096))) (node (node (node (lf 11074084997) (lf 139646432673816) (lf 11074084997) (lf 11074084997)) (node (lf 15637815461) (lf 1144026468021420090) (lf 15637815461) (lf 15637815461)) (node (lf 15503843527) (lf 1044936278686892054) (lf 15503843527) (lf 15503843527)) (lf 1153061708850118878)) (node (node (lf 1695879) (lf 126451891093528) (lf 1695879) (lf 1695879)) (node (lf 106114751783085) (lf 1144034160576233562) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465225) (lf 855785095410728998) (lf 5436465225) (lf 5436465225)) (lf 3326241)) (node (node (lf 18143619768329) (lf 139646433230876) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076626847213796245654) (lf 7674638242969750470664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 8560199086184591867974) (lf 193520556818464) (lf 193520556818464)) (lf 3244383)) (node (node (lf 10805821584) (lf 8043645206227906461748) (lf 10805821584) (lf 10805821584)) (node (lf 9371806279240076607646) (lf 7305766414088694906892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15973564586) (lf 9060483100))) (node (node (node (lf 1368199) (lf 981883680853491736) (lf 1368199) (lf 1368199)) (node (lf 1342097980609806346) (lf 112163071721536) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1486237360290619402) (lf 7305631313796454940698) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 3514795)) (node (node (lf 9731940489) (lf 981883680853491740) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 5682263782215928414216) (lf 12148170899) (lf 12148170899)) (node (lf 14832672917) (lf 8560289140584953397286) (lf 14832672917) (lf 14832672917)) (lf 3244337)) (node (node (lf 981871590588432522) (lf 125356540788790) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 103916399583387) (lf 8560172030501967134728) (lf 103916399583387) (lf 103916399583387)) (lf 127558718603460) (lf 3359091)) (node (node (lf 12013887651) (lf 981883682867068980) (lf 12013887651) (lf 12013887651)) (node (lf 106115557171377) (lf 7305631310497920057364) (lf 106115557171377) (lf 106115557171377)) (lf 7449944113) (lf 100064618610742)))) (node (node (node (node (lf 1106053) (lf 15301926984) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 125356539969590) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624713411) (lf 7674728321559367811092) (lf 13624713411) (lf 13624713411)) (lf 8523800679)) (node (node (lf 1206973497100812292) (lf 1144016568389681176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580123788) (lf 125358956036168) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990906280989769924) (lf 7305676353091263610912) (lf 990906280989769924) (lf 990906280989769924)) (lf 3326223)) (node (node (lf 12013707411) (lf 125356808290332) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8559964864919107715080) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 1044939579503476798) (lf 122610379350171) (lf 122610379350171)) (lf 3408193)) (node (node (lf 6375596055) (lf 139649520484424) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 7010429357724455305228) (lf 35738356244511) (lf 35738356244511)) (lf 128108608413863) (lf 9060483083))) (node (node (node (lf 872488965) (lf 126452897874022) (lf 872488965) (lf 872488965)) (node (lf 11879637157) (lf 9371981917422762115126) (lf 11879637157) (lf 11879637157)) (node (lf 15369543813) (lf 8191075027137100775446) (lf 15369543813) (lf 15369543813)) (lf 2089087)) (node (node (lf 647215) (lf 119853210615832) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 15302492280) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 8560226086891635212320) (lf 14027448523) (lf 14027448523)) (lf 3277083)) (node (node (lf 30238247673875) (lf 15302492188) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091735) (lf 7674584199774221926408) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 1071984267011932264) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3162443)) (node (node (lf 35736342732825) (lf 918834391621746740) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117023) (lf 7674566187574735667212) (lf 140200686117023) (lf 140200686117023)) (lf 7047274569) (lf 126452897726488))) (node (node (node (lf 13221601413) (lf 105564659515416) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 102262635233338) (lf 12416589961) (lf 12416589961)) (node (lf 40136939708425) (lf 7674728322658879438870) (lf 40136939708425) (lf 40136939708425)) (lf 1148553160883421374)) (node (node (lf 7600842271574581133446) (lf 105564659515420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 126459138998374) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436416017) (lf 936849888703545382) (lf 5436416017) (lf 5436416017)) (lf 3211559)) (node (node (lf 1261025489527668744) (lf 126451891093532) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12416639157) (lf 891813890416492552) (lf 12416639157) (lf 12416639157)) (lf 1859683) (lf 3375457)) (node (node (lf 12886220944) (lf 9371810779537410097204) (lf 12886220944) (lf 12886220944)) (node (lf 175926223028256) (lf 8560226075896518934540) (lf 175926223028256) (lf 175926223028256)) (lf 8523735143) (lf 98967590363188))) (node (node (node (lf 9739988966106397196292) (lf 837769590141796376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611234467) (lf 981890278326222912) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 828755800259641370) (lf 13893214411) (lf 13893214411)) (lf 3211529)) (node (node (lf 10805715081) (lf 98964099989532) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 6493920521460625080328) (lf 12550824099) (lf 12550824099)) (node (lf 1826967) (lf 7453376411968333201450) (lf 1826967) (lf 1826967)) (lf 3391797)) (node (node (lf 18143888236565) (lf 102266124697658) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 8781541966586139164680) (lf 102816351084699) (lf 102816351084699)) (lf 1892455) (lf 3424633)) (node (node (lf 1315079680977813508) (lf 1144013269855109172) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 141300197695665) (lf 7674584206371291693076) (lf 141300197695665) (lf 141300197695665)) (lf 663601) (lf 112162669387834))))) (node (node (node (node (node (lf 90117) (lf 102262634921995) (lf 90117) (lf 90117)) (node (lf 15369281699) (lf 1144013269855305780) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545760) (lf 7305703368091958116372) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 811059)) (node (node (lf 106507) (lf 125356539822104) (lf 106507) (lf 106507)) (node (lf 6862972516324592599178) (lf 105561170116672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 1044936278955327514) (lf 14698537163) (lf 14698537163)) (lf 3178765)) (node (node (lf 14027202705) (lf 112162400288796) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 8191020976244990836744) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966907031) (lf 891813893100847152) (lf 14966907031) (lf 14966907031)) (lf 3424567)) (node (node (lf 1279039888305635340) (lf 1144016571477246010) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 855786745484361882) (lf 8781587002582412951560) (lf 855786745484361882) (lf 855786745484361882)) (lf 61029808136231) (lf 3187075))) (node (node (node (lf 1204359) (lf 139647037456456) (lf 1204359) (lf 1204359)) (node (lf 10847144907794593103878) (lf 112162400829494) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1017924579749298371) (lf 8191291198819703324692) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 2023655)) (node (node (lf 774698310208405636) (lf 105561169854488) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719399) (lf 139646433230920) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 891813892027105312) (lf 1695823) (lf 1695823)) (lf 3162391)) (node (node (lf 1220629) (lf 981890277923356700) (lf 1220629) (lf 1220629)) (node (lf 846777897163456660) (lf 8559982879317617229832) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 120960977551514) (lf 1071964475802632260) (lf 120960977551514) (lf 120960977551514)) (lf 3195205)) (node (node (lf 14966595743) (lf 119858310938714) (lf 14966595743) (lf 14966595743)) (node (lf 96114251527134608856825886) (lf 8191020978444014092300) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 135805726941351) (lf 100064886702104))) (node (node (node (lf 2483134469) (lf 105557411463192) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8486367067296275890234) (lf 11879637129) (lf 11879637129)) (node (lf 12027628456416746422278) (lf 7674593214670058078230) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 141304358887647)) (node (node (lf 1433745) (lf 15301607448) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 125358956085338) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 936849888569327652) (lf 14966972619) (lf 14966972619)) (lf 3440925)) (node (node (lf 10256632915856673923078) (lf 125358956036124) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 100617327796375) (lf 8560036922513145774088) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612367) (lf 8560181067388035842110) (lf 140202699612367) (lf 140202699612367)) (lf 3211601)) (node (node (lf 53330676293657) (lf 837768491569725492) (lf 53330676293657) (lf 53330676293657)) (node (lf 140200551866527) (lf 828759097855049740) (lf 140200551866527) (lf 140200551866527)) (lf 15638249700) (lf 9329115160))) (node (node (node (lf 1105927) (lf 15302230040) (lf 1105927) (lf 1105927)) (node (lf 1044936280432230564) (lf 1144016568390189114) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 44535120437257) (lf 7674755344256643710998) (lf 44535120437257) (lf 44535120437257)) (lf 3195139)) (node (node (lf 5435957261) (lf 11543707676) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 5534653800828964536328) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 7305793449980110340134) (lf 114912791199888) (lf 114912791199888)) (lf 3162411)) (node (node (lf 85231410240267290920763402) (lf 98967590010932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 7231979435594699227144) (lf 34638576050203) (lf 34638576050203)) (lf 1892579) (lf 3539297)) (node (node (lf 11208532131) (lf 125358017249332) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 8559964871516177481748) (lf 106115691421857) (lf 106115691421857)) (lf 16040911023) (lf 119858311290970)))) (node (node (node (node (lf 155659) (lf 105557948629003) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1026922981836144694) (lf 15369347237) (lf 15369347237)) (node (lf 1597507) (lf 936849887495585812) (lf 1597507) (lf 1597507)) (lf 2023603)) (node (node (lf 1155211) (lf 864793387331960856) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 1144039662563606592) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510062301387) (lf 8560181047596826542106) (lf 121510062301387) (lf 121510062301387)) (lf 3293453)) (node (node (lf 1812111379) (lf 1035927976698888220) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 5903633718300100444168) (lf 103916265447603) (lf 103916265447603)) (node (lf 1794139) (lf 7674728336952530599984) (lf 1794139) (lf 1794139)) (lf 3440955)) (node (node (lf 2214846487) (lf 125357211877440) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 5682263784414951669772) (lf 12953559221) (lf 12953559221)) (lf 131407277777123) (lf 3383707))) (node (node (node (lf 1335435) (lf 119856096346202) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 981884782378696758) (lf 11745419427) (lf 11745419427)) (node (lf 178125716103172) (lf 828747003898052630) (lf 178125716103172) (lf 178125716103172)) (lf 206716307161192)) (node (node (lf 385041) (lf 15301410840) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 139646433427528) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 7305766425083811184672) (lf 7449747535) (lf 7449747535)) (lf 3293463)) (node (node (lf 83417800140907063963435012) (lf 1144019866924613660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424633159703) (lf 828750301493461000) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810637) (lf 1071965575314260038) (lf 1810637) (lf 1810637)) (lf 3211591)) (node (node (lf 12819095703) (lf 15302230112) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 7305586270103599759372) (lf 106115691405487) (lf 106115691405487)) (lf 9076870068535266394278) (lf 9328721944))) (node (node (node (lf 4630814725) (lf 15301050392) (lf 4630814725) (lf 4630814725)) (node (lf 15637733513) (lf 112162669068346) (lf 15637733513) (lf 15637733513)) (node (lf 12027736546106338197510) (lf 891813891356016662) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140204310388927)) (node (node (lf 1695883) (lf 126459138850840) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 1035953273251348570) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 828755801064947750) (lf 16040845519) (lf 16040845519)) (lf 3211553)) (node (node (lf 819742003734659206) (lf 15301607452) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 828759097586614280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144036915530023070) (lf 8191246189211708604484) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3359067)) (node (node (lf 87046201075363972919820304) (lf 837768494790950964) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9371810785588751548574) (lf 891813890684928012) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15235375275) (lf 105562444922908))) (node (node (node (lf 581639) (lf 864790088797028376) (lf 581639) (lf 581639)) (node (lf 1044936280432214152) (lf 1035933474257174592) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1663051) (lf 6125039693076896153626) (lf 1663051) (lf 1663051)) (lf 3318163)) (node (node (lf 3288604689) (lf 864790088797028380) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 7305541231908302716936) (lf 12282405043) (lf 12282405043)) (node (lf 1810629) (lf 8560181054193896308774) (lf 1810629) (lf 1810629)) (lf 3309867)) (node (node (lf 120409073901723) (lf 100067101442102) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414162721943142426) (lf 7305793433487435923464) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1859747) (lf 3285391)) (node (node (lf 11476983971) (lf 981883681256456244) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 6493974571253223391252) (lf 106115691323553) (lf 106115691323553)) (lf 909417) (lf 98965106786356)))) (node (node (node (node (lf 548883) (lf 1144019867797536832) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 864791192066850870) (lf 99517413499013) (lf 99517413499013)) (node (lf 5570617411) (lf 7305766418486741418004) (lf 5570617411) (lf 5570617411)) (lf 8523817079)) (node (node (lf 1155085) (lf 102261024309272) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 15302492232) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 828753601639006240) (lf 114912724033677) (lf 114912724033677)) (lf 3244303)) (node (node (lf 5570224147) (lf 112162668757020) (lf 5570224147) (lf 5570224147)) (node (lf 103915996995733) (lf 7305586267904576503816) (lf 103915996995733) (lf 103915996995733)) (node (lf 1558297154224209946) (lf 891817192172601406) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309887)) (node (node (lf 4228112411) (lf 119858310889544) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 6272559594774731063308) (lf 1564735) (lf 1564735)) (lf 131407277777095) (lf 9059893259))) (node (node (node (lf 1597603) (lf 9060679776) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 125356540362806) (lf 15503581351) (lf 15503581351)) (node (lf 15369609413) (lf 828750302432985110) (lf 15369609413) (lf 15369609413)) (lf 2105533)) (node (node (lf 647179) (lf 126457528238104) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 15302492256) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 7674737335355692335136) (lf 6375989319) (lf 6375989319)) (lf 3162395)) (node (node (lf 12147925125) (lf 8053653532) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 7674566185375712411656) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451407) (lf 1044949475108126800) (lf 69825364451407) (lf 69825364451407)) (lf 3342663)) (node (node (lf 1318945) (lf 139653278957694) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 7674539165976971395084) (lf 106115691372703) (lf 106115691372703)) (lf 9076870067985174806694) (lf 6442647563))) (node (node (node (lf 13221568645) (lf 98967589650456) (lf 13221568645) (lf 13221568645)) (node (lf 12416491657) (lf 981886981401952314) (lf 12416491657) (lf 12416491657)) (node (lf 1035941177349128326) (lf 7674701301061115166742) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153061708850118846)) (node (node (lf 1433759) (lf 139646433427480) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 15301804128) (lf 12953460911) (lf 12953460911)) (node (lf 6510223439) (lf 882806693175001126) (lf 6510223439) (lf 6510223439)) (lf 3195173)) (node (node (lf 18143619751945) (lf 126459138850844) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651826838) (lf 8560081958509419560968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457250336) (lf 8560226107782356140102) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277151)) (node (node (lf 12886220958) (lf 864790090944610356) (lf 12886220958) (lf 12886220958)) (node (lf 1581121) (lf 8560145011103226118156) (lf 1581121) (lf 1581121)) (lf 15168258218) (lf 9328918556))) (node (node (node (lf 1630343) (lf 98962489376792) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 125358017347648) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 7674566195271317061658) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3547567)) (node (node (lf 10805715085) (lf 98962489376796) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 5903624711100845686792) (lf 12550856883) (lf 12550856883)) (node (lf 14765555860) (lf 7305703380186586021930) (lf 14765555860) (lf 14765555860)) (lf 3260721)) (node (node (lf 981886983952621706) (lf 100067101835318) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276715) (lf 8781532959386884407304) (lf 105015911276715) (lf 105015911276715)) (lf 127558718603428) (lf 3252619)) (node (node (lf 15235113123) (lf 9371927873127721943092) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171361) (lf 7674566191972782178324) (lf 106115557171361) (lf 106115557171361)) (lf 7449747505) (lf 100064887242806)))) (node (node (node (node (lf 1138821) (lf 15301959752) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 100063611781174) (lf 1368103) (lf 1368103)) (node (lf 15235326147) (lf 7453376399873705295892) (lf 15235326147) (lf 15235326147)) (lf 8523800631)) (node (node (lf 1206980094371930122) (lf 105557948629016) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 846771849111306380) (lf 119854821228616) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 936861435992506508) (lf 828759099197227040) (lf 936861435992506508) (lf 936861435992506508)) (lf 3178773)) (node (node (lf 10403111059) (lf 102262634922012) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 5903651732698609958920) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245001371) (lf 1071961177267748926) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 6375858207) (lf 13691617376) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 7231790286609372577804) (lf 69823350956091) (lf 69823350956091)) (lf 131407143526599) (lf 126452897726475))) (node (node (node (lf 1409359877) (lf 126453166309478) (lf 1409359877) (lf 1409359877)) (node (lf 12416508069) (lf 1144014369366933558) (lf 12416508069) (lf 12416508069)) (node (lf 1026932878448541828) (lf 8560009908611962896406) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438225983)) (node (node (lf 81605370723245044590002182) (lf 125358956036120) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 139653279219838) (lf 16040468655) (lf 16040468655)) (node (lf 14027448519) (lf 8781587015776552484896) (lf 14027448519) (lf 14027448519)) (lf 3293467)) (node (node (lf 30238650343447) (lf 126457528238108) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107859607) (lf 828753600028393480) (lf 101717107859607) (lf 101717107859607)) (node (lf 12913288357382577569822) (lf 7305793463174249873470) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195211)) (node (node (lf 53328528777241) (lf 819754094670823476) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 8560009903114404757516) (lf 105015911309487) (lf 105015911309487)) (lf 66527500755017) (lf 126453166161944))) (node (node (node (lf 11074183301) (lf 11543314456) (lf 11074183301) (lf 11074183301)) (node (lf 15637881009) (lf 1035953271103864890) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 8560172038198548529174) (lf 57729796874311) (lf 57729796874311)) (lf 17249067201)) (node (node (lf 1187857) (lf 13691617308) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1144040764491153510) (lf 12953460881) (lf 12953460881)) (node (lf 12396644407632502259728) (lf 999900283486847014) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227943)) (node (node (lf 1269787) (lf 139646433427484) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 936849886690279432) (lf 12953526455) (lf 12953526455)) (lf 15504023779) (lf 3408225)) (node (node (lf 1335331) (lf 125356405751860) (lf 1335331) (lf 1335331)) (node (lf 1441187619047604256) (lf 6493929535256949604372) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7449927727) (lf 100067101990966))) (node (node (node (lf 79791760533807327459983364) (lf 864791188308672536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550774955) (lf 1026940574693539904) (lf 12550774955) (lf 12550774955)) (node (lf 120410282221763) (lf 7305703371390492999706) (lf 120410282221763) (lf 120410282221763)) (lf 3227913)) (node (node (lf 11879456905) (lf 1144013269854748700) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 828743704423596040) (lf 12550824083) (lf 12550824083)) (node (lf 2023623) (lf 7674737340853250474026) (lf 2023623) (lf 2023623)) (lf 3424565)) (node (node (lf 18143888236557) (lf 112162669690938) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221098) (lf 7674755336560062316552) (lf 855787295844221098) (lf 855787295844221098)) (lf 61029942616135) (lf 3449251)) (node (node (lf 160531180961796) (lf 1035953270701211700) (lf 160531180961796) (lf 160531180961796)) (node (lf 141300197695649) (lf 828753600833699860) (lf 141300197695649) (lf 141300197695649)) (lf 7047094321) (lf 981886982677020730))))) (node (node (node (node (node (lf 155653) (lf 102263910498362) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 7084387493895012302902) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595480224) (lf 7674638249566820237332) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 679987)) (node (node (lf 221195) (lf 1035927976698888216) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1144019866924875840) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 7305793443383040573466) (lf 14698504387) (lf 14698504387)) (lf 3195149)) (node (node (lf 7674638256168252833928) (lf 981884780365135900) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856916) (lf 8559955857719852957704) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716375) (lf 936849889374634032) (lf 16577716375) (lf 16577716375)) (lf 3522871)) (node (node (lf 1279039888305586188) (lf 105564659580992) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953559227) (lf 8560289124092278980616) (lf 12953559227) (lf 12953559227)) (lf 65427854647335) (lf 3219847))) (node (node (node (lf 1335431) (lf 139647305891912) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1144026467752984630) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1613893) (lf 8560226080294565445652) (lf 1613893) (lf 1613893)) (lf 16577781943)) (node (node (lf 918813498284261508) (lf 1144019866924613656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228259887) (lf 126459138850888) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 936849888300892192) (lf 5436465227) (lf 5436465227)) (lf 3211543)) (node (node (lf 29139004465171) (lf 125357210992668) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 6051252706886319079432) (lf 1499191) (lf 1499191)) (node (lf 122060489179290) (lf 936857586492899398) (lf 122060489179290) (lf 122060489179290)) (lf 3227973)) (node (node (lf 10671579287) (lf 125358956707930) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608588390430) (lf 8559955859918876213260) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 131407143297191) (lf 102263909990424))) (node (node (node (lf 4630618117) (lf 4832067608) (lf 4630618117) (lf 4630618117)) (node (lf 15637815463) (lf 864793391090106426) (lf 15637815463) (lf 15637815463)) (node (lf 98531217785703672605851654) (lf 7305703369191469744150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141304358887615)) (node (node (lf 1695889) (lf 126450683084824) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1035947767908532314) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 7674728330355460833316) (lf 16040714443) (lf 16040714443)) (lf 3490077)) (node (node (lf 10256632915856606773254) (lf 1035947767908483100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 8781397851398063046664) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612319) (lf 8560226103384309628990) (lf 140202699612319) (lf 140202699612319)) (lf 3244369)) (node (node (lf 53330676293649) (lf 918836590645035060) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833759) (lf 7305703363693911605260) (lf 140200551833759) (lf 140200551833759)) (lf 16040878283) (lf 139647037456408))) (node (node (node (lf 73735) (lf 11543707672) (lf 73735) (lf 73735)) (node (lf 1044931881714614408) (lf 981890277923422272) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259970569) (lf 8191291199919214952470) (lf 57729259970569) (lf 57729259970569)) (lf 3227907)) (node (node (lf 2214731785) (lf 139649520484380) (lf 2214731785) (lf 2214731785)) (node (lf 3557187619) (lf 5682227753418909384712) (lf 3557187619) (lf 3557187619)) (node (lf 14027440272) (lf 7674728331454972461094) (lf 14027440272) (lf 14027440272)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 125356406571060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 7305766411889671651336) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15504007363) (lf 3457383)) (node (node (lf 11476967587) (lf 1035940076561678388) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 828747003763834900) (lf 106115691389105) (lf 106115691389105)) (lf 17114718415) (lf 11543863392)))) (node (node (node (node (lf 286731) (lf 981890281211904064) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 837769594302578742) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 999900282278887444) (lf 4765294659) (lf 4765294659)) (lf 1859763)) (node (node (lf 1269899) (lf 102259413696536) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1035933475465379904) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 8560226083593100328986) (lf 114912724082829) (lf 114912724082829)) (lf 3326221)) (node (node (lf 3422724115) (lf 1144014369366392860) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 6493929528659879837704) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232909840411) (lf 7674737344151785357360) (lf 52232909840411) (lf 52232909840411)) (lf 3522875)) (node (node (lf 4228128799) (lf 1035933478955040832) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 5903624713299868942348) (lf 12953559213) (lf 12953559213)) (lf 128108608643271) (lf 3408255))) (node (node (node (lf 1597579) (lf 119856096542810) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 9371927874227233570870) (lf 12282290339) (lf 12282290339)) (node (lf 13758931139) (lf 7305604289999667413014) (lf 13758931139) (lf 13758931139)) (lf 25233924214)) (node (node (lf 647185) (lf 8053653528) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 119860458422362) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 8560145022098342395936) (lf 5302214727) (lf 5302214727)) (lf 3326231)) (node (node (lf 10182728842672787832836) (lf 13690798108) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512784544503578662) (lf 7231844327605877866504) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 936859785516154954) (lf 1826911) (lf 1826911)) (lf 3227975)) (node (node (lf 14966579351) (lf 11543707744) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 7674521151578461880332) (lf 106115691405471) (lf 106115691405471)) (lf 8781695141208057757862) (lf 119856096296984))) (node (node (node (lf 9463472261) (lf 126450682527768) (lf 9463472261) (lf 9463472261)) (node (lf 12416589989) (lf 125358017298490) (lf 12416589989) (lf 12416589989)) (node (lf 13893165251) (lf 936849887629803542) (lf 13893165251) (lf 13893165251)) (lf 140204310257855)) (node (node (lf 1302663) (lf 15301804056) (lf 1302663) (lf 1302663)) (node (lf 1369129474381430800) (lf 125358956281946) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1712209) (lf 828759099599880230) (lf 1712209) (lf 1712209)) (lf 3244321)) (node (node (lf 18143619768341) (lf 126450683084828) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 7231916385199915925512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 8560181070686570725444) (lf 53332689952801) (lf 53332689952801)) (lf 3391835)) (node (node (lf 87046201075363972919787536) (lf 9371783757939645825076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751483038) (lf 936849886958714892) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15973761226) (lf 9060286492))) (node (node (node (lf 1122439) (lf 98960878764056) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 105561169920064) (lf 1400875) (lf 1400875)) (node (lf 50033081278531) (lf 828750302701420570) (lf 50033081278531) (lf 50033081278531)) (lf 3350935)) (node (node (lf 5436088337) (lf 98960878764060) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 8559919828922833928200) (lf 12550840499) (lf 12550840499)) (node (lf 1810581) (lf 8191291208715307974694) (lf 1810581) (lf 1810581)) (lf 3178801)) (node (node (lf 120409073868947) (lf 112162401255478) (lf 120409073868947) (lf 120409073868947)) (node (lf 105016045559979) (lf 7674728314962298044424) (lf 105016045559979) (lf 105016045559979)) (lf 128108474425541) (lf 3309935)) (node (node (lf 12013854883) (lf 1026940573888233524) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744817) (lf 828750302298767380) (lf 141300197744817) (lf 141300197744817)) (lf 909361) (lf 864791193341919286)))) (node (node (node (node (lf 548899) (lf 13691314248) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 112162400436278) (lf 125906229502117) (lf 125906229502117)) (node (lf 6644359235) (lf 7674701299961603538964) (lf 6644359235) (lf 6644359235)) (lf 8121147495)) (node (node (lf 9887580933094851559428) (lf 125356808290328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123812) (lf 13691191368) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510062301325) (lf 7305658338692754096160) (lf 121510062301325) (lf 121510062301325)) (lf 3260687)) (node (node (lf 10134659219) (lf 981886979388424220) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7453160220494521352200) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 909831590682116158) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3350935)) (node (node (lf 6375596059) (lf 15302230088) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 6493920523659648335884) (lf 35738356244535) (lf 35738356244535)) (lf 131407277777063) (lf 9059926027))) (node (node (node (lf 7158066364012550996100) (lf 139647037456480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 1144039661892517942) (lf 15503646887) (lf 15503646887)) (node (lf 13758931077) (lf 7305631311597431685142) (lf 13758931077) (lf 13758931077)) (lf 1810621)) (node (node (lf 385055) (lf 13691191320) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 13691191392) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 8560181050895361425440) (lf 7449731143) (lf 7449731143)) (lf 3195163)) (node (node (lf 98966046916740) (lf 139646433034268) (lf 98966046916740) (lf 98966046916740)) (node (lf 101717107957911) (lf 8560009900915381501960) (lf 101717107957911) (lf 101717107957911)) (node (lf 12913153249393756454942) (lf 1071971072872398928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457353)) (node (node (lf 35736342749213) (lf 126455380901990) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200686117047) (lf 828750301761896460) (lf 140200686117047) (lf 140200686117047)) (lf 1908841) (lf 9328918552))) (node (node (node (lf 10000375941) (lf 100067101294616) (lf 10000375941) (lf 10000375941)) (node (lf 15637880997) (lf 9371927876426256826426) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453701) (lf 8560145016600784257046) (lf 44535120453701) (lf 44535120453701)) (lf 1153061708849987774)) (node (node (lf 1695903) (lf 100067101294620) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 139653278580832) (lf 12953460909) (lf 12953460909)) (node (lf 6510223433) (lf 891813892429758502) (lf 6510223433) (lf 6510223433)) (lf 3227941)) (node (node (lf 1261025489527685140) (lf 15301804060) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653868811560468630) (lf 855785093397463048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457250336) (lf 8560289158177139441734) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163)) (node (node (lf 105563922088080) (lf 1026926280236859444) (lf 105563922088080) (lf 105563922088080)) (node (lf 35738356162593) (lf 7674737324360576057356) (lf 35738356162593) (lf 35738356162593)) (lf 130857051963562) (lf 126453166161948))) (node (node (node (lf 1122313) (lf 125356405587992) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 112163071918144) (lf 11745468587) (lf 11745468587)) (node (lf 113813212455107) (lf 828753601236353050) (lf 113813212455107) (lf 113813212455107)) (lf 3383707)) (node (node (lf 11879456909) (lf 125356405587996) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 6051198663690790535176) (lf 12282388643) (lf 12282388643)) (node (lf 1827015) (lf 936849888971980842) (lf 1827015) (lf 1827015)) (lf 3309873)) (node (node (lf 981886983751221386) (lf 1144014372453990454) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911276699) (lf 7674737322161552801800) (lf 105015911276699) (lf 105015911276699)) (lf 125909249589412) (lf 3375481)) (node (node (lf 8338730055520019054755) (lf 125356405948468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557105825) (lf 8560009907512451268628) (lf 106115557105825) (lf 106115557105825)) (lf 860241) (lf 1144014370239397942)))) (node (node (node (node (lf 1204357) (lf 126452897726536) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 1144014369366540342) (lf 56628540137507) (lf 56628540137507)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (lf 17114783975)) (node (node (lf 95117487743109) (lf 112163071459352) (lf 95117487743109) (lf 95117487743109)) (node (lf 846773498580074636) (lf 1144034160575987784) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 990906280989769868) (lf 7305703374689027883040) (lf 990906280989769868) (lf 990906280989769868)) (lf 3195157)) (node (node (lf 12013723795) (lf 1144016568389681180) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571348) (lf 828747002958528520) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122060556427466) (lf 891820490707484740) (lf 122060556427466) (lf 122060556427466)) (lf 3506497)) (node (node (lf 10805829787) (lf 15302492332) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956087) (lf 7305577262904345001996) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526567) (lf 9059926040))) (node (node (node (lf 2483101701) (lf 98959536390168) (lf 2483101701) (lf 2483101701)) (node (lf 11208532105) (lf 918839889582620730) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 7674584207470803320854) (lf 1630279) (lf 1630279)) (lf 1720444884563640414)) (node (node (lf 1187979) (lf 1035947767908483096) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 126457528385638) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 828753601907441700) (lf 14966989007) (lf 14966989007)) (lf 3326235)) (node (node (lf 84022336846697872777953286) (lf 13691191324) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 7231871349203642138632) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 7674728344649111994430) (lf 14967070927) (lf 14967070927)) (lf 3244363)) (node (node (lf 53328528777233) (lf 1026920782678638644) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911309471) (lf 828753600296828940) (lf 105015911309471) (lf 105015911309471)) (lf 8121032777) (lf 8053260295))) (node (node (node (lf 13221666949) (lf 13691617304) (lf 13221666949) (lf 13221666949)) (node (lf 15637815433) (lf 125356808798266) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453641) (lf 7453376400973216923670) (lf 44535120453641) (lf 44535120453641)) (lf 17249059008)) (node (node (lf 1140957193) (lf 119858310889500) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 139653278580856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14027440332) (lf 1044936279760633894) (lf 14027440332) (lf 14027440332)) (lf 3260711)) (node (node (lf 50029859676187) (lf 98967589814324) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526453) (lf 999900281473581064) (lf 12953526453) (lf 12953526453)) (lf 1876195) (lf 3440993)) (node (node (lf 2617548835) (lf 98964100153396) (lf 2617548835) (lf 2617548835)) (node (lf 175926222913568) (lf 828744804740546580) (lf 175926222913568) (lf 175926222913568)) (lf 13503584176538181550126) (lf 102266125246522))) (node (node (node (lf 9740205138888510980100) (lf 100060390408216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11745452195) (lf 981890279936835648) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 882806692369694746) (lf 13758980291) (lf 13758980291)) (lf 3260681)) (node (node (lf 14026940553) (lf 837769590141796380) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 7010429355525432049672) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1630359) (lf 8560181056392919564330) (lf 1630359) (lf 1630359)) (lf 3506485)) (node (node (lf 15944730714125) (lf 981886984891613242) (lf 15944730714125) (lf 15944730714125)) (node (lf 855787295844221082) (lf 8560199052099731406856) (lf 855787295844221082) (lf 855787295844221082)) (lf 61029942616103) (lf 3473785)) (node (node (lf 1315079680977813508) (lf 125356406145076) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 141300197630113) (lf 7305658332095684329492) (lf 141300197630113) (lf 141300197630113)) (lf 974931) (lf 102263910301754))))) (node (node (node (node (node (lf 286725) (lf 1144016569262653498) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 918836590779252790) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933327044768) (lf 855785094202769428) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1666396739890462770)) (node (node (lf 352267) (lf 100063611633688) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 1035953271506518080) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 7453376403172240179226) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3244301)) (node (node (lf 1204243) (lf 100062001020956) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 8781316786604770230280) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577519767) (lf 1044936280431722544) (lf 16577519767) (lf 16577519767)) (lf 3359035)) (node (node (lf 1302559) (lf 112163072344128) (lf 1302559) (lf 1302559)) (node (lf 12685107381) (lf 8781695088973470040072) (lf 12685107381) (lf 12685107381)) (lf 108203214782563847118798918) (lf 3416479))) (node (node (node (lf 1597575) (lf 13691314296) (lf 1597575) (lf 1597575)) (node (lf 10847144912193109417990) (lf 981884780768084022) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1459205866317692932) (lf 8781587009179482718228) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2023607)) (node (node (lf 918828891648401546) (lf 13690798104) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7449485359) (lf 15301804104) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 999900283084193824) (lf 5436465223) (lf 5436465223)) (lf 3227927)) (node (node (lf 29139004497941) (lf 1035933474257109020) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 6125039683181291503624) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810651) (lf 999907981276201030) (lf 1810651) (lf 1810651)) (lf 3342661)) (node (node (lf 12819095707) (lf 119858311135322) (lf 12819095707) (lf 12819095707)) (node (lf 96114251522628260181950494) (lf 8781316788803793485836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 135805189808295) (lf 105562444922904))) (node (node (node (lf 2483200005) (lf 13690437656) (lf 2483200005) (lf 2483200005)) (node (lf 12416508041) (lf 125356808405050) (lf 12416508041) (lf 12416508041)) (node (lf 12027736542807803314182) (lf 7674638250666331865110) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 141304358756543)) (node (node (lf 1302667) (lf 8053850136) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 119854821277786) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 7674737337554715590692) (lf 14966972615) (lf 14966972615)) (lf 3522845)) (node (node (lf 12282159251) (lf 119854821228572) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 828755799051681800) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587343) (lf 8781695118660283990078) (lf 17114587343) (lf 17114587343)) (lf 3260753)) (node (node (lf 87045020344130017658339344) (lf 8043618184630142189620) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084410014100092207262) (lf 855785093665898508) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 16040878251) (lf 139647305891864))) (node (node (node (lf 188423) (lf 139649520484376) (lf 188423) (lf 188423)) (node (lf 1044936279761125512) (lf 105559559307328) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874249) (lf 8560226081394077073430) (lf 57729796874249) (lf 57729796874249)) (lf 3252619)) (node (node (lf 3288473609) (lf 819754091852234780) (lf 3288473609) (lf 3288473609)) (node (lf 3557187603) (lf 5903588682303826657288) (lf 3557187603) (lf 3557187603)) (node (lf 14027423888) (lf 7453376409769309945894) (lf 14027423888) (lf 14027423888)) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 837769597792239670) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629402) (lf 7674701293364533772296) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15504007331) (lf 3309929)) (node (node (lf 12013838499) (lf 112162266611764) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 7305604288900155785236) (lf 106115691389089) (lf 106115691389089)) (lf 17114718383) (lf 11543830648)))) (node (node (node (node (lf 548875) (lf 105562176749632) (lf 548875) (lf 548875)) (node (lf 15369412773) (lf 8043645207327418089526) (lf 15369412773) (lf 15369412773)) (node (lf 5033730115) (lf 1044936278552674324) (lf 5033730115) (lf 5033730115)) (lf 16510632114)) (node (node (lf 1400971) (lf 112162668757016) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 1144019866925072448) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 828752502127362080) (lf 121509793849541) (lf 121509793849541)) (lf 3162383)) (node (node (lf 1812127763) (lf 864793387331960860) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 828744803935240200) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275530) (lf 8191291214212866113584) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244351)) (node (node (lf 6375612447) (lf 1144019870012129344) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 6051198665889813790732) (lf 12685058221) (lf 12685058221)) (lf 128108608643239) (lf 3441023))) (node (node (node (lf 1335443) (lf 15301927008) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 125356540166198) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311491) (lf 7674539171474529533974) (lf 125907840311491) (lf 125907840311491)) (lf 25233924200)) (node (node (lf 253963) (lf 13690994712) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 125358956970074) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 7305793446681575456800) (lf 6375989323) (lf 6375989323)) (lf 3424537)) (node (node (lf 10182836929063844724740) (lf 6443040796) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578646) (lf 7305631303900850290696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 1044946176573243466) (lf 53332690034767) (lf 53332690034767)) (lf 3260743)) (node (node (lf 14966841503) (lf 126459139424358) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117051) (lf 828747003226963980) (lf 140200686117051) (lf 140200686117051)) (lf 9076843046387410583718) (lf 6442647559))) (node (node (node (lf 10000343173) (lf 8053293080) (lf 10000343173) (lf 10000343173)) (node (lf 11879620745) (lf 112162669264954) (lf 11879620745) (lf 11879620745)) (node (lf 15503777987) (lf 999900282413105174) (lf 15503777987) (lf 15503777987)) (lf 140203773386943)) (node (node (lf 1433735) (lf 139653278580760) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1035947769116541018) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 7305703377987562766374) (lf 53331750412361) (lf 53331750412361)) (lf 3277089)) (node (node (lf 13745439023113) (lf 8053850140) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 7305703361494888349704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818512) (lf 8560226106682844512324) (lf 193520556818512) (lf 193520556818512)) (lf 3162463)) (node (node (lf 105563922088080) (lf 918839889179967540) (lf 105563922088080) (lf 105563922088080)) (node (lf 9371810785588483047582) (lf 1044936278015803404) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15973761194) (lf 119856096296988))) (node (node (node (lf 1237127) (lf 112162266054680) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 981896881838440512) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 7010483408616565243930) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3449251)) (node (node (lf 5436219409) (lf 112162266054684) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 5534689829625983565832) (lf 12148170915) (lf 12148170915)) (node (lf 1613973) (lf 8560226090190170095654) (lf 1613973) (lf 1613973)) (lf 3211569)) (node (node (lf 837756402512576650) (lf 981884785868357686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105016045559963) (lf 8191237149027105013768) (lf 105016045559963) (lf 105016045559963)) (lf 128108474179749) (lf 3482023)) (node (node (lf 15235080355) (lf 8486484157588052852788) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 7010483405318030360596) (lf 141300197744801) (lf 141300197744801)) (lf 7449944145) (lf 100064618414134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060483144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 981884780365283382) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277955) (lf 8560145015501272629268) (lf 13356277955) (lf 13356277955)) (lf 8121147447)) (node (node (lf 9887580933094851559428) (lf 102262634922008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 792728653582860428) (lf 139651667968072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793800333) (lf 828755800662294560) (lf 121509793800333) (lf 121509793800333)) (lf 3293455)) (node (node (lf 10403094675) (lf 102261024309276) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 7674521149379438624776) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610379350219) (lf 936853188446388286) (lf 122610379350219) (lf 122610379350219)) (lf 3375425)) (node (node (lf 4228112407) (lf 11543707720) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 828743704692031500) (lf 35738356244527) (lf 35738356244527)) (lf 135805324288199) (lf 100064618266635))) (node (node (node (lf 1089541) (lf 126459139154022) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1035927977907241014) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311429) (lf 7674566193072293806102) (lf 125907840311429) (lf 125907840311429)) (lf 17181671612)) (node (node (lf 647199) (lf 139651667968024) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 139651667968096) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8191291205416773091360) (lf 7449862223) (lf 7449862223)) (lf 3244315)) (node (node (lf 1237015) (lf 13690994716) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7305649318299359805448) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 1044957171689521246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3490121)) (node (node (lf 18143888220177) (lf 139649520484472) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117039) (lf 7305631306099873546252) (lf 140200686117039) (lf 140200686117039)) (lf 8121032807) (lf 15301926936))) (node (node (node (lf 11074117765) (lf 102266124582936) (lf 11074117765) (lf 11074117765)) (node (lf 15637717129) (lf 125356808601658) (lf 15637717129) (lf 15637717129)) (node (lf 57729259987013) (lf 7305793441184017317910) (lf 57729259987013) (lf 57729259987013)) (lf 1153061708313116862)) (node (node (lf 1695919) (lf 102266124582940) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 126451891093600) (lf 11879686289) (lf 11879686289)) (node (lf 53331750363153) (lf 909828290939273254) (lf 53331750363153) (lf 53331750363153)) (lf 3162407)) (node (node (lf 1261021641035644936) (lf 139653278580764) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288719541) (lf 882806691161735176) (lf 106115288719541) (lf 106115288719541)) (node (lf 193520556703776) (lf 8560289163674697580624) (lf 193520556703776) (lf 193520556703776)) (lf 3342687)) (node (node (lf 105563922088080) (lf 864790092555223092) (lf 105563922088080) (lf 105563922088080)) (node (lf 175926223028272) (lf 8560181039900245147660) (lf 175926223028272) (lf 175926223028272)) (lf 1957999) (lf 9329115164))) (node (node (node (lf 40133852209157) (lf 1144013269854748696) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431523) (lf 1144026468424073280) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416455883) (lf 7305658335394219212826) (lf 120410416455883) (lf 120410416455883)) (lf 3178761)) (node (node (lf 14026940557) (lf 1035926877187244060) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 6124985639985762959368) (lf 12282388627) (lf 12282388627)) (node (lf 2023647) (lf 1044936280029069354) (lf 2023647) (lf 2023647)) (lf 3375413)) (node (node (lf 8043618172539877081226) (lf 864793394579767354) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 8560181037701221892104) (lf 105015911211163) (lf 105015911211163)) (lf 127558718357668) (lf 3408249)) (node (node (lf 1351717) (lf 98964100350004) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 7305649324896429572116) (lf 106115288670369) (lf 106115288670369)) (lf 860209) (lf 102263641669690)))) (node (node (node (node (lf 1335429) (lf 9060679752) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 981896881167351862) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235342531) (lf 8560181044298291658772) (lf 15235342531) (lf 15235342531)) (lf 2089207)) (node (node (lf 112711552868493) (lf 981890277923356696) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 15301607496) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 855785095008075808) (lf 990904631520952460) (lf 990904631520952460)) (lf 3227925)) (node (node (lf 12013756563) (lf 105557948629020) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 7305604282303086018568) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122060556427418) (lf 936856486981271620) (lf 122060556427418) (lf 122060556427418)) (lf 3522881)) (node (node (lf 10805829783) (lf 13691617400) (lf 10805829783) (lf 10805829783)) (node (lf 69823216705591) (lf 7453151215494289850380) (lf 69823216705591) (lf 69823216705591)) (lf 127008828350631) (lf 9328361496))) (node (node (node (lf 4630585349) (lf 100059182235672) (lf 4630585349) (lf 4630585349)) (node (lf 15637733541) (lf 8043645209526441345082) (lf 15637733541) (lf 15637733541)) (node (lf 56629748359235) (lf 828753600967917590) (lf 56629748359235) (lf 56629748359235)) (lf 1720444884563640382)) (node (node (lf 1187975) (lf 119854821228568) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1144040762880540774) (lf 12819226795) (lf 12819226795)) (node (lf 16040730831) (lf 7305658340891777351716) (lf 16040730831) (lf 16040730831)) (lf 3375389)) (node (node (lf 10256524826167014998022) (lf 139651667968028) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015642841255) (lf 7305658325498614562824) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587355) (lf 7453376422963449479230) (lf 17114587355) (lf 17114587355)) (lf 3342667)) (node (node (lf 53330676293661) (lf 9371765743541136310324) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866551) (lf 7305658327697637818380) (lf 140200551866551) (lf 140200551866551)) (lf 1621361843598311496) (lf 9060679704))) (node (node (node (lf 13221798021) (lf 119858310889496) (lf 13221798021) (lf 13221798021)) (node (lf 15637880969) (lf 1144039662160953402) (lf 15637880969) (lf 15637880969)) (node (lf 57729259986953) (lf 7674737329858134196246) (lf 57729259986953) (lf 57729259986953)) (lf 3162371)) (node (node (lf 2214731789) (lf 15302230044) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1144040757646000230) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1071957877524906022) (lf 114912791199888) (lf 114912791199888)) (lf 3309863)) (node (node (lf 50031738724379) (lf 112162267037748) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565532897460) (lf 1044936277747367944) (lf 105565532897460) (lf 105565532897460)) (lf 15369789635) (lf 3490145)) (node (node (lf 2885984291) (lf 981896881033134132) (lf 2885984291) (lf 2885984291)) (node (lf 106115691421881) (lf 7305586274501646270484) (lf 106115691421881) (lf 106115691421881)) (lf 17114718439) (lf 11543830600))) (node (node (node (lf 9740205143287027277830) (lf 112162400288792) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12550791339) (lf 9371927879724791709760) (lf 12550791339) (lf 12550791339)) (node (lf 14698520779) (lf 891813891624452122) (lf 14698520779) (lf 14698520779)) (lf 3293449)) (node (node (lf 11879587985) (lf 864791188308672540) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 7305577260705321746440) (lf 1482805) (lf 1482805)) (node (lf 2023575) (lf 855785096081817648) (lf 2023575) (lf 2023575)) (lf 3522869)) (node (node (lf 18143888187405) (lf 102266124894266) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844155546) (lf 8191291192222633558024) (lf 855787295844155546) (lf 855787295844155546)) (lf 57731273252903) (lf 3506553)) (node (node (lf 11611185315) (lf 1144039661758300212) (lf 11611185315) (lf 11611185315)) (node (lf 7121298999747529801888) (lf 7674593213570546450452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 974899) (lf 125356808953914))))))
set_option maxRecDepth 524288 in
private def p29116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c04a4669802e19a436f4ec78212053409e4ec5811a06a475d4e47833e0362139ce4704e51a560298d6e844701a411140bb8d2a02ea761c0c1019a0202760c0690652383a75fc1031d7b12ec06c4ebb82063ae625e80d89d6f1b5c04c4eb591fa0e744874eb385a60362350c76b0d413ac60438e3e9d5f1ca433b466b80ca02243358e8a9d5b1ad43954e639cc60732755c41108e5383e70780ba9d530aa46f44ea782063a8a752c72b0e771e1439d4ea3811e0ad406c468f80ca02ec34787830cee01f40038dea9c2303fc0e8472d8176384409f469381761a3c34987830ee619dc396807b0012110a74dc0bb0d1e1a4c3c187730cee1cb474d84429d430d141e84e9f80e20adc06c4e9d88c6136a74bc193010a3a5a74dc00900f93a661948df29d2f043c74ac3291c7d3a4e01c80989d2339043734e8f81ce12b473f4e8b894a01942088e8a9d1b0194745c45d08893a2606a80c109c91a6634c80ba9d0f18ec1d34e8581761a3c3c1867700f93a0e0328151027d3a0672087449cff117c333c0650ccd39f634780ba9bd737ac111468b812a1a2c36f4e7980ca39e273dc0e500ff019403f4e79807a01e273bc15101ca0a8c6f94e7580ca381a70ec065007e119403d4df380ca38743aa86df044200440038df29c3b019433f86ab1c39383e70782268e231dac3884e738d4e1ada6fdc017017637ec33146eb8eaa1baa392c7730e491cce38a87328daf1b5c05d46918d2202ea6fec0bb1bfa058a738ce5d07b9071e72181c69cdf39043434e6d821e04f2137c36304dd39ae0d38e6985720f32733c08704dd39961cd83d68e131e1c3844e638d4e1b32374c76b0dd139863a487150d19397e375868b8eaa1a2a718c6130a621c12148c08b01ea0a447184e5d8ef21c6a334c7550cd1396e27385509b93184c315474d8f0e1d32383cdc90e0d1de63bd87788d2f1a5c05d4d9d85c60c12371c6e31b3a0b3238bc3d70e2e1c1a72ccdd90605395e17183029cab069c1e84e538dfe1c843c08d5e9ca31bfc39087810c593796174839f06cd1e260798de48c831e2c3c486409c9f12fc06c4e4d8996152a336c0f10cd9392e03781ab0672052a724c0f9039d38f61718e3c9c8f02ec6fd86e49c8b1e0c37146db8ee61b6a721c6cd1c831dcc33d4e3380d238ca71fc067017638440a24e3d8606370c1b34e3b8f161c1a71cc0d507a138de6ec862a9c6b013c6bf4e33807601e26edcddb0c551a163c286849c63015c0514e23810e01a40f08e2304e238be36c8e2d8f0a1b92707ce0f0db538ae0348e229c1706240bd80bb012e1b5e34787830d0519b6045804d014519ae39980bb0cda1a62330c6d70dbe198433586770e62382a714c6930175199e05d868f0d26198433386770e5a382e705807c9c4f1dcc3964e258dbe1d543984e2383c2088a710c4110895387e08081d69c3b01e4002813c9c37025416686851c331e143774e178122385625c80d89c27384405d4e0d9c1a02ea353c7730d4d38463538e0f8ee61a4a706c6951b2204f237ac66b0de9382e00484449bcb022c6f246a38f061a8a704c067007a03940a88e0780f2379e05d8de70ced38163b586b89bdf37bc36b4e03832204f2700c7830dad1ad63c286b48e531e0c3944dff817637f635a8dfb8f0a1a426fcc3eb079937de36481c882e702340b94df5822a052a354c6a90ed61b726f9c13d00f237c63518def8f0619da365c1c702561b2c34ec7850d3937b633586de9bd71b7c05d866b0d2d05de04681769bd307841104177823605da376c2cd01761bb46f3c7830d1d379602a80a29b5f030c1e84da1841e36826b3c08d02ed0f2e3098d6687930f2c06983c88e0b13542de8dae8ce719cc3824dc39b861c1a6f1c1ed03de183a6e3cdc71b99375e30986411b8f375c3c4474b8376154233acdc70cea1c1c3a58de186ce18142884ddf8c2a16ec3144ddd82be0602320c6130c8136ee6dd87069bb70c146ecc7770df31e1c37c4dd78cea1dd43164dd585d60c726e9c6130c5937460f480349b9f06fc2a847178cea1c5a338c75f0ce21c741ec4dcd8c3619026e5c1c307b1372633a8dc78e2e0f62380c78b0e0137160df83d88df7070c431466f8df60f64337871a9b871e2c37b4dc185c20c126dfc11f0c1d1ac633886b09b7b1e2c3a54dbb8f161dd26dcc15f11bd36de3618db58ef61bea6d9c2bf050536c6294847f093136be3148dad8a9e139e3bc877b0eb9137626e80c509cd36ae0f381e507010a2e0f2828b050536a61d7837c9b4f140c0904da58c6218d40e981d1034210026d1c315023204d26bbc41d1aed36861ae8d9f87160c6a6cec7830dd9366e1c483809b33196c1c686369b2f031406a81d09b2b01cc31184529b271cbc6c8c76b0d51363e03984c11b1b114c6c5c58d0b2e183a6c4c38705da0c6a6c3c0cb01a200d20f4c1e703d2183a6c2c0f9033e073a6c1c4cb01b136060cf81d09aff03e43a7c06d010107663c1874e83ab02fc06681d483a7076406081d29afb12f42724d7b89b61ca43c187409af30aec2f44d77812213042434d6d812210646b64d75897635ce039841708a535c625d84e49adf01b407e80809adb122425c84869ad707ac1414d698b4a356a6b3c62b1acb18fc6b1c7751ac31e2c3c44d5f8c2e18b26aec2e9072a0d926adc1eb057a08da6acc4d51569) (q (ReplayFast.packedGroup 6 0x69c1bb82bf078d3f566da871a9fa70ea4179837a9b8f0e7c6e34fd1899635e27e7cd610c793f3616a84089f97081c18d4fc9822e05ba7e3c2bf079d3f1620e84529f8718342ba4fc18a6215427dfc2ed07013ef610a83209f7710cc2794fb98c4e14227dbc627069d3ed61c5820f06453ece175831e9f6310cc2ba4faf84f6366a7d6c55d0b993eae294847f0a393ea629885129f4f0afc1e64fa39f460c127d2c5610abe00d27d1c5ff0c593e8672e83d89f3f1de46af4f9d841e0c6a7cdce3b0d7d3e6613d85ce9f2f15742b94f9584f60dea7c9c2e306d53e4616a84009f1f06fc0c14f8d8ef218b272ac2bf06ee39527c5c0690e62389c6f68e29001a088a7c4c08b01e603627c3c63509313e1629485229f0701640524f818d0a1caa7bfc41108be3df62228f7b9d5e01f27bcc1a302023ae27bbc0670ee6364c0a24f758d461a0a7b9c17f012d0e8615283d507413dc601f80e708ca01f27b7c5630b993db615283d50d2e1c4c1d04f6b9d5e01ea026c04d01493da608d8ece9ecf14f428e4f65834a046c0b74f63834a052a75bc197065204f2097ceb70552078401d8e33021219dc33c8e011c8a1a747548e67065238f40974f61833a05ba7afc0e3008a02627aec51d02e53d6e33482229da715ac7694f598b3616843074f5781fe0154052852b07e93d5607f81ce9ea738ac1b18f519e961b627a7c41f0c1d3d36399844284e7021c155836304e53d2e7168e669e9303ec7a3c04f0e9d37be6f7822287fb0ca40848ea90d5204f21fac3fd07ea18da7a2c4bb08a53d0e353813e9e83077473c8def04413cfe175831a9e7b12a439c4f3b80de06ac06c43f187e218da79cc07b1e6f39bc04b4f35835a052a799c3e5078d37de3518df69e6315742b84f2f85aa19b2723c06f1c8d3cb606981ce9e57037401c80789e53196c3294f278a5618da792c3630326058a791c3cf05e60e021d6c3ad01b13c8615c81af1d75360e0d78d829e3f03ec3a74f1d8bd23c6e2b185d29e3310342214ed5835601bc76a4f0b89963c2a78bc3490682183a6c1c2c71b053c562ae85d29e271a7c3434f118ac616ba787c6a9044d3c3674084da9c87390c0e44f0b8c9e3bea784c2e306c93c1e03c8f058cee1a8c3b64f038aba183a780c0790cee1a8c09f43e987d218da77fc03308753bf639c8df69df70b1c2f44ef985da0bec09a4ee79dce0f1a77bc361078d1ae60b186b91ccd3bd6720807c9de713246b94ef18ade09a275bc0e705423ada777c1a11ddb0f9c0e74eeb80a21d3a774c3c9078e187c773c2c70ca13b9630f86509dc7132406c4ee1858e19141e6429380ae03cc14980a29dbf193c16383ce9dbb011c0fd4e038d46380a763c36107a60f1a75fce4100f1071e0c481790076071a75bc1df007a09c4755ce9100f11b8e04381df0dc53a766f880789d2f1c7c1ec441b8836183a749c1950e713a3e03c8df11c05386e07080431c353a3636e8d91028939f60a88e029cef03dc0514e238c4e0d321a9c6db04410d2e1a5860b06a538860878144874f066c1d346e385421b8a70dc0831c351a2e041868a9c1f020c75b4deb80d237aa705c0691c1d382606f8e0a9b1b01cc6c64d8f81123a3a335c4ad0cd5198603586608f17062c7044787883a363a137c08704dd1e160748e9c8f070224755477b855e3a5a3b9c4af1c411dc60c58ec68edf01cc75f476d83163a0a3b5c18b1ced1d9e2538e8c8ecb020c74947618552388a03ec06500f901e6032807880f7019403d4163810a058a110c06904410266041809884e3021c1384165810a05920b3c08502cd111e0358446888b01ac222446f811211ba221c06b0885112e035844a889301ac224422580d20892114c0690451089e0348226828b019c0a2413f80ce04fa0a0c0670281050e0338142827b019c09e4471811211c204bc083012d026e041809a88e7022423947038ef61c0a357c77b0d5d1b063c386c0802f1dcc00b46d58ee61b5234fc7730d3d1ce63c18e7c8cbf1e0c32f47218f061ce238fc7210e3d1c36390870c8dff1c8437f46c78e421b1a3afc7610ebd1cde3b087368d8b1d8436247578ede1d9239ac76f0e69181e3c586068e2b1c543ab47498e2a1d22393c7150e4d1d563aa876c8ea71d543b347238ed61d4a367c76b0d9d198e3c286628da71e1439146658f0a1b4a303c7710c0d005e33280168cc7198c00b465f8cbe005a0e3c0e500ca071a754c0691d51380e08780671c0536ce0478db29b47016c6d1428b811e0a2a76dc0fd1ae13b660808d7c890f02442434d6980e235a211bc071046d0a0e04782829ad7023c6b5445380e6114a0a5c06f0295029604580a48147022c05140a78116029a0b8c08d02e105be046816e82eb02340ba4ed780a635fa6adc0711ab53b561638e4e8dc71b8c13841c7838e01e26fac06f1be93b4e2b480349da3197431b467b8cf61dcc37882cc9c67039c7194ecf80de067c0a54e19854a03ac1ea82cc8dcb38643724ecd809a1d3a736c19300d20ca47364081809a01b407880809d9715bc21d4533804600c422943a79c7e051429986ab0e260e9a764c1a303a137a608084e48e1f1a9c387473f87120dfa374c5230a951ae637486b88e271d5438944078c6218d420043ff880e18cc1ff46df8e2a1cfa359c7830d651a2e15180e10d1637a204ac08301c2) (ReplayFast.packedGroup 6 0x1e4c33b825b1c02342c151878b0882088a704c0851c11433e27780d1019a02fc27281d11961430606880cd017e01cc86084e503a232ca860c5b501a202fc039806f09ca317c0a890c10f7d331686187e709aa331422c825501a202fc03984e5198d33162d884ef09aa034405f8cc5218609543f34cc589ca3312866c2af1d31432e86780d1017e13bc86684592195433e232845f219d1f9e2d884d50fce433423290cf81a202fc03984ef09ca3522866c0d1017e01cc2728d528fcf135406880bf08b2117c3f390cb89ca353a3f3c4ef0b63135406880bf0fce16c422f90c989ca3092863c6f9061116c626a80d1017e01cc86345ad8b6218242d647e789aa034405f80730fce431e2728c1c8fcf430c26a845920f2306427587e7184709545fc47e78b6a43140388bff007a308c03782a3218e1f9c1e980e7071a0b3431b86f107f639045f9908500f1431e0388bff0546039c0ee806f17c203340ea8bf3210a062c3b58e791d320c9433b8c151c023b7c1118583184d431612d8c048fcf43043f350c389aa034405f90c309ca302a861c4d5217f01cc27790bea18336b43174d1d9a3a119422c8d289a3b347422f8d20a17f41e485ecd252177116468f50b9801e112a7f8cff1012d3c4e0bf8f1297632ec4638817d176d2ec60bf8179176142de351813ca16b01cc0378c35029e2fc2859c52b1f7542c623f85cca04307748374e139cb618ba58dc19120411e5e0318329055e1e5c70947db8fb618ba578cae515e62b840bd8af095cb2b94573817d16352b960bf817915c93c4e04b8f13025942be3c9872ca15b42945ac50ab8cde3672854c07300da2c1422d8afe9efb00540038f7ca14f01cc037806d1632116c589509580e601b459a845b165d37ee037806d212904e609d81391bf5429622e84631a39428e33b8729088542867c08096a13f117422d8b84a13b13543d8509b9cf219dc10f8738a1330e4c1aa509597ba425457d806f00da425e0a68b0ea12b01bc5ee806d16552f7684a815102a62f7284acbed029e30ca746ce8d0451424e58b814d160142462768636a11f0544653508d819a02fc0e8508b8bb218f27e7cfcf0eb142261eb871f0f21421e37c8304a10b05440a98be0a10732c42328cb8a10336d43ae507fa0f61eda83ecfc3063541ee03980710ab616ba83cc0d1017e139283bc07100de0ed41a550758cfa1cbc22e8443001201ea839c5c90b9616a21d0c18d074141c66f88142a0df0a8c6f546618cc2088a836c38906f941ae15882229deb136c77a8744a0d3361c22950678992114a2eac5630ba941962f085630b513a861618ea0a0c7124472fc419090d1bae31086528dcf005c37382708d770d8c35d8163000a004472f46bb8d763814375868904de001c04b50618a1a059a743c19b05663a1a72fc2a11cbd38860c88e20a0bf03cc051505d8842183a82dc2a904510e8e31c864f16ce0f541d14f67832e051223bc52908ee3d9a82cc43900b615d282bc1c320ab3e8431750538bbe411a828c5df0ca1413e2ef86529fa70e147e9504d870a18da825c61d0ca14126313860ea06b18841da9034a08f14747e28508a06706847f64f1b88fe127a729c2f102620c826f7c091011e3c6a691cd2316c211646954be59676334c22c8cd48feb1fd43d047ff8116023c10a829a8feb022c04782d5040e0a5a3f4c20706451f966f7807c8f431e843ee47e3819602f4048808b20651f66048808f1e291f265f68be502f62e5a3d0c7d9207e1f8c3e4815f0f921e8406380bd011a1f940e881bb18d91f6e3bb86f91b391f663f487ff0fea1f6c1ae87d90f420ba472987c89ca3394418247ff8116023c3ee82d50ffe082c14b504585c2049c1824e53824e394c18250439ca63672820c39f079540fe048808d0a4e148a81ec08b011e0a6281bc08b011e0a6a3f4c7e90116023c81b87e9071a022c047824d053140de16a8296a06b196c32a458b8b16183a409c38f20691fd61c6808b011e40da3f6c8130fea0e6c3f64813872a0e7c4094f7f895a3dfa81dc08f011618d481b50398122023429f8524a06f0b5414c5035840e0a6a197c617065d19ce045808d18da2ebc0bf8be4865f0cbc31686730f0140ce272849ca06300a4063814a976705fc0bc8bb29f9b0e347e6502f8c6a10223fdc5310ff540b66f8813ca05707c40f9860ea05312b4208844b204f3a94239465f80d2077432f5025896210442c1844aa047160c2245021821e1cb280fc2af033638a280ec0e101d62b9a80dc1a706ee05ba80cc6190c7d405e07f81a101b1405607f901383460362808c2b5050a403e0f282829fe706847f946418c821dd2806cd5b04c9402e7f680d9011a0e02804cfa11abd3dae7b58442a00f13243285005820203cc5d05003894e11747bdcf7b0891400627a841f0ca2166c2294fff864a0f9c7fb82ed06bd3ff601c80969ff7143423946b983c21ae272fc0971cbe399a7fcc5a5046d3fde0d083c70186075a7fac191021e058a7f9c2b9078d3fc675f86869fdf09545c04fed811e0afc06c4feb81ce01e27f4c109021e2e2a7f3c11f1acd3f9638c83d88e5b019c3964e919d22399a7f1c1e11ccd3f8602f80349fbf18943074fdd85b20e3404f82988dcb0a8416686e51ccd3f6e15081df04e13f6625a857b08893f162608fc49c27062c70981429faf))) (q (q (ReplayFast.packedGroup 6 0x1cc6a4806f18ae4234089854d02a21ec2088c45d004a034405f80730222139485e4111804a116422e845f01a202fc05984e51a9e14b457e84d902211bbe29a87150d591366039806f0c4614220fec06301ca05443c987bf0f2e1bbc3e241118b8609542ba402581a202fc0fe811109de009426c845d08be137c61244d980da13bc06880bf2152137c58040258032009c088843b0ade20bc03684ef09d607f4059852d01a2033c05f807300de142426f86230c4e187c012835f07e217a426c8b0115f217cc58344d9896601c4037845d17c22ffc5fc8c05184e06640ee80e70546160c3cd8dea804b02cc296807300de009c00c81110a12187c311860b01a213bc21d856d0ade033c0128321071e0e1c209c2830bd2173a1fcc06f00da063c0cc8b0a822313bc088432b8e56087639d846e82230cac05981fd096620bc038806f0826117c26c907917c22ffc0cc83f917421244610841104b6301404482a301ce117c03187e71c5201dc71381110896004410e8e3e87f341e457790c487e30fe41f84aef81ba00e40388bff00c60e9461144d981a202fc864441380da034405f8b38865710cc0fe845d105e116c0368b05082602cc0378aef033201c457b84b309b2170c2bc82551f162bd422581dd001e37aa0fec82f016601cc83c84ef183a07f42a6832a8dab13ac31b41fd80e601b457f8467183e2cdc0378bdf033212a4074807117fa018c5b78b031c521b5436d81fd0b8615e412a822303ba2fda0fec56f17ee00f40ee81fd0f16088417f8bf1064a0ca41af83e718252dbe285807300da2bfc2338c1f166e01bc5ef8199095203a40318b6f182b1a64604c7150a69300e0ee822096df02fc0398019010602245ce8c1b169b12440524b3780e201cc5fe82a304b6300a581c0d100e6020c0448b9d20c6306a57ec07300de1824284482fa0f201cc03684ef15f6302422e8c0a901f182c28447e781ce0a8c388c7390e5a19dc00280788ddf0c9c1e54641804600641c781348c7b07846f54607855238aa2d8c6411b9116061c4816e8ab3199437743a585460774707809908821a1c36d82228747185c0ebce371b81055e652845d1945044e657845d196102ce0eb81130ab216c408985590c0e20c441985bb03ae034405f806d016613bc2c040b3822620cc30388310b761854314877f0d6215643cc81d7101e13bc3d8815702b20e8c22a843f00da1f9c025907916fe01b483c80b28747062c41988310b76185431487751ac21df439a84410f3201b403183a316de11a42c180ed16e6096c5a682a301761c441d2863d10690e96151818b0c72193c5b1832907aa0e92407c55903ae01b483c8b5b08aa13bc5ab460783ae044c2ac86070b8220ba303c5b11066034405f806d09de16f42c0cb7108aa16022d8c4ef08b2117406880bf00de139462c87b102a2433a2acc1d70ab216c42da8467219516c62ac81d70b62044c417860701a202fc03984e5101e354c12a8af38aba15d2407c0bf0f620334039806f08c6315c0a881d1195d181e03990a5217d15662d8811310661ec42de855900e601b45bb8071167e01bc5898b5910661e6406880bf09ca170c5ba84d909a215e412a825b0c5e2cdc5a7877f03ba41bc358818b02b11566039806d10662d642de8b7701a202fc2728b750c5e1df43ab825504b617042ba8b4f106215642f986150b0d16c627781d68b0b1ddc37c8dc083af075c039806d15fe01bc5ef81130f620544195d08d17e1075e195811320f2117406680bf00e201bc5f08c0b17fe1ec40a88bf303ae0f9c1ad8c1506521fc220acf051cf10cae0368b03022613dc036807115ee01bc5778afb019a018c3cc87b1106641e458090a9094e116c20984150b620c9c34b8b070dea37b419585850c521dfc358815904b62be412a8af50c0e0774407822107aa0c9476f8afc8c0f0f4c166432b8f320cac41845b1819a02fc03680ed01de2bcc57c83f703ad1056037806d15de033405f819703162bf47768af2865701b457d841300e22bdc0378aef00c60c9c1958b0705be162a209c06d00e22bdc151825b15f10cae7148e270896004c20a84131c7e0cac2d843278b060ac47148e270896004c20a84131c7e0cac19385b18c52181c3ba411381a202fc03684d50b62044c59cc4e516011cde3978e271b2238a4005813e822716c426a80d1017e01cc036811309ca2dd2089c4d50b62044c39b87e781a202fc03684e5167213bc5b684571fdd1e5622b8b6c8e6f034405f806d0b6213542728b5a8aab1efc3168ddf0c5e18443dc85b520fd044e2d884d5022615543ae87790d5e056439b85b508ae0e8c2bf87bf0f7218b43db861120f51cde2d884d5022615543ae86af02b21de431787be8b0313945c041138b62034405f84e502250e8e038806d09de2cf209cc62f08d21cdc3bf411380da13545bf8b5b09de2db4206804b08ae2e0408980b38166096c5a840b380de01b458b818b00e22d040ee80eb01660442089c79303761e52088c2a300c61a4434b906f0cc637b42c285810222044c110860702721dd431487be816701c40368b41054601bc58b818b01a203340318023016612d422084ad1706088c5bd86d90dba198c388810f1642146c2a58d6706c20e8a2d8c4d500e201bc86185b10fce13bc66290c108b2433c072907919ca31640ee81511cf2) (ReplayFast.packedGroup 6 0x33c22e806f189a042434e8685007603340118af706de13ac5e68327099d2bde0668023091e12445e6809702fa133e0ea8c8107de133a3cdc025019e11740378c4d021201c466c86790cee00ec0318027003234b404484110cbe1e6c6618cf50ade13ac21d8af709391e5e3cb802500de19dc35180cf08ba32946268b1383162c0e084813e8f2f009403786790d0a033c22e803b01a202fc26f87b109262c0c3cb852d1b5a1552581cc3307f22ea23cbc0250cee1a8c0848797194e1e660cc813e8f2f00940848f0489b3033c22c845d20f2347a267d04d02dd0dbe05f8019014904b605f801909260292067d08d019d0436086846308ca354a086cd4908ce3532067c4cf004a01cc0678ca3021a3274096836f09b201cc06880bf08ce137c659436f80e60dbc26cc25b196904b6039803b176e037409684d90ee31a1c04b44d980e62edc06e8123216a2c0a096c073176e03740378c3500e2325409190b500762ec40968cab06e3065c866412d804603340b7836100e6406c64c807100e632540f082a901ba3aac733410d804a01cc03780cf186a04240388c950246133c85a80cd004638cc15186771c8a1a8c75b8cab021a04b45d8901b02de32641b08fe2825b009426780cf00e6328c09190b500e2325471986790cca00ec05f8019014a04b465a836f88ce11946598493195d04b60388073192a136412a8c90821b01cc0378c350212048c85a8071192a38cc33c869d007604b2067c025099e00ec039807100de054c83c80cf06de0dc405a818b031a31046228e330cee19e4700869d025a00440868221065e1efa26cc1dd03f50dc6267802502a601cc038806f06e233a462f8d0d02123c147194371899e00940a980e50076135426c436f819e133c0728025007601cc037837109aa1dc41b78c4a8ee30dc426a84cf08ce033c01280e500760dbc039806f04b631821b8d079099e0094037807318be06d60848153025f039401d8f06819f41e4267802502a6039406680bf00e601c40378023003205fc0bc80cf19d2317c5ea8c890316028c0b78361025e0a441448cc719f639e40ee82a91d2104be01180cd02de0d84037807318be01c46748d0d163e38cc74c86771a82391480d8fe319f5033e012817f099e054c0728073017e01c403780630032118c2338797019e312c6208bab18ae3184052849104b631746228b1f0112129471986770cfe1ce437a81b50599033e01180cd004a133c23184670f2e05bc0bf80cf00e602fc0388019025e33545df8ce319d60294051825b0922333c6738089094a0dc457b8377197e3384152878a86e3096c12a8294825f062c0128023099e118c233879702f205fc0a980e500e60dc45e58bd704b62f1458f8e9917a2406c0978bc089a314a424e4371819a008c0b884cf004a02fc00c80a501461344148828906e2119c231807316262cbc248825b0f32332467e80890ee12cbe233846300e6096c6a64b1380e612a425287990922146c6a5479980e6096c6a844d189a22c7c05f8019014a0334011817108c601cc248851b1a96153425487991625134658f80cd0046062c0b7815301ca01cc59784d116252cbe043808919f20ddc74c8d3e963f01cc01182a3055e0aa4684901b19e52c4e0c5815301ca00ec0318e068f2f05e40a980e500e602fc038806f00c600645d88c7718fe30b46428c8b014a062c2488c8704b602242528c7b1c660a8c6f3477185521e2a1b7c18b0f2d033e83c836f099e00940a980e50076033c066807300e201bc03180790cee1a8c3598b1319d2317c644877102f23fd40e38e6d064a0d841e983c71a812c4e267802502a642721b7c4cf004a054c039858106de42745ea4371a0f2133c012815300e64274692436f804a05fc2c08b130316133c0a980e500760334039807100462c7c26a8ce902de0dc41b78cfb1a820aa474c4b2d8d0a025a58fc18b01ca1e5a589c02500e601bc62f8bab160f13545834581819a02fc01180190b02028a583c17f0fa12c0e01d8ebe95d739bc71944cf80da01cc0378b13004a4234597818b0212053409f86a70d9a41e45ba80ed09aa07240bf8aeb01da01b4039806f1626062c084814d027e36440388b3f017e018c00c80a3099e2d2414484d509a22d3c3cc82a30175133e076806d00e601bc589818b0212053409f86a70d9a1a947168071167e03340118087055207843968e67099e0d840e4816f02f22c7a1fcc17f07f12bde05f8019051a028a3cdc08703c2198a1fcc0df012d0c9e020817d0259070602080df1e25009606880bf09ca0092088c57f054603ac7c5844b001e005483740b38a5613ca012c025022202cc296807300de01b48468aff0a12188c30f8b0303822de45ba854d1062176441a41c1804a044457b80b30a5a01cc03785090c46187c581908d15fe0fe42da807100da12cc3ca81c108aa153459e8b730b0620c20e0c07100da018c5a08b830b0620c43dc88390f3607041934b0381a2033c2f44aff80e601b45968b3308aa2cba57bc07300da2bdc5b58b7508c22dda57bc11316e211545c04af5a0362c72577c07300e2188c2d7479580de01b45888455162d044e22d8794822341e4089846508c6044401280b30a5a01cc0378d251aa6095457e85090aea20be31185c28f8b0ca43b5479782a2136672180788227044401280b320f2)) (q (ReplayFast.packedGroup 6 0x139e2ab84e70c5d2ff63bf87810ebe1c7c2ab85f907b92fe61cd8a5c97ef0b5414e4bef8b8215ca2c2c5851abd2f8621b8bdf842e15d25ebcc07182218ec6064bd58ef237225e8c5d920312f160ce80d8978700943f54bc1841615ca5dfc20b05392ede0dd88a0975b00943e64bab837e060241ec1c310792e0e2e4865696e7082414e4b6f85ae0a725b0c0e91de91aee15286ba969f13ec8004b498c36371a5a3c05f1d9509ce0c982728d1701a43454b4181d241d259ec069203d2ce60749002966f06647bb43fd832e0ff2335c0e90cd51cd62668734966306740e84b2f80860262089c45f02252c9e0ca9060964b14a478d4b1f896a408a58bc0e3012d2c5615c9016838f054c0e3426f855609ba3c1c4ad0f051dce0358772887f129421f436d83520db23cbc1a90f2d034607a80d087f301041fc4b1183563a82587c2c51ff12c2e0d78ede9613046c7b14b0786ba3ed23b2c0dd0ec92bfe1c28da895cf196c5734ae585da2b92145c2bf05151ffe1c787fe95fb0af46b54af78b06198257ac2c101b12bbe305837a95d70bcc1a64ae7876a1baa572c38706f51a4e3498003001e3daa571c61f1e5120e639c8835801e110a419cf7d044920c607386608fa337c403d47b985da0e1c1be46619efa19823dbc4cb035e193c2a547b183c2416a3cec395037e2fba3cdc53f0a3d1e562dc85bd15b11cd622e810c8cbf2a9c2db8aa48b0307741578220809b03c4026455583523f2224ac0e30956383a234c567006910fe2078472884b0f441e7838507010e962c9906686db130c28d854a86a7046c72541fd8ad211f42e6415780763faa09cc1e3046d04be13d8294825b39cc0b340d18512033e02c80a280c7014c3a740278b0641aa012c06f00da04bc0ab80cf025a00940138b0b20f20e9436a8138804f117406680bf00de41e40e88c36804b04b4037812f02ae033c012807103fa00ec22e845f02a6009c83c8c4318ce2eb412d83f915d6311a013c02700c613ac24a813880c7034405f84e502a6039422f845d00de0344066807100c604e46218c670922096c31b8c63188e02242568411054638cc33b87210e7211cc0c6818f0a16314c63286470a95009e0a980e508be117401d806f01a202fc03880270032137c09c8c4318ce10ec2b78c3d03ba39e433c81fb8cca07ea0fec06d025e01bc0ab9079162e429c12d85f9161904b609780cf01a202fc096842508b213943ca412d82ae4234037806d025e033c01280d1017e07f45858b1106a62c5c26f812d09122b8c58a8041095a10441fc86830e4211ba1a9c06d025e01bc01284d506a62b8c2c08b0902f21f421a9cb07004907f6846806f024600ec22e845f20f2319c12a8c3d186e42140728e790cee19e434281fd1c0201bc0388c4303ba0a8c111843f1ee62eb42c08c2f010a042c32f41fd84b6311a09cc06f0f2a116422e8c58825f033c09c845d004a053c2aa877f0ebe04bc39a4139827200940fe814d0246034406680bf09e614ac0e884df15fd07f609c80250246033405f806d00460064279852b0a4e07443ce8171014a2b9209cc025084a0db40fe85b506a605343df813906a60394012803b029a062c0848f0086a70094067815706da07f4846835308d11cd62ab87b086a701c40368063029e2c9c599812d04b62b9c5948041203a0d4a0fec36d019e00940fe814f0e6a1e6c038806d20f22d042bf85bd10711e6e03980710c463c4239ac06d20f22e020fec1fd06da11a63d8855506df13643bf41fd804a048c0a681fd21661eda0fec36f004a05342aa877f0ebe1df439a87bf03160db421280cf01a202fc039807100de137c2a7852d09662bf42848aef0c4e187c3dc85bb08d207f4677436f804a05343d8436d804a0db40a6909c86db033c22e802502ae048c0368831211a4254573825b16520dbc24890b316620224208836d019e11740368071164e0a8c0ab9095004a0424023806d00e22c9c03185c30af209543cd8b2490630094067815700821174036908d212a096c594845d212a01b40388b2701c6018c84e835386a60db21d2c3fb03a90d4e0ee82a301320e94343813b06a51fc636f846e8f3707747ad47978a3605c21b6c25516490a2e1b6828a8f27062c075872c8d3b0c947eb464d854e1ce2097c025021204ba26cc75f0aad0fd61ee85570ebe1c72193c3fb07e618da0abc157004a048c8468dfa82af01b40ab802500de2c3c084907916b6033c253845516ae13640cc864d16960c9c06680bf09d60fd40e7464d80da01bc587807116760a8c07790ae89b3055c03680cf20f22d6c22d8071167601cc0378b5d09aa20cc26c87f106960e4c2d888350c9e19345b083510b0618342d9883089b320cc0368b5d00de2c3c0388b3b00e60ca45aa85b1106a193c3268b610b0620c42b185b2864f055c036907916b6033c253802500de2c3c0848b2b0f26062c07684d51e8601b40378b0f031601c459d806300461b3471481c9055e0aa40bc8b5515ea2d1a0abc32701ce0374067845d08b2055c6828d01025a2f0a0abc0d1017e139403980cf08ba42f419384eb01ca055c1fa81d4864f009401d8079019e117c22e80d1017e01cc33b8721064e347469984df091234bc25684cf882211ba193c6770d4619e4067845d004a01c403784d90f2e41e46268cd902123adc68b879b004a) (ReplayFast.packedGroup 6 0x2a160078951802a37aa428c851150a22940dd892a90a321444a881b9119121460e181bf10a1177625b85dca1fb020413050fb8a4e1e6a87cc05f043143de1c38320a1eb159422785ae8ca3187c328853f21e7130c24350418bb216dc82050f1846a18942b185aaa1df139423c849ea1d30e2c87450ed85aa04ba5f7c55d17dd43ae242851c86af0d5c6ea50e986ae3cfa376c0ef09521bb2873c2e91f1e0e5435f8e3b06cd37f602f8fce8003021400080051bf920c615188309c2b067404681011c2937e60d08df89d0b019474250e58b3235ca75cc0fd00da06bc75c50e3811e0af406c50e1895a104422150df821606240b243ef82361e5a1f1c3ef07c618da86ec19902892f6e0a9815117b5436e2ae8bc0a1b315742e750d3a1a61c6286bc5270a3d37ee6fd8550a1ab0e4c6fd509b81ce01f2847c3932135313e2b18f9896bb313c8478b5ca1a71c2486550d188fe3e12867c2e12139432e171836699d711646a7481598ba189c5e180250c221fbc17090cb102a33ac0594815804a2052865c025102a009421988189cb7396c6ef50c78c3e01cc03790c6a19314b42d850c78a7e1422862c14f029a2cd2861c07100de18343048350a183149c31b509b80e601c40378625203a18341aa4f9587123e52334c1dd0cd216025dfc38d177d2d062538b40962705345894dad8cb636b2097c389025d2cbe0708b2e9fab0e1c7ea4f6d80d2426a1d3c067074d38360338e0c9c4b06347b6473780ce1cda113c583204a389411350bf88c600fc03d50bd8dba19f403c800704453dae0a88b4108ba36443b68013000a3daa85ac085163530166028d9c85a30b6416880d89f970e3c7e550af871e18da854c1011c9d429e6ee8db79b6e36727d0cfa10c55427e171909d824e394284bc2bb20290ee61dc83b701b136b61c28dac9ce739cc7da4dcd8a62373284ac08b0122127a845c08d0122148a844cfc51e8a126283fc14706a141ee1a7823b06a941e63058120a0eb10cc2b846bb81c21aea586c153029a2c32835c24106a941863068609069d416e35a8678a09b168c3075023873621e280fc1af0799407631285aea033158410285729f8f3f1c5474bdd89c6152a57dcbdd1656425c57d5017886213ca801cfef140d4006046808f0701314e62982829f9f02447e74ff98a960db47fac1af06f9259e1ce839b12cd3fbe6b29048937f0e544df4feb8dd214827f1c2b50576173a271c0c109c53f7e1c983ca962f011458b4fd585da0c727e7c419006919be33783029f8f298c1ca8a3a9f6b0e6c1ec4f1b8c4a35943074a139e36284a7c6c4171ee5355e06180c1079935566aa909f1aad3df622d846716b13dde27b81e89ee70bbc17880349acb0bd46b24f63866a183a7adc4ff0c1d359617b8034948b184c6b247e780d21f9a509ca45073e284a7a1ce5306420bbc01a4f298c4e3c8e17b860e91330e5444c469380d61a4a78dc39d07362832789c1491f713c2608c860e9883395c1cd8c4084e707841394f0787362f42548c4d515213c06325860e875b0eac1d64ef584d23bac1314ee39d560c6a76fc39d07ad3b2e311860f08d31594234422f8ace08ba75fc42d09e53aae100820d0069398673084da9d431c843414e998a8e194274bcfcf0aa13a466e58e739faa0c12738c0731dc539b620d843a9acb35943164e5985822b8a271c0d509c5390e1c08fc706f938ae1c98bd0845f08bc2d74dfb8a5a19526f3c55b1fbd3766170861706591ea601287a89b8f0be41bd4a398c26185c30a8a389b87158410185749b830df41bf808f05f136ee046808f06fd0be617c82fb006936b61d784029b530dec6b5c5c70c1d354632d83af0ca935363098e509a9716f43174d4984a215d269fc625046a156c2e085aa9a5f422431f4d2d988e0e748444ceb824639425c1c3851706196c6754c87990e0c22610c1270372308268ec2f320912ffe0df8bfe9a1b18341bd4d0b8ac2080c2b94abf8c26185455f4d098c46183a67ec52719f7017c02d84f299f30f3c1bd4cf39b5a37221c1c2f30705338e11a8ce299df06fc6104caf82e232bc1bf4ceb875e2bba674c55b208d329e6538d5e99cf0b841814ce5870a0bcc1d4837c99c718945754ce180ae0292610c39d18410f6e363871f037e0e246cd837b02b60e4c7c783db01260b2414c4ccf84d6013414e4cc981260a72663c6210ca9331674b8790997f082c14a4caf82e23c8a577caef0ca932ae6cd837b034e05c240bc025102d329e1708e58993b024c7c74c998c3e183a64acd9d060a0b845054c91837e06e44614c8b8c4616ca5fbc38d17ed304e609862c991317b41eb4c879bb218ba5dbcbb71249321606a83ce98f706e462c470b8e16184c7c64c7786b60d2a631c117026931860df84d50aad317e1ca900898bb009440f4809804a202262cc39d2011315e0d383cc98a700bc6b3430785c20c1a625ce710c59311e30d839d0c7d310e1df8c42988b196c3284c438c421962620cdc31e1130f61cd8dc91b763c2261acd9d1bb23722617c61d0b65108621084190ae12f562db861917aa1e3a616c34f184f069408d8170984739643174c218cde37025c1c3af1705306e0df8184977f0b545df46198c32422a609d0c70eed304601a82fb0c1d30360a38fb8980b3f541ee4bff87ba397431547599b7a1d625c1c65b1705)))) (q (q (q (ReplayFast.packedGroup 6 0x19404385a5174e0ab43c587391712063c8e741ef82062e8425384a9239e2e720f6c0fb15c200f407f8b8d02062e8406d80c3031605448ed8b9103da140411b832500f237c48c241ed81b603ec5708103174203fc5c691db172205440c5803d018607bc5ce81ed046e0c94838807883df03fc5c680fb15c2040c5d080db1ed507b606d80fb15c2040c5d080ff171a476c5c881ed03de259a280c4a709522e742808ba2a3b7021c0a8818b05523d043c590cd064a12a42558b9717322e8c5d391d987ca2c2a8ebc15123ab052c5c44ec78542447c7638e669ed306640ca818f17122e2c7b48b8ca3a70b0c017811f23a6183c8248623046d474e01782c30b3a467c11b51d18e52467c6b48d5b173a15e42ca844908be2e928e7c50317453cce7998b96a39b2e5c11d8b8ea397464c5c751c98022088a8e3c06d01f603628e2c36102dd470e0c682a50e713f8604382ab1c513a9e15182a9172a3a9c5c9441b88363f828e0cb9706762e22025ced7173613d45ce80f91afa2e847758b8f009646f28dfc45b237b260c5d240ef83ba0a8c253806b01de031426584c517462e7c04491bd171a063c2a687390e8246fc22a8063173546fe25384daa37b0224253806b235243843988e271bda38a41108199032a0c945c48f69171546ee8d48b9501de00f403e86770e52463c5d384c521c22e7a8dcc0f9200a2b848d491b7807a46ba75cc4b31d722e8a8dac25d17293b267648ba2809710348d484a70886012c3998681235246bc57091b3a35646c62fd8b94a35f03a403e51ad972a46ae12c8b96a353117422a8ae11dae2e6a8d3c5c9174d469619d8b96a34712d422451a1833a2e328cfc337172d18f6043863ca33b2e4c7eb8b8aa33713e45c45195a32e46528ccc015004d465e07782b108ba2bda75cc4ad094e2e7c5d080911d711f962be87e523054656570919384a62e5a3f2c003001a1f921f7cf0b1732064c0cb8b8b07de2e228c8c23b172d463e5ca918f0bde2e928c7c2a701de117457b8b91231b09245cb517f858e193c8bf4de39bc62e34767918b8236408e5c581951f8f13e45d14de383122c245c54bf9804e2e724c1c25f172d16462c1840d096a112a2c5c5910b151f265d787c892ef2fe45444975946a2a2c1ca8a5e92d325a4508839f148125a61ce839b1415259e27d860e914b22944b48977073e263a452c96712ea0e544c145018a02378a44cc889113222926cdc13904d5222681188889427284c7e3448f8712366a1f8c48f07e14626283860ea30f35947db518582a2050a7ecc40d1fb1460e158868e82d705ac3dc51818e5a1cdc00984429b37366c0d3837aa047408c43d517f8c1a171c212517d8a963fac06c517b823e05ba8bcc0fd1e8d2dc622e845516e145de0df8ddca2eb1c7c7325173841e2fba409c08b011e204a84ac52b086642527f5c0cb018e02440468feaa2e30e148004eaf80723abc88b47f59f7e1fd22eac091011e17528b7c60b0c1a16a28b6cc9f02a23122739c2e31ce504362da845f02192de62bf8b7897cf023c04682f31b352ec65d88be6906f1f6441b516b817a006c3a74383811e02341df8382a2d31af436f8472a2cf024404785d2869b18941a645af811e02348b3434d846a16bc306834c8e7f023c046873ea2cf0e141bf4fbf811e02341c38fbe9d5b1dcc7568b26a25718742b1912a906f37bc41b51658ac6183a41bc8370b72206a8b1c03300620bf2586c0311f0a2c3428e516187120a2415c8381034e036213bc38922c209dc6e35161806a05b46e0515f8aba00c413d82fb1f323c546cd84c502da121a5efc43917bd457613d8389025e456e14d915981ea02928abc561040a3ec28aac20b1f61454e1c7820705293b9629f8ee4a2a30e6c8698fb4a29f131477d514d9cde1d928a5c0f91dd545262968faaa28f16cc2e14e3782121e620a0c1090281339e30b8e3719cd451675790e0a20f123407b9106a28709ec7e9514189263e0a850d0a121c144fe0cb8b02a27b03a485f4fa18c2e3e8289dc62506a944e68338508a26f158c2e75135833a3842899c5630bbe173a898cf0900693e4632d838d076a3e42897c3af080144b67c285558aaa1472895c5df0b513bfe00f8efea253039c73c48619186156c2e08bc110c1449e07c81d0a12f132c84b51258c3e152432a4ff583523fd2891c61d0bbe16aa61cc1910312065461c4559931e2f444c641f981ce0a840ef803d059a15640fc41cb8a9a072a890c06501ce0a8405d4e1b87aa0a9470d511f8cf639e288cc39f05d20d92888c27b06fe0dec306811f0f2e174a5d7d11922222eba88ec1170a3d3cfe1ac8f3ea237023c16090a8a23305fc5d7422f8c4608bc87a803495ef12d457b511781ba01f238bcd5d072a1c5a88ac23504c5444e32d83b90ca93c461ad83fe97cf2f9c5ce4bf19e2217a25f3cbf102f62f9a5d7cbb502f22eba888c17d18d91bce36786f2821f043c09f510f9e1204d2886d02b0505307e612845d183d442e2088ffaa21340ac6d9510789721382882c03900f5440600e910097b70ba41b34b0d835205ba57ccbdb161a2be2881c05f006a10c487c46e583be1b92371cb95171e1b8c5c95101806210ea731c03300620bf420d494d8316249c731813c924f05345cb472789121382346c7270d1921364a6884d0386249a87fc01d0e9d) (ReplayFast.packedGroup 6 0x15e423080b1204246d23aac04b1d122e8419d91ab173a04e45c880d508c6119c5cd8ba51ae613d42bc859309fa2e8c5d38b8924021d541588229216a2e640d38b8a80973a245d0804b09521a3e5d191ab043f13d45ce404b8d1e2b847448ba100962e343e88b99035e2e8c2a6833b043e02c409c8b91030e0304775874f171e014c0ee8b9b1bd60ac45d3920b23fd1f467448ba10676087c8d58b9d23f604e45c88e8917420cec0588187055e3b02058ce8917420cec09c8b91010a02c45c581a5034e2e241148b988d1f012c5c68e8917420cec09c8b910d1e0214001800b171606940d38b89173205443e88eb68d1f3a245d0868f1e1b17d45d2468f80962e347448ba1067646ac5ce8139172203548c18ba70b2635cc5cd868f055e2e640d791f5174642fc2a68f0c8d1f3a245d0833b043e04e45c881870d1d460e7448ba10676087c09c8b91030e460a025ce8917420cec10f81391722061c025819d03422b845c58b99010a0abc347433b81d203b419d421f8af2087c8f48ae0a41704e45c882a9240b17245c951ff9d122e845cf840f09b608743a151e9a3562e7406a80c108a600843a7421f8af246ac5ce818701aa087c2298fc5082e2e7c5cd80892409087e09c8b91055e087c5cc91f523fe47a2903c087011247845c95205807e3a128d5ce89174246ac5c4819f171a03b425381a5171602140c38139172201a40d58b99055e1ce43a081ad174615349028ae108ba136a902c139172201a47448ba123562e240cf8b8d01da129c0d28b8b010a061c0d58b99055e38a471380c10e9e014c5cd91bd88aa3c628d5ce89174248145c680ed094e04e45c88069030e3dac57092071732069c5c58085237a46ac85a8e291c4e112422d9209174946ae09c8b9105462e547448ba1240a2e3425380ed1ed646aa8dece89174248145c684a701da3dac5708139237a2e42904c25f124d481e7448ba1240a2e3425380ed1ed62b8409c8b91055e08a48dec57f237948167448ba1094e04e45c8804b033a06845708b8b173203a43bd51aba3562b82900c4b324022e72901cd910ed9480625b84af174e2e7c20e83a4a3ff37c403f51fb89fa2e228fac1a103562e340a88b88a3e7158c2e485aaa3cf1c9c5cd51e18b922e7a09cc1870272479c5c68225033a068c0d08ae117162e8c5cc8755010a2e9c5cb8249048208ec5d28b95171e039c152803d23c22e848f98e85096612bc5ce8b9f0b4a3f128f9c46508be2e6c5ce85a51ae9478623391e0a3cf47d409c818702a203945c48b97035606940d68249047609045cc8b8b17462e945c78b95054a021401e84fd173a117c2598e84827304e48f651a781d6039c19dcb8d044a2b8209ccb97048e2b8409c867f0dea47cc5cc833b1712067c70c8b8c8fcb469c5c9433b972e091c8f987e517460cec35191e7171a06747f48798a3e70cec35181870356069c5c48fe9027d0cee33b91f5027304e45d28245047e2e548948b8e827347b419d80d301ce01fc73c845f171e2e7409c91a18b4a47cc5d3433ba3222e3c8f681fb15c200f419280e700f219dc35191e9172e0cec5c48e8f23ce46845c551e9834206ac0d38b8d23d22e228f7d19f173147862548e84a36b46d45d247e5835e068c8f38b8c8eab47f43f28ba50eaa2e340cf819d03422e245c58b9923e62e5c5c8825b23de1dea3aad1fd0fca2e945cb875504922e423aad1fd02a22e24072818700ca06ac5cc82b3034a2e2c04286970eaa06b45d1863b0bba160c8fc47e5830e035406091e117220ac42be87e5171205445c6819d03422e2c5cc80850652382c07491f68fcb0ac40c3819f171a03948fd87e4a3fb12d425b91dd173947ee22f91f989fa2e728fbc4e5174147d60fd8ae0a3e72e5c1208249172a47c62f88ba4a3df039c5ca51eda3c62e528f5d18d1749479e8f191e6a3d339f45c551e7972a47965708b9907aa0a94072911fa322447c5c751e1a3c2478e1208b96a3c317c45ca450181d23a120f6c2ad174e0a845ca850103d946ce22f80b901560a7c20891b30af204e45c7803d214601f28d9c0ab1efe00f48e6483388be15fc419511b894a103c2374c03848617cc5ca4225809607ee1238b96809703e45c891e100962e746018d7f1dd62e4c0108037171e07840fd404b80962e8c76b8b9b23c22e444c18ba5106e01b42bf8457081a12cc22287311bda181c5c982c1044a2e240cf90a923662e82112cb9113062e942bf8ed71736115c206804b174612cc22287311bda181c5c9872f1b2247841128329172e2e64129825903422e3c88d8b94844b089400890dc83f7419c2bc860703f61b628f0cba713062e942f891ac9e1f096c5cb41439e1e050a8e5c4651c8f114c20b8b9a9807132407c806d011e40cc1608b9901b2391c157819d17122e2c1948e210d5637b460191caa2370b0404780f900da446c5d080ef01b1477e2f98ba6a3bb13d45d14229832e019c1948e8d1c5238fc36d801104513a36005800d1d19476e04381e120dd473e14f82b705722e445cc81e1065208a43548e20a30b2e241a28b988a0316545d280c50182030c05e850115c203f48e38b39a3622e82280c5a5173a16545d280db007a117c03e86771c8a14047ed8b948a03040c5d08501094e12ac5ce85a5174d14060818ba1007a15e42808b391739140607f8b8d01b6)) (q (ReplayFast.packedGroup 6 0x2e4415a8b9303c22fe40db80d70a65111608d8b8b036e0d245ca82b917320ad45c98363056e2e440f082431e950d261a48b9102362e2c0db82c317320af45c983630186012c222850787a60f540e78b8c888b469c37285f116710d268d384f9174612dc8c5806902362e2c042824312a1009e2838026837b00fc72341b7a3f206f45d380290046012c0db80d901b611145c8811b171602141218583096a0d245c681891f16199a283c01508950d2606d8225200a09ce8d48af715c106f61a481b70bd2012c08d811d037a2e641398b9f069215e47ac8507173909ce2e285c904e6183a283c0290046012c0db80d901b606f45cc84451722046c5c58243020e12b47e38069010a065470580bb064a38141e88361164d0d260148023009606dc06c80db037a2e642228b9100d2046c5c58085023a090c31c864b0c9e183c5d181950b8a2e7c257850d01761c8c29d42738c960d2421241b784e606f45cc84450236012c19d8537174212f425c8525036e2b8407380e5172a2e341f58e1e836f2e2c19d8ba109722e7c25e8ba30a1a12ec5d38225171a03ac5ca81b704ba16b20dbc225171a2e4419d8ba109762e742c18945036e22f2139c1bd173209cc5cb83391bc509ce2518445172201a408d8b8b010a090c00e86971c521a646f68e270dbe09cc5d38507098212e45ce8ba10b06466406287670b4d141e08d8b8b088a141c5c845a78e9e2b82283cb9f0946021412180690d321b7c283850d1746131c2678b9c8a0f128c23842738946132426584c5173a2e8c8858b9e837b11145c8806902362e2c0428243032606f429b82730946132426584c50d322e745d18b9f0dbe442a139c1bd02362e2c2228b91023a09cc2bc85a70a0e2e4a2d3c24303c23d4a283c5c71a1109ce0de85070a6e046c5c58445172204742ee80690a0a183c2e382728a0f06f429b811b171602141218193088a2e44034811d0bba1a6436f85a71c0a041c5d18da7173e143459383631726171c30784730822141c5ce4da7971601a42e4827384e62e4a2eec5dd174612cc2578b9d173e1da62e291888bbb140c5ce8769095a2e7a2d3c031023a06f408d8b8b032602141218445172201a429b80bb094617745d186dd0b4e2e742568b9f0ed215e430392048ed317a42e2863b8c92183a2eec4b3173a169e7ac90668a6f008c014804b01b60cec06c84bf174106f608d8b8b032611145c88243020e008c014804b174e169c06d833b01b22e8425d84bd173a2e8c2c1863b037a1da42ee41bd86762e8425e8ba309722e7c28680ad1c0a1c8c0b28537037a365c5c645a7974e046c5c58193088a2e4403480850486169c4a8ce291c4e13f45ce85830ccf254422545a7823a046c25b84b51746369c5ce4445a34a11122cfc4b518062b848c7845d048a199c2bd8ba4888b04740178237088a2e742c7c59f0b4e183a222c11d005e08dc2ce8ba70af2046c5c582431d8207ec570858f096a0cec0738ba1172a12e425e8245173e2e8c5d284110a1a117c81384448b1f07ec2c78ae09d83047401782370b3a2e9c0118029009603647608ae1180603f45d04ec18052008c02580d901b60474017823702362e2c121858e96732e944a6c23f171d163e2ce8ba7096a15e404286230c1e163c5d2845f1bc6199a121c02f053e25347608ba722d208dc1218b89023a1672121c029053e008c0258ec1174e00bc4a69169046e178406c8595174a15e48268b9d017202d408391b504862b8422f813f02a211245cb8b8d0e6608ec34091b9171d090e12180fd167146d6014829f0046012c7608ba7005e25348b482370bc203642ca8ba50af241345ce80b901561ab46c887330cfa460c8d5c45b0891460e5d0900501fa2e34570815108be01fa8b4c94d23c62e5415291eea09b25348268b9f22d23b045d35169805e2c3c2e28f289d833b044a6504d929a41348f782f705660aac5d38b930b8e412285fc37717153af6011802901fa3af2826c46b129a0a7c0178237161e3dba760c2a723d930265938b9e962b11748df8ae08b3b1674826494d97220aa45c982af17323b041bb80310052008c00e82f905622e9c01785c7129a2e8c6088505024125365c882a917260ac45d385c9173e0abc5cc8ec106ee2e2c1b082a3172a00a44a68023162a2e347538ba1017202d4083854d0a1a2c9c60486bc9d832e441518b95009600a414f894d055e2e6401180d905522e4c1588ba7005e36cc2e382d91e520f1a4a6c02317223a9c5d082a917260a8c5ca82af17320ac45d380ab053e041c02584cb17463b0485f83d11bf20f3419282f7171a0f4c1f285c70a9a183c1a4894d171142fe1588ba7098a2e7c2648b9d0822132c5d182a917260abc5cc80b9020e0d841bb8b8b0a1a45a45934ec1856217945d34ea785622e9c02584bf1d4d1f963258d6a86a70a7c254804b06a60ce47258b8b020e047427e84ff173a183c22e87e5173e1434870872b0e5e1ad43918b270a760d8431c83d08fcb1f945ca85c5174e0ac41208b908fcb0a9c15087e49d6f066c6f18339173137ae0cb8067067619dc0058739055e0a948f68b908fa300f43aac239171d1cde2bf825f17491a3e15d8e4e82731cdc22140b19bda1ec2025c68f0eaa2b840258e8917420cec8d58b9d02722e440c380d5018212a4775874f171e008402984531736) (ReplayFast.packedGroup 6 0x121c7338361078e0f9c1ef8b8d0c6e15342458ba08c9706dc5c4804b02b641e40138ba7172a059c222832503f62e441948b990bba2e8c8d381910486021403385970d321c5434886b5020e192c31c853b0a1a4782325c04b07a217241b08c088bbb00a40118031003a00bc327917f18220f422cbc1b7171207ec5c8844506522e641928b9502ce009c5d3815b027e2e74018801d004600a402584b3095a2e8c5cf864f0b9210961e882f9084911165ca816703f62e4409f8b9d036e2e240118029009611145cc85970946129c75c80d9200a2b843b58b8c8b2f2e548d385968b433c2c5d1444582ce469c0fd8b91036e2e243bd813f173a06dc5c480230052012c25184a701b22e8407e900515c21f145c64167a34e009c5d381fb172206dc5c48191027e2e74121810700960b1c1608b9917260ca41b184450b2e059c259850b1746179c726402783f62e440db8b89032204fc5ce82430b0612d401385a1172a469c2ee8329117a2e622d0c027027e2e740fd8b910b0606dc5c482b5239e2e4a013c13f173a07ec5c88583036e2e2408380230052012c2d0802701b60cec8d3858d01b22e845ca8329097a12e45cc8b9717462e7c1f28ef71d59009e09f8b9d096a07ec5c88583036e2e240c8808500ce090c34b86991bda1ccc01345dd827e2e7425a81b717120644121808503f62e442c18e0a8b4304fc5ce84b503f62e442c181b7171206440428243064a382c2c6c13f173a06dc5c48107004600a402580db067603645d084bd09722e8c59b8b9e83f704fc5ce81b71712041c0118029005e012c0fd858d01b60cec8d38ba1172a0adc74f868f1d7608dc25c8ba717460c941228b9f174a15ec59b458d82b607ec2c681b717120644042813f173a090c2d08ba7172e09241238ba515c215ec73f45a1810a06dc5c481910486056c0fd858d020e00bc1628237064a38fa2c6c13f173a06dc01784b5174e0b1411b82f7024107ee0ad81b7027e16348c681fa8b1b17745d0815b0b1a0b0c2d081b71712064409f8b9d020e008c014804b0b2a12fc8548ba501b22e348c180fd0cee2b843518e828bbb056c2c682c30b4215e40db8b890322021409f8b9d00ce090c253859f0d322e9c399859523562e922d0c13f036e469c29b8b95048a07ea2c6c58d23d5165e0db8b89010a064408382431c7d16360ad813f173a06dc5c480230052012c2da81fb058a163425184a701b22e84802810301fa2e345ca8ae102a247922c6c1b7027e056c2da81fb058a14dc2bc81b717120644042813f173a090c5cb82471cfe2b820fdd16f024104fe325813f23422e4209fc1b7171204fc0cc91dc827f00c40148023003a06dc5c485dd06522e64121864b0af21da445e832500962e5c09f8b9507ca0f1c17c876f17420cec31e8b931fae048209fc1b7171217745cb8329173207ec570864b0af2090c08391a70b1a0f9c5c68151217a364409f458d8c9616342cd85a104861da42bc81b7171217741948b99117a0c94018801d004600a4017804b0f61163612191a70ed2192c2bc863d172606dc5c485dd06522e6445e8ba70be22e9432585970b1a2e9c2ee8325006200740118029005e012c2f98ba118220f1c1e891091b3213742458f6e917b0ae415f8b951726469c31e41fb8bba06dc5c4894503f6012c3258769036e2e241128b8d031622f475e8ba1067615e45cb825904a6097c5ca8b8f174a40842f88085174e2e2c2d0859b1b7d22f62bc82b904660afc5ca8b911726469c8ed47698ed22b842ee81b7171222f44a2cb99065207ee0fd8b90917b1da457084a30c96008c014804b117a03647f682c7226d22f607e84f5174212a45d147698c96177419281b7171200c400e8023005200bc025876902a247f45cb8b8d174e2c3c2d0859b17220ca45cc82c707ce1ec660883c68ed302b405b864b0af206dc5c48243020e04fc6c890bd172216948fe8ba68ecf2e647f68b928dcb06dc5c480230052012c372464b8062192c22946e59e42040c5cc8e9f06522e42354c3771725199e1218d5b1726021c742464b8bba0c940db8b890486041c00e802f01ae031425184c7098212ec11b8ba3173e2e845c8819901120cec1948b99172e1cb43a78eef15c205445c645dd836e2e2412181070bba128c26384c109762e8c5cf8ba10332022419d8e3e8bbb00742ee8ba10c9635bc570464b8c962e542ee803108a606dc5c48107009613d45d18199028a36443338151171a40140e84667a34e15e40db8b89048642f45c8858f0b4a047c5d38b8b096e42d2325c5dd174200c422980230052012c081868f1d4644da2eed1dd067600c42298579036e2e241218107033212a471f80851d1a2e2c5c8811f0b1d169e8728ba4800f001c03e4533a136001e00382208a4b1aa43d84507a3c62e42222c6b70db607841a4c329044106de1218107023604745c58085036e462c1a48ba705760b1c16082c5172a2e645c98b91234e0d8c0348445173a140c5d18769173e2c9c2578dfe888b06dc1a48ba7058a2e4422282c11726078412180c305762e54111857f174a0b1c5cc8b9702362e2c1b191a7009609545c785070dc911160db8349174e0b145c8811b17160b1c5cc82c117260d8c0f082431ea10d260db8349172a0ad415b8b931722111436c85250af2181a292c4450db206dc1a48b95056e))) (q (q (ReplayFast.packedGroup 6 0x1f14256832517322e7c327879707a23fa45c58361025904465c68ae1172a04445c8813f17320f545708151015a02e488f413f971a2b840888b910946193c09f836d173e12b45ce85a51df504fe025864f01623fa45c5812d06c2467c1e841118162012c3b587c5064a2e6432783d106c204447f48b8b025b02dc3db850b025a1db2088c02706ea1e5c5cf84ad173a3d6478540b1858a0b1c5c887c51731009e09f8b9d004e2e2c08f80b1096a12cc2568ba717462e7c2e2860f0c920db2058c027171606dc5c48243020e008c014804b02222e8c0588273174e481c26580d903f62e848028ec501fa2e345ca8ae102a21e4a0fdc0b102222e8c1398ba7240e07ec15e8b91027e2e740db8b890486041c15a8b8d03163dac0b3872d15c21cdc49342b5816209cc5d3920702222e8c0fd82bd172204fc5ce81b71712019c12180230052089484b91a915c22e5474d82b50e621ccc6f686810a6604ec03f42b5827e2e7415e8b91235200a40118273174e04445d19097172a089457088310af206dc5c4824300ce02c40fd92071d3643841f78b9e84e702c40888ba30046009c5c582b5172a3b145d0813f173a0af45c8858303f606dc5c4824302ce062c5c6822504e50ad609f8b9d057a2e442c18111174602c40fd81b71712090c011802902ce062c5c682251ef22b848cb8ba081630af45c8813f173a06dc5c48243088a02c42458ba70b0608a45cc82b9057e2e545c985f30c0e2e843708733204a16445cf8d6d173502c606b82bd172204445d1813f173a06dc5c4810701520cec8d38ba1172a1b9415d82b5028a2e9c5c986ab0b0602c2245c2bd172206dc5c48243020e0b1c1608b991726065c1948eb0888b0af45c881111746009c5c581b71712090c083851b173e0224222848b174e0b1c5cc81971d29122e0138b8b02222e8c28d8b9f0a160af45c8813f173a160c814444581ae04445d181b71712041c054833b234e2e845ca86e5028a1a9439d84bc857b111415e8b93010e090c15b8b95234e06dc5c4806705862e640cb8e290d4e041c2458b8d0e5a1db4493824715c112f60138b8b027e2e74285851b0f062e7a245c44501860444764444582222e8c0138b8b023e06dc5c48243020e00bc0fd8445174e16749038237064a38fc0cb91d3173111162228c0315c204fc5ce91e3231d11160888ba303f606dc5c480230052012c5d08f79097a2e3406c818b01fa2b840a881111746009c5c5813f173a06dc5c48243020e1cb4349808908b22e7c5cd851b1ad907ee01180290096036c19d80d9097a2e82088c111172207ec8d391ec83f7009c5c5852d088a122c192802f02222e441618237023e16742928b93010e2e9c2bc81b71712066409f8b9d00ce090c08380230e5a1a642cf8733174211243b981fb173e249c70a8b8c8a4b3f5c72a865b2095122e0888b91088a0b0c0db8b89033204fc5ce80271716047c1218107005e43743568733091638fc0438089001e2e4c5cf844b0af208dc2e583470c1d122e09f8b9d234e14dc2c68b950a4a2e9a222c111172204fc5ce80230052012c222848b01b60cec8d38ba1172a1a3c15b8ba70b1a14962bd82451749122e5cc848b027e2e7408381b71712111486e86ad0e661a9c0888b910332009c5c5811f00ce090c0178e3f1fc2003c5c9844b057a15e47db82368917111409f8b9d020e06dc5c490dd0d5a1ccc0888b910332090c12081fb172a110c8d3800f1c7d11160888b91036e2e240cc813f173a090c19291e3172a2e5c8d38247047607ec5708b8f007a01f434086671d0a1ccc2bc90b883f709241238ba508be2b82088c48b171a04445ca813f173a11145d38583036e2e241218b970a4a03940fd45258332059a245c111172a04fc5ce8445174e160c29281b71712012c29d848b0b1a0c941948f33173114960db8b89020e0ad415c8b9317320ca429290dc8a7711145d38111172a06dc5c4810706c214ec15c8b9906523a1c38790dc8a7704445ca80ff027e2e742228ba70b0606dc5c4804b091616341948b99172e0f940e7448b827e2e742228ba70b0606dc5c481990486059a222c111172a06dc5c481990486041c02582bb0a6e481c71f844506522e345cc83eb1ea911160888b95057614dc0db8b890332090c083872d02a2249c0fdc25915c104460db8b89033204fc5ce8243020e469c0fd8ae1044a2e340888ba5088a2e9c90392090e5911168d381b71712066409f8b9d048610962c1816683f7469c0db8b89033204fc5ce824302ce160c2bf8ba7174a481c0db8b89048606645cb80271716047c083804b0e5a38fc0a8832506522e345cc83e706be0b1c1e3825521ed059e7c58a850895009e0b38027174e06dc5c48085027e2e7412180230052012c15d853703f603648e380ff02062b845c68ba102a2129c58d41fb804e2e9c0db8b890322021409f8b9d00ce090c25184c5097e1a645cf8ba10e6607ea0b3c027174e06dc5c48191010a04fc5ce806704862e548d385970d321ccc0b384c5097e2e7c5d081fb88222c542214167972a469c0db8b890322090c04280670b2e1a6438a86911c5a07ec5c88445172e0ca45cc832502ce009c5d3815b20f200c400e80230052012c2ee8ba30c962e4c21281fb172207840db8b89004e2e9c0c882430062012c31c86450a7614e4285850d173e) (ReplayFast.packedGroup 6 0x2e8426491de805b02c45d08425000e2e74088802d17220a8c1128ae1234e0194043863d1c5215e472082291736105c83391de845300fc23191ae8163001c5ce84bb00e608945708111005a2e448d3804b0b1a14dc7f68b93016215e46ba8b9b007e08a439e8e410db601e409d8ea88453001c5ce84bb016215e4229840b04522e7c212846e82c3062c5c640b184522e7c0038b9d0976012c039858d0a6e3fb45c9802d1722078421281110546009c30386d91c5a1cec733836108e2142c0b080b08b1b08a45cf8089000e2e7425d842500e604440168b910546469c02585910c7a16343b34591822200b45c882a3234e08a45cf8089044a2b8403284250d321b7c0038b9d097615e4229840b08dd16362128111005a2e4415191a7004e012c2ce8e0a8a6f2e640cd818d17463b645c64229800e2e747e28579005a001c5ce81110a6e2e642128b910546469c11491fa8a6f001c5ce84bb084a01cc088802d1722469c0258fed17263f142bc91db094713f4228c4f5171206645d14425894610945d184a923ed1096003821e844f47e4003c007016e1092003c0270096001c19291d5084a001c2288b990096062c5c68eed172d04ee1928027009604ec8ea4007800e2e841128ae10222469c0168b91054611142c88243174e198422c8b9b044e2e7c25ec4b90e4d11162c1857f04862e9a212c111005a2e4415191a7088a2e9c25a8424888b001c5d08111005a2e44151822515c2090c25f857f1b1e2e7c2e48b930c0e380433b8f7123cd001e21e8111005a2e44151822515c2469c0259197000e11742538ba70cc215e425e8b93011e0b0406c806f1712163422285368b1b065c2cb8b98897b00b45c8822515c2044415184a7234e11743308579232e2e9c21e8007097a2e64163858d0b2e2e2479d808d2045165e0cc85a08b1b00b45c88087094e0894570845d02220a8c8d3853780ca3a6a25ec02d1722078404384a7044a2b8422e81110546469c0328e9b094e0894570845d022200b45c882a308a208843708e010cee426c0048f4c88a3065c5c483251bc506f67228fda805b00b41628ba7022246348f8402d80e2012c2288ba11c2e2e7c01681bd173900b62288ba100e2012c25d80d9005a20dc5d285991e8906f62288ba1037a35f45d141bd88a22e84088822515c2009c02581bd08be090c5d384bd082212b415391a70112089457080650fe21a620dec4ad011211445d080710222469c1128ae1037a2e941218ba7054e14dc742803d129912f625e819923a906f6088822515c2012c41b80d9097e2e9c2bd82a71b1e06f45cb445182220cee164918d23622e920deceb703322e22088c111172904fe22e91ae8223044409f412da3ae2e32088c507022220dc025857d0afe2e9c5ce82bb1ce104461128ae1025a01c4039811117222e7422f8b97049a2e3c0ee803d00fa19dc3948e01044602e4224412d86762e9c41b85b5044a012c0de8451172216b42c68ea301b22e4c09682b9010e181c5cc86db09ea47f459e8ba288a306f441b822515c2012c74f8451173a08e45c781110b2d06f60de85068b2f0894570845f007a128c7bd41bd86762e9c1128ae100960ac42c68ea3172604b43038e010cee06f45ce84b50b2106f61128ae12396089457081bd00f916361588837044a2b8402580d7094616342c88b9d0ede17bc5d0459188be19822c6c22502590cee41b822515c2012c05682bb1742036419d84670946132426284cb173a2e7c5d18e8b01121cc471387331bda1a047bf803d171e08e45c885e5044a2b84013804b167a20cc03f8b99064a475c1e783eb171908968d682250b2e2e9a112c983174a20dc036858d174203f40258591097603648d382c9044a2e3416082c717320f548c986e28b3b0c9419491d487430e840b745918b1a2e8407e8983174a20dc1128b8d00da012c5ce85910b2e2e9c25f80d9058a0b041638b9117262e6430386db0de238622cbc98323e1164607e8983174a20dc036804b0afe15ec5c88ba7058a393a2c6c983057b17ec5d240ef89524772003cb9d1722001c5c780ef23bd001e151806b0676128c8ca8ba7098a132c5cf8ba30112104458a80071c52389c2214007804e012c0c78199171a2e241128ae121c21cc43998ded0d020af400340ef85460b242628b9f09962e8c58a80890676128c0778ae1007a46ec742853b831e2e3229bcf69097b06640cd918487430d841d0448b82a247021fbcf3517450afe06d807c857b0c940a54243974a04fc5ca8b9703f609245c8825501fa2b845c78243171a12fc15e83f7057e2e72222c5c901122e7a1fbc5931ae60e942e1841f0ae90afe15191a7004e012c15f85790b8615741f78b8902a21e2c73c800b1e090fbe0a584ff1ec50afe0ee82a3234e009c02582231c0219dc73c815123ae2e2419c8b99031a059a15ed2011746006c8cd42b5810e02145c98273a0362e2a121c10103f712fc27241b7882e0e9209fcf0f174904b6570811181ca2e348d38b9506762e840258b9707ee387a058cd67171502b6081868e80372e345708151015a02dc05c801b00e202c45c88b95172e04445cc91d9064a37ca088c0ad016e01c4015d0cd1721006e00d804b02220aec75d401b804e00ac00d802d012220dc5cf8ba5095a2e742c99068816302c4013804b00e201cc5c88b9d0ed6)) (q (ReplayFast.packedGroup 6 0x2e2c005800d172200ac0088b95004e02bc19f834709462e740888b8f1fb6087a088c007200a02fc05e822515c2009c0b38b9b08c63c62057c007006e04f433b8e45002a2e240c88b8b001600345c8802b00222e5406d80c3044a2b84013804b20362e4c8e6807d83be3b1a01bc00b001a2e440158011172a00545c4800701b6089457080651c0e00dc002803f007a38345cd8b8f064a07ba015c0270569003600580151712001c06d80c3044a2b84013804b02222e3c0ee807d0cee39147008221064a2e5c006802b172a3b1c5c980af07ce2e343c5808504e502be1128ae1009604445c781dd000e036c061800b00fa19dc7008221064a0034722802b172a3b1c5c98223002a2e240578fd71eda06445c5400d802a2e240888b8f03ba01f433b8e0104422e5c005800701b60894570806502a204ec5c6873907ce003203ec111171e07741128ae1007a002c00a8b89000e036c062807900fa05445cb8b8d200a03fc114813f08ce2e545cd8b9d174a128c20b8d730af236348378fff1d190446003801517120894570811102a22e3480280ff172a2e5c12a82bc843f406c5c9400d810e02140068b9317161a741104111800e036c0158b95043e0f4c33d800701b608945708079027a000c088421f80562e5400580151712001c061822515c2012c0578111032206640c58b8b17462e34802813d0cee38042518b9d232e2e9c585864f064a0f3475486a8827b001c00a8b8903162e3480281991746036c1128ae100fe46a410f411180562e5400a8b89044a1f9c57040af802a2e2400380db044a2b840438085015e2e4c5c5869d1be500ae00580151712001c06d822515c203fc5c6818b1be62e5c19283e50022021c042919c802300545c4800701fe2e340c580db044a2b840328710801700545c4800701b608945708b99032e002c5ca80ff171a054401591ed0017001c06d822515c2019400a8b891732065c0058e290db61a9c0888b9106520d240088f668223044400a8b891732065c1128ae100ca001c06d800b0e7219dc0968b9b027a00dc01e8b8f03df078c00380c3017e02f41128ae1004e08dc2bc80351f9e105c5cf823f173a363c5d2413d822200545c48b99032e08945708065000e036c00587390cee04b45cd80270096381c8eb8b8d172e401411d81ef171d04b61128ae1007e04b2005c111173200545c48007017e009c0438089000600345c98b9f00162e3c0f28dfd173604b433b8e01069246445c8412d800e036c1128ae1004e012c1148079200a04b2005c00b002a2e245cc813d17220ca42c086dd1b223d9a09ec007027a2e34113c33b200904f61128ae1001600545c4800701b6054420a4111802a2e245cc8197000e036c05f822515c2009c19281111722089c043808900162e4c5cf81eb06722e6c6fe8b8f067a40145c6815102790cf60138087172607ac0448b9f000e02fc6fe8b8f0016000c19280151712089426691e3020a07bc33b86a31ecd07be1128ae1000e036c062807d237207ba09ec13d1be239e219cc2270016000c19280151712065c00380db044a2b8419c8b95020603fc5d08b8d08c60544816807a8673089c0428b8b00160c9400a8b89032e001c1128ae1004e012c19d9005171a054409e86ab0e260e82113c325002a2e240cb800701b6089457080650e7238a433b86a70672089c1148b9a867300545c4800701b608945708065004e012c5d0900502062e345ca8e7d1c4a47145c54227802a2e240cb822515c2019400380db0e7219dc06280bf017a009c26691e3020a2e5c199833d02ce2e3c01e91b91d0a07be5ce84670b4d059e0f1841a8223001c00a8b8904362e6406d80270096189c3bd8355171602c6179816e802b001c06d822515c20194013804b002a040c07f8ba1171a02c439481ef0222475c2458b9717220ce427e8b99173a0634157845d107104460588e01000e005408883250c4e059c5c882db1d52089c5c982f306a60ac46b58ba686a7059c5c880b11c0204441928ea91726001c00a82db044e189c0f780ff171a036c1128ae100ca3d041108b8f001a093439c8aeb031242fa0f7c00703de0052113c167172202c47008111064a3aa45c981d9000e005407f8b8d02062e8406d822515c240445c78f410b0207bc05a82b117322e9c6ab864f0c722e8c2a6853882cf4694088c0150a0e47e40588729000e005407f8b8d02062e8406d822515c2009c22e84a7163e43845d38b9f0b922e4c1548693031e0fda058c0150a0e19dc003801501fe2e340818ba1044a2b8427e84f9173a2e8c253818f02220abc5cb8353173100568fc8b95044e2e4415181670cee1ca470080b1084a11141118015088d10960b386770e5202c45ca822717220a8c11280071c02009c5d08105094e110c00a8221064a3b3a058c1670cee2e541138b9105460894570845d1742111427c80b11745059e013804b02962e541138b91064a3f1c151822515c2001c2598111031e2e3480291a9027e14cc0048f4d0dc1044600380db044a2b840328167088a2e8422e8110844f009c02591a50295044674d8003027d02c62598729000e036c1128ae100ca1124225845d001e401429d8738805b15e42244007805a001c5ce822708a100b60168b93011e02c45d08007173a01cc088804b084a036416091de884b04440038b9d0162) (ReplayFast.packedGroup 6 0x2f5c1a48c4919fe334468d8cc11a2e2f1c033818b0546011c24a4349894600540bf814d1751077664d8c33193e324c6478bb503ba18f41a447f1886210e41c4803502de406406a87f090730e3c31a84f31132182427b8838913318d4279855d11230e3c5ef910e91130b3c16b917c90732f7c88e81349067211448f81c3125d20c686c8d79052e013413042c59ab608dc16290d88fe315b42b7827903ea436416285e88fcf05e47da47d18736375a3cdc53f0f36187c32a8c99034e45ea3e2c53f0c3e1e5482347b1837e39ca3cac4f91eca147a3c9c96912e91e2e29f8ee521f6187c7b290528ef70e6c865477394ae252c4fa909f118507c64aa88cd03e2049c4fe41f194ba2a2456988cd12ee27f41718e9083cf1834039843b1f9e079c0f88573074a173a3b4c547200d12ee25d85228ecf047c0ba4759838619fa1a4c2af06911d5622d8b7088f711ec586473787124442393c08722411c56073807e8d77064c35d471388ce46da0fdc10303f511ce25391bc868b0d1423942258c460892057c38f015d1c462958ebe8e1f0d6c7c846f18ac6448a377c0dd22091b9601c91168dc70ae46fc46e18c4643d236fc17921bd1b7603890e28db3149c28e4177834a05da35ec0f722811ad62618ff8876f0edc72c46ad882e13ca354c6ef16051a762e685d309922bd234cc3851b811a5e6cd82688d2703cc7c1419180b63742087c191021d1a3e037808f03ca045402d80351b6606ac1b9812d1be90fb602c8419092210ea1f0c3e107da18da346c4571fb11a268568d248cff3ed472e8dd287eb06fc1fa467b8e060cb2333c35b0a1f196c2874661a2ea1e0232fc23518ed192e1c682d5197d19262cf8d5b06f519168b68b548c7b1b643428b2e8c0f388c0a545dd99c211fc0b945a98bbe3dba2d3c5d30b9a0b042f445a58ab634222d1c28103e916866498c3f02a22cea2cfc2c3046d16760af81b9072a37747cd8bda8b3314c43a5450f8a1e19522cbc3af0a1e35422c8cae30b9e09ce1c982728b1b196c1c2912e8b0314fc7d54555808a109c34680968a772244868888e8a73129c7b5453783160722299c47f225a13ca03ec55d016a2bcc5928057051a01f2287c65b0806100484b86528a0f1e34384874d1bc113c60398f8c897705bc0ba81a90a3912c60618f2c8947240c49f839d1241122e773865488e706ac16183c688e312bc7fd4451827e129c8514449871209ec8af8caa888f155429144459f4a08542ba442581e6105602a80a487ef0854077c63501de3f0c19043e58a623a5a1d0c5510eb2143a1abc5d30536131483143538f2a197a1a3c03305060b040fe433d84f60e2414d433b86b60d3a19cc38f1e850af621a80b2856b0e2c874805b06ad084e30a8ac50426185c5138d3f158509ce1368364848706e482a42278c5e0554358877e844b159422785a88427184c1098ac88447346467b8363190508861c78fbc843f0e3c1038f3e842718542ef8ac483df152478941ed8062008409a41678122130c8094165989a302c0a78b5a82c30674893413d984e3eda09dc5630aba170a096c56920910446154863c81df10c421c84f11e8502fe13d85d281732c9421680350ad60a0405ac47f0ba502be1098133064101f605180f71b61012e3188037893239dc24f402b833a314c00d8fd4804f082c5f7401b822e05c200ac88911320e741cf888a801312a4071850d02ca1af470286df0d1211cc0048096802303b479e400b87160d5a003c5e9098a174a002c01b1722478c00a832500362e441128ae1002200140038b95020a0a9c150800b174e2e4c5ce82431ab646cc2da85a320e62e7a00ac015171208945708011171a0544002800701b6009c0158b95020a0a9c15082a500162e9c5c98b99173a090c22f807f203619dc7018b8a8057006c5c88005002a2e24003802b172607b43aa402b80562e6400d8b91002a2e241128ae100222e340a8800701b6009c80d8b8b0fa23a3a015c00702062e8400d8b91002a2e241128ae100222e340a88005017202d406d87d100f219dc6f590b680372e5c0028007017e3a9c5d082a3172a096c7864011800a001c07f8b95054a2e641508b93054e2e9c1518b9101720894570801123a219da008c00701fe2e540058b9d000a0a8c5c891b92399002e00282a517320a845c982a7174e0a8c5c8919f1ad10016003800b00362e7400280ef2009001600582250056001c0828011173e2e3400d8b9d002a2e24570804b1722001433b86a31c023f142bc91c90ed9004600a8b89044a12c42578010800b2e340258b91002a2e241128ae102a200ac0038105006e002c00d8b9d01b601e40968005173635d42bc92032179012e8e6801517120894570815100562e5401b800701b6030c0258e790cee19fc72286f5015e2e4c70c807d173102be0158b95006e002c00d8b9d1ab635a42cc91f1174d00ae0058007020600ac5d0403780160c9401b8b91005600545c48007044a2b845d0900502062e343b58b94806f0c9405b80151712001c06d822515c246445c7802b200a2e340a890711cf100ae00d80ef1739006e00a8b89000e089425384b509662e848028011974e006c5d1400d85da43da005c00d1722002c0038015171208945708151171a03fc1138b94801700545c4803702c200dc09e86770e52391400a8b890322))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22da300c7a90c6a1eac455887d0b13405c279862708721e1a143c67305c60aa40e086330f3622043d787b3117222a4424862702be04a409282871192218446286150b76377c61187770efa1c243a6875721960e4c32a86eb0a5a175c288860109d219a42c4479b902e0aa40918635024e241c3e9862709e6252c3cac439202e1e1e6b28f028e9718d42798439202e359464c81211f4919ce1c78389071a19cc273874b122e049c449474b871218d41c6838f0ce6048c27384f30f0e16f43a547879222049c446474b8c5e1dfc3af874b112a10cc447474b8386049c2ab84d51221139e1c4838f139223a44e184a3837e122e26a85bd09cd0aa61c68389071e0aa433983250c66128c48b88411abe070c3bf900918b21d7c1c9891d0aa2187c892848a89470e341c4838f055219cc19286330f0e27240df8d5f201231643bf83930e96128a3c3c38d07120e3c1548673064a18cc0938893037e357c804877f072600543a5c75f224a187c6e7848b8a5a122a339c90f1382049c44542a983820e3415482e90c2e0c94091838f071218d4319862d0eee1c24279874b03a60d7c3ca87871012187c3398bdb06d60e4c13691250caa194c0b984cb09f2179c5d78c6d18560364831814d013e3c5445847958c2e18b43bb870905d20c943c38bdb1bca005484e89d88f0f057c4e88773a13a227a3a5c9251f762482154c2e90c2e0e546af9009065e1ddc3ba8b130e121c043528d5d065a38b4138c2a903c209c2385c4c5090d1bce1ec8e5d1b911b664f88ddd11f11906306863d828e048230cc3491d6907fe0ff82090069163e07582cd0de607321a4c34912560e7c47f453d894a383a29dc6130c5a0e6c3c08a450e3e17b473244d187b21c6438d86f90ef23e8a251c9bf139912567ba809889270e545ed434987360e5448642af837e3ed214bcbf5218a30ea143c70b0ef507c62c7835483cf18d4319878a83bb070c0dc89168383079c23b8635071218cc0e081dd0a7e43ec3cd8f65169e3ee20eec1c103ba079c31a838908f6422c14382bd03e21ea47f78fab0ac614b41a988c3119a233c45584d519e507c60e081e70c6a0e240ee838f071a11fc7d584bb0a5a3ca42b1835303e218bc3ba877f1ac21d7c14b86130ee6186452d8759150d0a5e56a874b12ad0a1e0f38635071211fc22341f183e22b720e0c38f071a0d7c1c4838d0c660a5c1e481e708ee18d4143912d0a3a148c25d80b30a8213d47b281d3004622241578afb002a070468a8c9f189233fc6898b55092612b40758f6b1a2d0abe040869509a10a5e29f90fb0c3e19540d3848a850f11fc0f341c1879200546038c9f18922f1c08481c083cf18cc0ee838f07120e3431a878b03ce13cc09182af116229cc5268abb0eb22aca0f3c38d03ba18d41c4834903a60e3c31981e70f2a1e2c84584ef07da106421d801919fa014c1438297059e0b5c24a88b1055e120c57d80d906be09042a086270a3e411c735913b05be278c6a68aba892b0e3c45889e3024e24e2143c38f071a0a1c135835f04ca189c19985cb0c1d0d2622384bb220213ca0f3c1dd071218d41a4812309e618f40ee882f03ba18cc31a83890692048c2798419087600645a383ed0f161e540f38297092a142482381b7226d125629e85411111079e31a8349024613cc0ee8633071a0e241c784190876014c00c83ed03a61e2c2da850b04da0a1c24a852d0a7a150428d827503ce45f408284cd094618bc3bf875f0a9e27845388a4b187a2ada251c9e7024e24f224ac78b0f2a16d428f850902b61e1c16f849503e22b0224ac62f0eee1c241b58a51138a244c447861321390d26319863507120e341c7878b0f2a16d415784950c5e0d243bb86270df21c2425184f50db2147c823878702b6158c2c982df0b9e0c14136836b1389128e2da86330c6a0e341c4838f0f160abc317877f0ebe1ddc37c84950692074c3ca8fb90a7a150429d84f3088e07b4320879d19fa013c02a84a311120a5a251c5410a7a14b41c7863504ea0a1c2e5917d2092041416f84cd060a128a3cec635211604ec7f7453b8c6a0e240ee853b0c7b440425d453b8c6618d41c68389071e077427787950b6a1e2c157849506923ee42a0853d0a5a18bc3bf875f03a6142c1f684190a3610ec5a3801900a6079c57d824904b60a5c13a85c90b9645f46459049020a2afc16f84cd1bb6128e2a789e0892b29dc4e78c3514790d261a489e911de26e44e289e1073606fc7d04349869229445258a0719de244a1a4c2e3186a376c30b8a24855f279c49e8a4f14ea2ad43d88ac0851f0abc1558cca83bb0e341c78839086618cc31a83890f1610c421c908b0a1613bc0e981dd0a5a150427b855d0c1e0b7c8bd81e7051e20a4428893f13d23fbc093835f17d90a3e147882713ce24f453a8fef1842288a147c6131bae0a3c4e7909d12410a3e1cd839d0ff2400a0f3c89d116e14ec3e888b483bb18d41c4879503ba182467441dd8c6a147c36c83890f2a20e4219843108720774284860f023e079a0eec6350a3e056c36c838d03a620e427783890f2a18cc219878b08720e3c845860b0c46189c40a83c906be1fc401781dd018a1d3c57d889d10fe22dc42388b5111e22bc62c879d02fe439a0eec433058a2f041c6838f06be15bc1c4838d0792074c26e8831050e172414781dd10a2) (ReplayFast.packedGroup 6 0x6fc0ac83090086125438e4043824e06fc0ac83091002200c6e583dd07260a9428a875b0eba1b043578181030a05540ae80e10086388471f83a70d4a0e8423686628a2b06fc6e78fc10a5a195453144958d621b143af849482b31bf437c875f0b123f045314077824e20040df83051d221bf437c86b10d8a1d7c38c8181030a0f740ae80e1054a29246e781590a5e01dc7074513824e139a269c1f10c810da61c6814315120e340a18a7506cf15748aa42af82be084a0bac17502e6309c01880d508a61422139c1c1071e050c1c4838d0c6a09cc47c89d713ee06fc157875b0aa613544ee42af939623e44f8815f13ae27dc0df86c10e121b6424981230dd627f2139c38f071a14b43198143038227c44fb85311406187c32a839311f2275c0df8fe5071e0e244e588f902be1c243a6836706d21814136851508d63c544fe41dd828607041c786330c4609cc4fb89f103ba14b42989051140507761c78143071209cc4e581dd038227c40af838d13ae27dc0df82af0ce90cbe0d48172855f272c4eb86230c660e4c1cd904f140509ce1c6814304e6188c5448a75065e42ca139c1c10712050c1398a5303ba29640df82af09a6298c28986fd0ebe3f02269c143071209cc44b8a59055e18cc2698513860a0b7c288c5631a11134e31186f90b1109ce1578143038207743118273037e144473984d28a2307740e08143055e09cc273cdb722ed09ce1398ac689a72b446ce86f90e321bf43af8633180a0f641c984d18caa14b42fc8552855f077409381c10286048c45f8389112e057c3e187bf118e06fc311863322a20a1c10988d30726221c32a81f1119a13e43a542739b3a1bf43628ddd03722182109c3950e0e124a0eec143004e25520e2c61f082e1da42294143838a050c0ee8d9d0dfe1e046a581c503ba050c0e0838d0c66084c1399043055e367437c8719120213446e5884489a3189c6ce86fd0ebe0e4c1cd89350caa14b44198550855f367437c87190dfa1d7c3628633037e371415791770726285c54e86271bf509ce0e0838d042607740a1891f14ca09cc44d4213871a299c0e281dd05c6050c0e084d1125e057c10944d189a207140a181dd05c60704109c2131ca113460e2814303ba367437b8e3b05c60d9c1c9877b1f2636f454f863304da2a8c30f86550a5a144c2358f1483bb0e240ee8a570aba455452541dd871207140a1838d03ba13442c28a0489a30e240a181c5071a0774487832509a2290c30a8c130c5a1ddc3bf86c10d621d7c4458495837605640aa8181030a155c074803d092a3882268c38d071207740138a40865f156c44841dd83820e240e281430c660cbc48a84d103ba2102268c4d10726134c72883050c22184c37e853d1239134e2ff82e10c5a23f43bf86270ebe15447e0852d0caa2472197c1c5028606fc19783dd18961c642ff9086865f17dc0df86010c5d07160e281c1071e0e340a183890c660cbc434887110e621ac0af81bf17561b1c36287630e3a0abc1ec88770726187c32a83f58a5a373a197c389071e0cbc1c684e713810cbe0e281c1071e0e340a18633065e274c4f581b90b3a057c6ee89bb0d861afc36286270ef236f438e83d907ba3ed41c989f90caa14b428885fd0bee18aa197c1c503820e3c1c68143037609cc4e8875913e607041c7838d13a2187c33481c50bea17dc1fa42738376377436186c70ef21d8c31785f50aad07160e0838f11e223cc1c488e9071a23ac13988e7072a0ba46af9009065e1ddc3bf878103860714384875f0e3e35745ed83d7054242d429784d30a9d09ce0e0838f11e223cc1c488e9071a23ac313858711da16ec139877f0ebe3f0433488fa8b770e3c2dd88f5004e23da2c3c38f11e60e3441e88ea84e70e3c6e488fb071e377c31488f70bfe13542ab875b0e1209ca0f8c175006207c2154c6030b0d050e0e0838f02860aa409183890c6a1bac4de863507120e3c0e0812302862f0c2798787085a1e6c0f8c6270ece05cc61380d503523c4c0d381f108a51e6e15e84f3085a1f8c6b2863d0f2b359401a856b20911e1e31a8389071e070409182a90286278c375cbc309e6405c859843913721f643c341438552048c0e08389071a18d40a186eb09e6405c21c879510121e1c47f812710f51e563e581270f4d1e1e6b290491bce3e94320817301aa06a42298f128dd7050c1c688a1024e2492373c39b0de516263ad8719038616246e5467f8ab615d2139c6330bbe1bac13991368cd318bc3bf875f0c6641542c4d0d50aa114f63af8dfa89d30b8c36186bf1b6a36f471d8e570a220dac27481df0dcd0cce0df87190e3a1b043a6875f1f1e144c2a980e30a790a1e86983d882870a1c0a183330b1219a431786738b7a24c2334c1c317f9162619982870386050c2c486151896070c30a862d0c031dfc3af85f90aad16265d682a9024618d427990170872009c48587d50c4e1e1a199c143175a0aa40918635107e212c313879f0f2a13ca0a1c287071a074c33982a9024607041c48633024e06fc33f86010b12220c4678627028616ec72d90d520a9050e45d815f037e220c46585631e5241240ba8c6d06620cd41998c6f185231ac1cb83990285162609182a90ce60a1c09386010f5206fc31a86330cd2009c09187bb0b122212334c67f024616ec72d90550a5a0e4c859887f198e)) (q (ReplayFast.packedGroup 6 0x2eb2037c02300e201bc63b907706520e4c864882282c70bb40b141d58a4e13ca066c4a7088501ce2858486804707540128809019a008c3d4807306b21fbc40f8bad0372402462c8393072a208c3fb87b9218e05c2039c0250f522f0c03981270f9901ce0ea802500e6207440f88090c2a18b43c0871f0eee1be41af8bc30f5201c4037830505be205c40a90991b9501ce62e802506e201cc1b1882286e300942bc88190b822072039c07100e616b42eb80251012055c522908f0fdd02a6054807a865301cc0378fb883ab2024038806f00da009462e81d5175a1ea40dc85a118660dc43f7832920110dc6038806f0696430c1c9802500e601c41ec90550e3616d43bc901d0c5a185440e436980de01b457d87a886c701cc03883498ac6177c6174345870a0ebc6dd8596866708e41288bf085570aac5c08ceb1aa50b9e11f914685cb17342e982c122190aae39a875516ed078e2b081e30ae50a4e149817d02f62fca149c00502f22ee2145c08d17890a1e021829c82730f1c62283d0801f4604007813884e7031c7df83cc84df1cac0fcc6d3085107c624b8f8283c302fc2628f9883bb1b7c82d8078839f073c5a985f31701073e2f785f116a107162b582790b9d07061c787e8836b11cc7c08f5e832702147494189834e0dd48bd416981ba2bda0b1c3af070a0dea0abcd5f1ac6311a095c18f033230ea04cc06d009e44c2034c1690a82147a00ccc0b05fe3f5400c8f651902042c04c838f071601a419282eb1f6606245e6804102fa058c095869b0d6638040c9828b068a055c67a419382fa042c68b8f2519ea2bf471141639eca32040be804102c632940a98b5b049e095c6828d330326345c35d8cf5201e0b042f88d3483270a2c1a28cf50d1633620b1cf651902067c6c284b1039e2d6c80780db01fe33d468286bb1ffa345c34383450db6055e7548cd880d302641c5838f0c663f5400c8c0b02ae047418f8189179a01a40d584f91dd101a67b28c8102fa042c68b819302c638140348cf50d760d8c1558d0504721ae466c40699eca3204042901115fa403c1608d0519b20a7c69a80e100d202ec25b84f91a61058e7b28c811a2e064c792816319ea0d2480782c10cae141432941579faa00647b28c811816055c0bc818482af02641c5863300323f540a581ab033e449468b8ca50c32214204ccc0b1faa00647b28c8100de3754191831d20620bc404c8d050522404411c8bcd19ea3364020817d03c201a40ab840b1d55055e0858085002e1adc79281568133375418e82f1003202640abcd1701cf06ac0a54099863a0bc41918dd518163f5400c8f6519021fa40c48bcd02fa1aec67a900f01a6052a00cc0990032077419140198032341404c81b5189a3f541c7838b0526417c3368cc31f6600745ad81651ec232040738ff71a2d039e89486771c8a039c1b88cd915fa33d40ef826e8033026404581b51faa0a44191831f1f6618cc1c7838b20be182c306801900b215d47f98d170f26194c84b8654813306d47ea8c0b179a0264191831f1f660e3c1c582f11ec232040be81571a0a235446b88d9072a3fcc68b415798162f340da8fd501320c7c1788f61190205f4191838b071e3ecc62682ff0382235446b88d903e20e540d08d168133302c0da8c4d1faa02646829011047233d466c8157038a0ff468b41c583420fac15c86e3078e0bac310835082af093c0b24099979a302c0da8fd505fe07140be8c811ec2067408f831d071607c40ab8c0b00820384343809882af39040fc815716b507e60ce8e4883e339240b241c581c2302c0208c4d0212025c343869f0256452c0b241b59816313408482ff194a05340e281b5179907160e2838b071e32947ea82ff0cda2d6c0c48cc3063e3ecc17781f10186030407a8283078e341467a8d1707aa07e20f8c1c5071e062418f82f10c1a182c7d98ca5071618d43198c0b189a05347ea80a3014e01640678575109605e4640917b034e1e5c68b86550029062602b8189014507166058c4d194a0bfc19181c5179a077602b8189040e028a0e2c14d021206d6020817f02561a7c34383f8831303cc6528c0b01e22d6c0a9803b01ea341406d8fd505fe06d46268f651902042c0bc818902561b2c35083d307aa19f468b8e33068a33620dac0f301e2329460581b516b501e601d80e502a601e20e0c10901c20104095869f0ee106160a5819f1949060e04382a11c51060608184e482bb1e0c75290e082b309ec86c4155998a2f420a1c60b0c1a16aa067c49d019e1262094c1f71cad04961058af280ef15ac0fa40438712050c13983690086253c48d8077024a070c42741258246367437c87190dfa1d7c4a78633180a39cc1ec895b0726187c268407792aa42cc49e4043828607041b482730712010c52c8077024e231a03bcac71b3a1bf43628ddd0372231a021c36902860704139804300ee049417181270a263a441ca8a2a824b04940af88be824b06fc109888680ef010c1b481bf0286070413981dd07120e3431a86330c4e074c0f88077117e1ef446887c1115a057c273812302520494279828722a20e4c1cc839711a619540e2852d09f231c42748333185211040c183dd01c21cb203bc1bf0c66049c2898d9d1ce61be42c48ad0808707041c4814314a60da41398633112e01dc30282e105ca0b9c5068627024e) (ReplayFast.packedGroup 6 0x14be6998b5b08ca347a249c5970d3911163bd87e71b390fde80b84f3087214ba110c395092605e47d0421587ee1ffc10a84450442405c21c853c8fa7139c18e47d18246376a3e6c4310a791f2e013820b0f751bb615286ec8f83103422846118a9218423dfd17908b22d7a3decd5b04c10ade15b82368f770a5414e8d5b21f9157e7d890950abe42ca222c38f1ca611142ba860d015d1ee63dc8c91176e2a020e5c0ed039514e6072853880df069c03743a787120e9a23dc52908f50d5e1ab85ce8b5b022c2d6445188ba114239fc617219d14ce2948532832b03ac8e14011831e0042004c195001102e681f80b88397063c0e543f78ffe0fda222c7ff088909de39f82768aa736ec2a9474b8b821d2a3dcc9251096070c4a547b39a4234a422a8d328f5f0e243d747b1813e2dba3d7c48f19f11e56311860d0f2a14f23d4c30f0ee11e9e040829c88d31874234479d815e39b23cdc851195911a6234860e8f2f3efc1768fd5026217f2139c0c904e51e5622785b28f0f04c41834779841a017419147718e22139a3b4c6af0a2a0c8a273c2ef0d5e0af429e43c187860f0427343b995c6151c1dc4763809a40323aec1bb0aad06c61e481d303611d6e30b86151461077628681dc8eb306240d38fc906391d560d785088d771aec14a474d81e60a621b5c15f06d5058e0d481628e97156c83a473588620bbc35741139afe0ffa086c10d02262dac2308b748e0f3df45ad845f1a491c0607b8ce08a47149c28e85230c1e15048bd46eb8c2618fa371c23d04a60d4236fd0d91e2a1794243426584d60cdc13246db8a7e149c82346d98a7e1472365c5b51e6115c62b885608d8b083c79f46738ce6106e31388370b6a15747cb8f310d862f0468585ef08360bcc17245618422080c01a455f8abe158435743e9885e1a721efc3df07d11b0e2ae8f288d7f06bc2a54571882e15c235dcce10531111e29384468d730304062854a8d6f015414e46b387760ef406c429b80860a6a357c1330d5d1ac681a84cb15cd1a6e17983a9185a3392339c3530ce616f431388370b6a1a2c45582350c261b843588a6906b61a8434d8a47213e276a358c5bd115619cc0dc85bd0d16184c32b46af826200d22d5c5630b551a861d4835b19c51a6e175800b0d361a7e08a83508d3b1484824469b8a2a43a234cc6f115fa44ca33ac2ed0a21012e23e804a8bc319d4283821b132a0d4c40d838505aa2a4c13d812f189e158c2e98fdd0412178423e83ad0aa519d610d85070d3226544ed83fd0cea1ddc37c8a1905c20c0c0fb90ec8d330ff43458675043626543ba8d6104f61a645728e2b15491a6613d8c4f0bae3f7c57245b18bee17ac69645078d1616c450c439f873e3734298815f0a0d18b60d08daf03a116c64988a6918f622aa10dcaa7148e2864174868b0c26086c4ed8931213a22aa10dca4707fa2aa450c85b10b6a0d4c10d862c8b6328641fe8aa9073e37242d887770eea14b43848d61153e37946e6815b21ae2a62330c2d521fa2fda196c35d0381086e1ae821a82230e7c174861302ae357c62f87770eea1e045a4818f0e121c0438f84b722320cb473280eb022118b650c868b14d2055c6af85f10cc1086e30d839f05d218b452287750bae1c04196821b02863f2c4ca468b87fa2aa233ac62b1b92185c50e467186a63462334c5e120ca13047b746678386317a331c61d06890ff61fe8a93132a19062958d9887b709ec1ed43fd87fa19041a983291329195e2fb8c4a87fb29a44988a47154e2a7c32081bf0b6a0d4c62f83fd143119065538a6912622a7c31781bf17f918ce09082bd006918a616782d701b1186630e85df0cb118462a380d888eb11d40c046059cc610ea2c6c5c30b13099c78f826282d72e0c28e402b875e0d74015858d1b5a05ac16d81d085170b6c2c4416382e20bec6d4402b875e1ee40b182ed06ba16346d68fcb05a600aa053c0f5014d008e011828a868b008c1a2460380461e520c8c023032107fe01181fe8c03008c34c45ff80461a72287c0230a1d0fde01183f68673008c19c4445804611120b3c02302cd11a601184688bfb008c76540ef804603ba2fcc0231c2d106e011841a8bdf008c6fe40ad804602b22ddc023230d16b6011916084ef008c13b45ab80463c6a2cbc0231f4916260118eb28b0f008c88945858046440a117c023045d154e0118dc685a3008c16843b980460ee22a7c0231f9d0eb601183ac8a7b008c7b9452f80463d0a290c0231ac914560118eaa85f3008c17c4505804640ca274c0232029139e011900a89a3008c7c444b180463de224ec0231b05125e0118eba81b3008c06c4035804600d224ac569193111b60dc8127215511067ae85208853188401183b50ccd0ff611a86f087d744ac6bb85a8878f18341798b0b0b9d0e9e13d8d0d017d0e8621c905909e502e601180b9086a2c921ccc39906ee43421ccc47f016a17442b18f0a872f008c875803486e3183c1b4c0231da50d8e1078f968653177c627430780463b8a158c0231d5615a430741698bbe412a038c6710aad01be1bb817280db0ac40b44025881a109a011c06d0046009416a87de80db01b41948c5c80db01b4846836880db3174012812300e201b413482610b6a07dc03787ef1abe1ddc37c83071786083c40c4329804600941ad835d0f521fbc3f58617219e))) (q (q (ReplayFast.packedGroup 6 0x3e5c2e08af3058a09a409680531fc609822f0c38f133916262c4857f8afe002c00a83870b3e0b762778af283d7035c062800705ba07ac130459f8792170c3384589802a0e3c5f7899c8aff00541c7838700162292063cb2b018e328211bc2670b1208dc089457581ae32122b2c20f15e5148e2b48347868e0a0a28ac5a701ae04b2278c0c3018a17a225dc61b0c7e19ec3c7445d96d2351422e8d4288eb170c1a98d46856f456c14a426b809a1ef2133c26b056e099a158c08f01920ac220fc5d305821732209cd59152909a61348af28223215c433885910aa41040884409837606e454143d183a60f2c3cd4323918e06fc45143158b7a2332139c7351f3909a62a782e4818f116465140158016005405e8fbf04e6044c81f90310196031c0e9854b04d219145ae87ed0ffa1fec40342698f461ed43e387a50f3e0e7c3d64237818608da131c0fb0539005600a81c1001613b432e90ae809710b40258f26817300c42938485097500560058323040208343f38031041e0054176826302260204060831501722672131c00b06460804107820d002a0bb43cb87e70b861924018826907a20c54293826287a3034c06082dc862b05c472140158fce0054388899c802b1f9c2b481d3062a144430783530b8613fc00a823d0226030c0628412802b0f240e98015072f1ee4656438b8e6a2bca191c00b064613b4768435d9e4e2672196c61f0bca3a6218ec60d050614f2183c47b0a523fac01a42b581aa169a158c5690fde361c2f4428388fa174a131c20d04020ac427b8396847b2d7c654815118a108962db89ae825b0a0c00341139dd61d3c027832280170d74005838b022643a415a82eb0c4e08f41a8874f028e02f409683068227044c00587f51b42083c583860b0c1a0bbc04c84310ae9044e089800b0716081c16a87a68227002c112823d049e01443d0838b04ae08041318fd5063a183429e86e1022635fc6d984090cb61fe2131c00b044a095c131862322f213ec161835309de1eca161c5e1154d098e005822500a21e8410083150c1e0e2c2b487e6844b1e846cf800b07160c8c027853d05de182c71a8d89044a0cb4204826307fe196c2cf82c316220f442278754865b002c1c58f49064508966cf800b07160c8c0278e351b12092c12e85c30f2a10241ff865b058e3b0c1e8402b88fa3c52005c22505d60ad4005802b0a56412409882d38fc60da2117c5c30acd0896112802b06ba0e2c3fa87d309f602cc0988233045e064418a8f4e845f0d746cf855f05de170c34b82d30a450896015835d07161fd43e980b302620894117820f040214542e1869705a60b6c148832d1d1235f40a585f90a121824211432d88fa126a117c38b06ba1fd43e98d891b3e157c30682ef09ce086c2e184230d2e11d4086422580560d743fa838b0fa608bc2b2847d084500ae015822505d6189c7a782b5001643a410080e7026241a2112c02b07161b1407385c30056002c1c586c5043e137433f899481cf0bac288402b844a0cb47e280e70fea0d741c584f1040208343f3844d083e15fc0158d790b9915fe07387f5065a0e2c1ae84f1040208343f38417041e094426e857e89e3089419680e705a61fd41ae838b1b3e148c30684f10aea170a196c22501ce0b4c26e835d07160cb4291820f0c5a0c743f8867f89de0432316c35d01ce0b4c112832d0a46083c26e82ed0ffd148e6cf826705de08da196c7f50ef6170a112c7f506ba0e2c1128233889e08be2b28d0905e20bbc3b442258fea039c1ae838b0aca342417882ef0ed20084112823904a208ba112c38b06ba19d426e832309de19fc40140e789ba0d741c5880106463f545838201043608940738778844b365c20483ff0cb61f52073c38b064608343fa831d0a7a113c178860d0c1608041968fd50c5a08fc57e8233044a04342f7852301ce143c78e40e78f6e039c284462d87160c74178860d0c163f5419187950c5a17bc172462d89e618c420384090bbe18b2400c35d104e0bbc18a82611052167c40082369053209c176835d062a04cc13587f50a7a13742e0844f043613bc3444827826204cc3fa835d07160c6c6d085fd04021de62e1869689e31de4278482389de1ea63d48320903f054c40f410b908e20245ec8cb902fe3092004cb0517022bb45918af116fa042c004481f9972117465a4297852e054c0a88be2902b207c40a845908c6350240fcd3d16c6117469d481d88a6043240bc81716310fde72f85a681df03bc1fb4819a18a2c6240bcc6708c6316a40acb6508aa2d9a34bc2690d2e167c400480989aa22ba3fbc7f716751e867df87a090071a2410d48018fbe0ffa3ffc56704351f9e29e87e68aff14bc10d457d8a56127a2bdc57b0afa15fc695457b99aa15ec66f47eb8fd62cfc2bd8b448ff31f5477d85ce8fef335422e8cd88fe3178454a4007800e173a160c2c105051fbe2e785d101220da23f5c57d16f11fa66818d0108b22d2a3efc0c301a60742002c03b00720012383c2690b3e1002155c0e50399043608682aa839f073c5c3452f8a5e1c1c233846116ad1c1e5af84631a41159e38385668d131a243ef90bb16b51f4e277842d0fa51dee1c58b07041e1dec83e456796be34cc22e8d288acb18342b285670fcf1abc18e47dfa14a11545ab47d581ae38e23bdc56f0e6a367a2cbcd971bd1) (ReplayFast.packedGroup 6 0x151430c904b0a4a044e318851e813316a42b185df049230bc2278d770ca214fc31886190a4a147a004c04b071e081c089831b05de183430581c10012087c40981eb027e099c0278099063a11f421682890af907ae025838f040e044c10f87ba8227012c10f8061071e0024103881304761ea2004c04b043e081c1c7800903d60b5c18d82ef027e044c13341eb8012012c10f838f040e0a7413591528363457402a833c8013012c10f80610012204c11d413f827e170a085caf917d62ca40a78c308013002c025821f102600240e98207071e0c84279863105e2003409f806104360d4c2e184dd065a07ac3148259224a04347258453036200848ac810a8013002c0258207001a04fc10f838f0642086c306814305e201841a985c303d6096416b8f8309d61f1426e81d30ece08ac08581b107de3cd406a8d551cbe207c00441eb8096087c1c78207053a1d8c8a9413f809615941c7813f03d6204c13941eb8096081c7cb85651026096c8a98279044904fe10a804b809645cc025820f041a157c038c2eb041e0d647d985650aba183c310805d0fb2002c03884310d5e0fdc062874f03d500f601e813e844b10c4357420d809615742b287d900c207d61588c9880e33ecc098813306d23cfc31a82eb1b12002c05c86af045a07d413e80711c4508061b48347006901c662b901f0a3d012e11282eb0096158c824404b80e208347ea8d890402012a106c2cf044a01c41748201041a0d3c175831f026209a4824431f9baa18d4279831f09a63ca21a7c2e904020b3c112807105d6002c4ce847f21a23eac20f8f650c120d441a78231203d0ba611280711f6604c409982cf0622459c4ce8fb302660d1c357822d0b190b3e11282eb00e20b3c7df83871faa12543c342cf844a1884038867305d6260416785c305d2320c0bb834f078a05ca191c4cb0b4d0ba66dc89a4844b002c11242cfa1f614fc0f381c30eb2186211dc30f026204cc11d4281831218620e1c5270f8901c61ac8071038508ee1b48c9883870d6400581c2844b01c40e1c863131626044d5866712e101c60e1807105da0e1c1c98fd506f60a04025c99d070e3efc099804b0d5d070e176838700e20e4c1be837b05022c2400581d300c208ec006825304aa070c4318225036108ee1768fbf092a1aba038c00b0476218c3dc89ab20ae17d4038423b8016262a0e1c25504761bc2088c4090222070c4a7422b983e2c120dcc381052e006a088c8a3081224a2030c00b0456018400a820f1f2e096c0888a13059e298c4698a8f14760ba44db915304da0d94384871907b206e44ad42cf8016044403091730aca083c16784ef042a26d41ae88e2859f157c53a424388ee11fc2d3411182220b3c005806122e628e41078f970b6a18ac3c0871f04561594277821506450446167800b00c245cc107822b0aca28e47cb85b50c561dd46b084ef042a22940888bd104862382167c00b00c245cc107822b072e28e47cb85b50c561dd46b08215059d0e5e030831989de1592167c8a50ab108ae005806122e61594167820f001a0e1c2ae82ed04563e5c2da83190abe267a18cc05d0fb228e431587810e3e0e5c4c78319006a10bc4d0431985da0e1c08b837d07260c621cbca390c561dd46b0805d05da0e1c3ec839707920f2c623839306fa045c4b6842f00690f2651c83970c561e0438f805d05da0e1c2eb8fad0a9e045c1be839319110e5e02e82ed070e1f641cb83cb07260df408b843100690e5e2ec898c86bb25cc1ce815503722192191c8a506330f6443381b911c90b3e176800b040e09ec09782cf0f5d08ae2d1828104560c5e1bd83cf052f0dec0d3838082873f1477985cc815f0e3c14e4061802a002c03080af04b2094c04083530b8619740e982970792050c18b8635071e13cc02988a50e9e305c6568bd309e205fc42884750bb2213218bc0810cba0a741ae4143862e4242057c01500c20d4c2e1800b02860f2410d8319064613743c9845d09fa02ba191c3c903a60d4c2e1865d0a5642bc45283968633170c32e830f062e04cc0988f2709de137408684fb12ce3d3c2b5906882870054005865d070e01840a1800d040e0d720a1c2ed070e3efc2e1865d063204cc09884ef02863c9c8ae836909ba259c0868996861b0c8c42741438a0e3c9c1b484dd12ce19fa030c0150a2a002c00a806104be09641298247052e086c040830d0642050c2bf8ab90bae0f242de83d1053a2292186ce53009e0c3c3a780bd0bf90a5e32e838705da0034027874f0182390c08b80c1218205c20d8c29710322c12057cd4516d2305c62a814f1011018600a85150016005433a859f015e1374311821b0cba1444187830d0daa14442b181d5021a1d9c6bb84f509fa113c6f782e5036214f42ff809d00c1167e005857f8cba3c9a057c015001602bc2958ed10a2b0c2c28840af8bc2267400a82551ca6002c28a8fbf05da02bc2fe45158792086c3c984dd0a2a15fc2c4c4eb1da115fe1e4881503aa164c6bb8f6e8a2b188c187879d1b16205218fc5ef0a2a0c462b58268856310e43e64261961213e486b4015802a0e1c1c782610562083c00588a50b3d0ac6188851084c3005413086350fc60ac43b8831e85630ac42bf43138c6a43bc25042b1802a0c4c288426985620da2130c589063e0bc4177860d0c1600541c3838f133a)) (q (ReplayFast.packedGroup 6 0x14821a7ce1108010d1e87784dc867b0ecc0a4834a86730bdc83f4323800a1142190c1ed0e2108b64d688650376238a03bc2f5045a07a48158076863f158c227847d085a108a18ec2f31f29015e02b8e76856f40ac15b431b85e60efc7ca40378a5600da18cc5c302190c5e2958283085a11f4146849e861f0ea4575407f9d0201fa0e0c56b038109ce19185cc81cf39bc37240a1871209ec097825905060bec0ff409f871209ec19e80a1013e0a0c04582f90aa60a5c1e080e708f21742097c38904f604bc19e82830116028417c85530aea09ca185c27b062d0bc61d7827084fb11fc13e83a683c309ec7ca81e11fba0eb212cc27b189e178c18b41b19dfe43e200ac0090216096455d82f11566005453981b1155e278c49c899d0266293428988b084b30bc43398015021629cc49c8ab3037e1b9c52682f304b22672178c2f10216005453989391566288430b81bf0cad0bc6085801514e624e45598a21037e3e841ca8a4d02662672174c93913c6288439f88b085031ddc3c086f90e121c7c2224259837e0e243098dc90de62ffc3bb839305921b04836829d02b632720d8c2590a7e43ec140851082d314b41c9861880c309b461e4015821609ac174826b0362187432d8009021626742d482d5025e177c0b4806121e6458c00a42e98e1e26720d8c26b03621c3c17441b18216267416a875b0012278c08588b1025e06c2176c2ed13e90bbe4ab8a350c2e0b8484e88ce85db230c4a59045145d09ae135810b157509ae17482d50012042c4f1812f04d50ba6085899c850715a414142cf8e2218ca158c61f0db50abe1b983c684fb0e647d5427381ea16b2138c27b0e6e2bba135c613116206c6526909f127104ce13d915d042606c400e802103aa09ac30681331f5d09ae05f81e1090d09a68b1905c84cf151c31442598a4e070c29f86d91a3a1714621424b887210c424942158b8244520fac035089e1422085c10b03af1f64579855d087210c434e410b83d600240fa8241004e0b545fb804d0c961574579827b0d263e0c062825909ba092c27883f71472042c481887f213e281a085ca3903ae048c13082670e7e042c49682150bda069c65d4267916e22cc820888e84b3092c4f489b9138a41044f2424b89d63662120c00912be236c42e873f12d905ae293865b0f1614fc0b541f595e610cc0fa423b88fe42c429480bf0b4e132c06a8440846f0e2413d8356846711fc85880b504f200d47c28fab023e18ea115d14d1e55083e15283d50b1d07d60fa8af30086083c2c4421f818a0292109d15d00b20cf2107cf970b8207d4107855d17be45740e1420f9f2e17042ae8af3028607d45ef84310fb21b7c13c8035040e187c64c8043023a14242a485470c521f2a103c00906bd07d62ae8fb103d618bc3bf875f11b6261c4cd8c61132107ae2da8f9683cf066435441c184f20d5a0dccea91c5e09c209fcfc520ce1742099c48f02e103be02687010219039e2f385e501b101860308d98815f06fc109409987ea435a030c517188900361db900e8013003433a800d01ce0184004809903ce018429f9039001a188c11982610a110266005800d015e009c0774009801a188c004830f22c900260308133207207540048207071e208c04c4009801a0184099853f21f600240f3820f05020c82099c1b9061e048c030800d0012002c0988133027e11a20dcc0af040e0e3c1908061001a06e46f78770815f00244d8917300190266006835900c218742ef8def226e06e47b7809923e6120c24280ae8373177c1f58099226d005630e9164801b07041c3800d0d8a087c0fa400d80c207041768387002a07ac103800d0b0209ec0dc41c18382018410f81ea838308ac0f581c3038108be6948d210f7e1eca115c0150b0208ac005835901df0024077422b83d60054103855e844b0b2466441eb801207ac107c20f136107ae0f581f5801226c20f5c55f002901c611783fc809704341fe4015809607d400a821f133a012c0fa8015043e01c20e0c1c102463f2c1c78207043e00240058133027e0e2c0f541f5844a0e3c0258fcb040e07040fa813303d508964ce81f58aba15943ec81f4842b135449b420d8ad210ec27941fd8ba617342f3900e83d70bac17785c3046d069e84290928097002455c804b06c503be54487b9159a255452e82af1465012e0d3831904aa012c190860b01de170a0d3c009157103be025855d03d609543ec80ee827f1f5c3e188050fe620442ce882c8097012c185813b0c1d044e0b981a703521952025c3590c3e0182004c04b043e081c1c78061102600242ef813f0636044c0fe84e68227012c1c78207027e087c03080090c3a177c1948813041a1bc433483eb199e0b5c74f85450c32412c3ac8112841b012c09f838f043e018400485630bbe204c1068245046630ba106c04b040e002c10f800917de204c0308507071e04fc18d81c10bbe16a42b1861d053a441c1f680550a7a10742d9824b0d1104fe025821f00c200242ef81c50ac61874409838f040e04fc0fe820d0de2090414e80a106723c2401a420d827e012c10f80610012177c409838f040e096c124829d01421e54288413f8096087c03080090b52177c89b861d1026081c04c86f1225619a41f5841d015f04fc12080ae827f158c30e813f03d70c3c307413f8bbe44dc19c809d0dba) (ReplayFast.packedGroup 6 0x38466c84a9027a036c26d80f3192601ac0708cd9095204f43a287411c4e03f441a80108007336c001806f19ae07945de80fd81ea03f20f2ccdb000601bc66b826b167603ec07ecccd054e0a8407e8cde836f1d2426d406f81c23364254813d05b61d143a18e410e761a140378ccd01ea03fc07d8bbd167608ec377406f827a038466c82a5054e0a846688cdf199606dc5de8b2f197a07940378cd300be1b9459d80f904520894649406f887e142c286806f18e908a606280bd082e00d42298d950b363c220dbcccb027a038466c80f101e62cec64981b719ba1c5438980790b4232f45fd828d0d1d06de66f80e119b206dc1148cd28007038466c8cdb095208dc5de80f101e60b6c59d8c9301c2336409e80db0476000a16dc13d01c2336406d84da800701943a287411c820044001807a846f038466c8cdb095204f406d808309fa30fc0338199046d09fe59d826b8072038466c84a9027a2d8211bc73903e71d0426d413d81c2336409e8cdd08ce2cec07d85fb199904f60f980e119b2031411b81b70b26334c09e8fc501f603c466b8ccd177a08ac3418721223508de0f980e119b2036c66f823719b609ac66984fd187e019c0cc827f05b6333407a80ff177a324c2d0854d05ca0bfe2778bfa85cb05fc6fb8b128273030406180bd05f2148409c42db99be0afe07085f319b109fe0708cd90956036c07d80f1199a2ef415380830dae08aa135c0e119b2118c59d80fb04b317cc666423789ea07ce0708cd901b61fdc66a80fb01e203e403584a708b633345de8c9319ba020c11586830d0a06f466f82a70d22004411b41bd81f633340708cd9094e03c45de822b0d061c840de84cf19ad06f607d8ccd0b92332c0de81f284572cbc0f9c257197903f62e48cca81c3038407e8b3b01ee08ac5de41038d0a0fe2080d0e10b92335a070c0fd1676019407b8bbd0072020c0808c930206333406080bd0b42054c04c8bfb022a13f427c8cd5070e336c0c78259057e19dc7208729032a038478c844319a2332c669840b1e2e07cc02e803484b303f459d8101192616840a98bfb09fa09462778be4848b13e42d0423b89fa168211cc377199508de0c58cdb044f13e461f422587f22fea09ecb3b19b21fdc2318d7319a502666498b3b0b42054c6fa8bfa800f2b644da809914c2001c41d813d02b22af2109c1bf0e3e1b1c1ee8225183504f656c89b50132298441d802b157902be3db86b50ba102660038a8d027a28dc1ca895915ae06fc05783d902b6057c38e8acf0ebe026209ec13d15be18841b0883b12b22b5c1098acf06a22b62109cabd001228040038a8d037e429c09190b315b104f609e82ff000e2a341cd8a0112b211b44684007957a001c1098a61136a20ec56c855d17c23e5413d828305f1001e1098a61136a0eac1d78ad904f6001a109c9b5071a084c32d8f271579084e56f8959136a2b641098a37157a157411d8acf073e2b5a10ac35b1f99084e03b8ad8827b00245004137881e11c47508096819f0d4c3d9407786be157403686270d8601dc06782e480ef189c03b40cf80da1f641ab835b042a3f140eb85610bde1204210823f0fb20d6c10a80cf067a0a2c1a5835b0012075c0fb84dd0836157409b8f1704ae1a241ff8407036613cc0918997044e321c43640cf87620ed42ae835b00da00cc824812d067e0e82053c5c306a6303a036c38505e645c4214823706b61a8467283a900da101c05385cd20c213e412c40a786b60ffc0ce84f103a101b68a18ce5075201b4053899f075a309c63b824504723e5c4d840a7a28601b41c282f322e210a411b86a11fa23eb44d8406d84260b6c11b835b070a0bcc8b884290d423f4c13f914319ca0ea4339830f1fea3f4424b828b098e04f428c80cf014e09ac11c824f04a233742b38b5f1a7234a40368bce861f19cc1ad8ce5075234dc1288245002a0d2c1d68c2684270d6c1098ce5226a0c3a1d6c23706b60e14179917108521a84294825904850c3e29682db046e0d6c1c282f322e210a43508fd304fe450c1d484030c6209642e683ad019e09ac4cf42598c12147434d42379fa6172c68e42138472189c18741e18c3e3112015c55d17c20e2413d8f99017e00ac2a982f9229e07842d58258816b157413d8af3046e02d41094159863605621fbc71f0dfe1c3422243f591f2256c48d8c4112510016002807a87df1824306906b20c10fb60358089095a38a21f5c1e5001208621f4c38905e3196c178430b9f5e183405f4159871215740ac827b17c20a0c2a982f9058e3c0418541838086060414e40e181c2060a1e8c4a50f090dd61ba8fe6879f420c59943c997e62ccc0a78c36878f2f2c574845917910f06032806b16b10ede25b84b51a4d0ece0f681350a421a7a0cbc1971d090eb625f85e8874f262c37d89aa8743082c3304399a166042a1cbcda5071f18c4817438b802a2ae21c3ccd50966336a1c0c67307950df67d38e6905310a4e1498c7305262ecc5f4434f869e100a1bdcb7f19da32dc687876b18c90da63a686ba856f07a415b43638aba04945f083e886bf082c0eb43398c4e0ce21aec2f70c790d660fb8af2800f157400343578a4600d42b0843715e508d62ae8d1c842b17042ad8d3f046a40742648215067a0a2a10ac2350ab618942e08f23203a15c410a43518a4e157430780b90742)))) (q (q (q (ReplayFast.packedGroup 6 0x6d45de401b807a337400d808d001e2cec001825722f2020412e8cbd17f62ef4666808301be05fc70d809519a21a0c27e84f91daa335466d838719be01ac0c7864c807b006c58481a5011a003c59d80030b6a19cc27e806309f200f466a8cd3070e336422b8f190e623bd43a980ad0af616fa01ec0ed000613f403184f919aa334c66d838708ae11cc2a68d7a8037003c59d8003003643fc27c8cdb17f6000c0318cd3009231d40bc8eeb010232f45de80df026e335c01e8cdd04ba333470d809519a21a0c0d5814b09fa3c5c66a83870b8a01ac0c982a719bd00f627c8cd3009213f466a8387081a115c1378f188037003c59d80031e8d003e0d980750b4213f403a81b302a62fec2d0811501ca33540078c7509de334c5f2840d001204d402a803d1779003e03a81b3048a0e1c0078cdb031e054c5fd85a1022a03940328003011a0694584860700362ef4041806f0376309c80d850b1996305429a82ad0e46337c3a38ed519b21fdc26d401b811a3f2400d86b308ee1052037ccd50072021c66b806f2141021e04181a500ca000c277806f19a63c643958e270d0a38a458b829f0bf23362037c4ef00ea13f45f2400f801e2ef403a81b3048a054c5fd85a109fa33541c3825101fe10347578442801f183403a81b302a62fec2d0800300aa003c27e80a51b463be47d884ef17ca086a007c055022a0bac09a4003817a0304001860b00de324c04d8bbd01e22cec007815301322fec17580550765003e04d8bbd01e22cec03280f5199a003c66d806f1926063c0708cd90a9a021c2548003027a036c0608e7b041e19dc33e8cd10d9e0dd40e68c750596064a04dc00f19b601bc64980e119b21534254813d01b6136c3a186850136039c5fd806f1926021c060817b02b9039e0708cd9001e336c0378c930a9a12a409e80db008205fc730809680df030406180c500dd021e007850b21ae038466c800f19b612a400180c1023e06240b78cd106f20bcc0cd8ccb010e2ef407880f501e62cec6668c930e4e15341ea86cf01320aaa043c00301ce047c060816f06f2332c043818919a20a3c0078cdb033603f459d80f9192605fc0808bfa81fb038466c800f19b612a409e80390a01039e07e800f01cd062e27e8c3e81fb0634649818b177a003c07e8cda831b062c5de80e119b2003c66d84a9000604f406d80c10a9a063c0ca8cd1031a30fc0cb8cd30a6a1d443538b1305fd065e7308b16832b003c66d818f01c233642a681b303162ef406d81950392072c1ea8ccd01f62cec2d084fd03e633520cac00f19b6038466c854d095204f406d81b70da1062e0708cd9001e336c2548003018203d40798ccd192615340c7818b031a33441ea81cb0d92076429a418d823a0d040a5418b81c233640078cdb01e6324c2a680f101b630fc2d085370d9a39040c54101809e3be2007c195031a003c66980f102022ef20cac00f19a6038466c8b3b09ea335401f87c0801f038466c800f094e063627a8cd483172cec09e8e7a801f000c0708cd9031a13d427c8cd5187e06540078b3b16823644087818918e9003e0ca8cd50006182c09e80db018a030c07d80f9199a324c0c5800f054e337c32781bd17e106560ca80f9044a324a0cacb3b029e0bfa0c6ccd1017a0314061818d192613a466682a503f22ef407c8b3b0072020c09e80db09f2065c61f418d99a204f406d818d032a2cec07d8ccd054a13d427c8cd5187e003c112c14d05fd0656070819519b107e60708cd901e203cc59d8c93032b13d411b8cd482bb006c63a410181c2336407d8ccd03ca01ac0708cd9094e057466881010f6d057607c8c9301f6333404180e119b2065434185fb04563372080c40d027a142c0808c750a36057466b410181f2324c09e80db007b05ec2aa4003800603ec66680e119b2089466a85f319be17ec0de8cdc800708a45de80e119b2089466a8003027a031406080c3017a2cec11d8c9309d23334080803d03f2334c135856f19ae0ff42a5850b02b907e609e840d0dca00e40fc8678807b333465e803d1cde2cba135c41900be15bc27783fd08760db427c8f77059d08ee59d80e1046e3362114c003027a03c40798b3b1926091473d82290ced08de27c8539187d08a6001822501e6324c07a8ccd01c2336466a84a700d604f42f985fb19be33741148cd10b163c2a114c39307aa06541ff880a844b13d4001c0e7000504060708cd90bf63372073ccdb0182030c06280e119b21534649806f89a22ef407c8b3b027a004607387648007336c0018cd500de2ef40088c9301fb03e413f4011810601ac0708cd9095204f406d801101fa038466c84a9027a07cc59d80fb199a0a8466582db0e8a389c08041f381c23364254813d01b6089409e80e119b2389c72086ef02a62fec23980ff89de334a07eccdf057e333407f806b01fa038466c84a9027a036c2ed81f3044b1d1426d41f3827a389c8d140fd9926020c0708cd9095204f406d8011802207ca037c00319aa336c0708cd901ea333403780fd03cb17cc66f40fd81e22cec0708cd919b604f40f280fd19a50796254803f16c103f666b80f31926063c07a8ccd01e22cec0708cd9027a03f466582a10cd615e42788f1507f903f602c8cd701ea03c40708cd901fa00f41468ef107d500f659d803d197903f620880e119b212a409e90a280df) (ReplayFast.packedGroup 6 0x332a020c041187e013c27e8067804600e45de8cd500ce02043fb4067800a335c2088e270046033466c404f804600e45de803f19a6004c66c854d01da063c296800500222fec00780030d9a07240bc81f118ea14746134041804600e45de803f19a600445fd8041199a0124352866501a20a446658cbd03be3b72024c01116262fea020c01117f60424009802319b21534076818f001e0b2c0e686cd0d4e1e6201fc02300722ef40098cd90a9a001466b800f010a0112011c01300222fec0118bbd07f21a1c34286a7009200b466a4023804600fc66a804101022f9201fc03f000a335c00984af031e022400184fd005a30fc6c88067017603947668b3a808300fc009818f000a335c02083ed1c4e4382024c03f000a335c00984af031e022403586910083037c0728045177900fe055801117f6008c6698049000a335c007803f187e013c59d84fd19aa2f94020404f807e30fc0278ccd00de332c15681fb19bd01be01f8c3f009e333414f802319a600445fd808f03f6337c1598cd103561dbc66a8081177a097466e83f91f021a32027c003054a0a841538cd11996337c0478ed4807f001466b802319a6103c0088bfb002612bc58986a50e7600142378cd6804700fc61f8099004500fe0028cd7002612bc0c7808900222fec0078695167600ec072803f18ea0694027850b02ee39d40468003053e036425f8cdf05660ab411c8cd0809f13f466a8695167600445fd800519ae01e433b87210f0500fe59d801117f6001466b81dd0025008e35e8bbc8027336c27a8013007e00e401187f6807f336c01ec0031af9004e0098cda807300445fd817f0049004e27a8cd5000a335c0088bfb09f2438401f8c3e800b004c5de8005192600445fd817f004a12e404a40138072123466c801319a6003c01e8677227a01160408b3a8073021c66c80051926004c669801117f600e427a84f919aa30fc25384551e3200fe6c98b1280730014649808719b203b40098cd319b612a42a6804d1676118c01f84da800b000c0028bbd007212e424684de807333640098cd3001e00f433b913d00722cea01ec01319a61ca4351847319aa13d40168cda80730014011c081177900160088bfb000a008c01e8024804712e46f440058126020c0098cd300222fec00780031676037401c817d18ea0014260841d09ea13f40118cdb187e0a7c016810903323644396867d096e387466f83a519b9001659d801319a600445fd800f19aa2f9400286770e521a8c78c80b7070e2c0c1134039967603740088bfb0026334c024800f00722f94022403980222fec0098cd3009200e2009c04f00262ef2027c05900062d32020d14500f5009666c80e300222fec020800f004a3fc459d4025809e3364669802508aa01ba012ccd919a600445fd8041004a01be0378cd4804b2c5c3438725004901be071801117f6010401cc4f519b600b459686a4805b00445fd800f09fa38dc61f401380222fec0078003002600b427a84fd19b630fc0cc8b031b2219f437780748027004c66c8489010d004e009804f1675004e03780390026324a01cc01117f605fc01c401399aa01bc071800f00222fec020807b094e19dc39484430026024461f809780063602048c00f16823644048801117f6000c29c913f0f32324c6688cdb02ce127415c825919bd01be266800300c61fda016c4f50006336c0378063005901be2608003012e35dc285806f097a3362037c01117f6003c00184a909fa30fc0f384d700de3e0c5de4097898212242488cd9177a038c254818b00df020c0088bfb001e000c08481990e5a2c0c14f86a500461a141fc8c92805b2cec27a801117f600ec0078c75013612242488cd900de2ef40718c3f02fa00b404b409ba1ae35da04cc01117f62c4c08186a4812b000c27240878972000c2704085a27a3a041e8407f801204d203ac063167501be27e87f6809f000c03140458dde037479b403981da003c01c8f38807f03b4007807e805b3dd4087401b966231d2008c01119b213bc669801b001e000c7a38b3b007e44f433c86d30855006e00184631e8e2cea008c5971926000c8bc84ef1676334c0088d7117c90046072803f001e01ec33b86790d461b4c012842719aa004c27e876d187d003e0078c930006004466c8e8903a100460078c930006004400d802d167619b46d282d503a500b60078c930006074400d8011001e324c0d0819f187e074c0a784071eae2fea00dc01b19aa01ac008800f1926000c0e881d3030e06740d181a107a631d466d8cd1010a00b479786ed199900b600d8cd5001e324c00181d1033e30fc0ce8c75010a068466881871b2e074c3ef84a700d600442668b3b0fee03a40a78bfb0f123d5c6cc8ccd0be60a9466f8e290bd2389c016401b8022020400884cd001e324c59d804500362fec02a804f1f8a188c0e985630016443a027c42509da126200dc01b167500460088cd3001e324c76b801119a62cec0078c93000613bc5fd814f1b0230fa022c4ef17f6006e0a7818a8023000c008845508c6118466a8b3b19ba1d3c12e8021199a0e940f2401180362cec0088bbc80372ef400d804f17f601140378725085501be0078c930d0e2c5c01ec17d02c231d200dc0030e9d003e001800f1676006c61f814d1e8e2fea00dc00f1676006c66c800300c6334c27e8cd50102)) (q (ReplayFast.packedGroup 6 0x74c00a80cd02760d4c062405980121444824855d004a01b402c8099028e0d6c16a8bf71f6e02042e1826481330d740ad81470c4e07dc83d86e306b60e4c19c823f06a6029c6288b5f029e036401f4059a09215a4021805905aa40f40ff4059804a189c021903706e20d6c16a8bf7013a01641cb84f2804b412428880090c4e009404c84ed09de0b54064c13500b6015414d81d30b96127c00a80cd0aba0b5c09d8353068e03162098cb88133010c07040258c4e00248248569004a144402184ed0c6e031406880990c8e032204cd0490ad214446068099027d03460048511209213b406281470c4e3edc1f7835504920372062c117028e157409d835301a203941e9832507be0f8c6838c511952320c0758e210d561bd416682a1054e33dc2e38d388133189c00490490ad200942e584ef01ae15f40a382750aba14446068453018a03546cb8f470132037c09d835301c503961f083ee81c722c41ad823c81bf051c3138043079a0fbc83d829c813341242b48c0d0a22114c0628f4709de365c7a285cb01ae15f40a385c70aba189c573865907fa04ec2978099049a005420980cd079d035e277801d209215a428880d7181a13b42299089043d035e2778627001241242b480250b96111c2ae851101ae03c407b86b909ea170c02540d789de41242e584150a5635f424c40c9835e0f347d38d571cd2035c7e486bf21a21aea012c04320023ebc13d8117004a064414d40af808603248008faf04f602bc0b6827d03aa0dc402f8132819306bc1e68fa706fa355c73480c9058e0a542e881ff0bba048206ec627008603840a384ed0c6e183483d82950b8e037406f40e1a07a07b40c886b70269037e306804309da18dc81e84ef1e62189c32e835307fa196411784f906aa41ec1238231050e012c07b861081bb13d432c865c8133002404c805b04c9026619b813504ca07dc08b810703da13b4277804303a6189c19286371f5e037406f8c0d21123d1409f865d06a60a34458809907fa04ac40b81450d4a1a140708151039d03865dd87651669037e0d78647203e355c1be80d719c214cc2a540dd9dc206bc89c40d99c7a0102068c35b1f6d0336088830c81970c540224099864a0dec2098673013231a46788b850ed63442047c837011e023411187dc817b185431587770efa1be43ab82a90605026631787770efe1be43af8551013201ba05dc0090c5e1ddc37c830311dd02de1da835b0699003e030861f0b0e003c2f386108023101c008838e816b068c89340ad89aa1d72055c11d1a1102a6086825b0d1102966ce80488137095479840999cae0122030c0c5019617940074041912a225c004803f0132010443c82e10c2e10cc03090b28083225c02085bd0089010644b810b03ee026402088788133223c00488570d8615745f081352165011602288ad0f5601ac453885b012e2234171855d008e41d40fb85b51845025e01583e902b100b63ec802c812b188c0fa409382c60cba048c55d0419021e19781748107158c18840798712084a030c6cb0fa1005e041806b046a005c412899906c62a5a00bc087010a01e403b87770df2005c4bc812917dd005e4bc89990ce6018400b898480c3175c2ec90d900c229aa045c6730c5d02260fb81230731021e4cb83671529021610583670215020e035808321b625aa041ca1d0b6a286c6e487770df2285404181f70aba3ec2041c30900f7048c85940798ce63722035caa700f201ac2968fab152501e60418a9880d701ec50c807914d2002c4ed868b103619cc5ea8aa500da291c61a812315260af4035408380f628643458aa70c2619cc315877f0ebe22ac54f8599126101ee19282c280f30b0c00489db0d16265403c807b148d01e618e8079154d01ee1cd893108da22aa03cc68b0ce6184c31587751ac20e4c1e58bd10bae2a94627899480eb053c633406f92c627d41b389e080d70c7c2d5406788f608ca032c61f2272013e8b18494805b00b405a404994b2295c2ae8047041625fa023cfb102150116004803e80830024673803f90ea21bc219812510a500f600489dc807724fc4778913187a248201cc20b016900b62ae80bf040a085c8af84850069009602a8c62804716c4379401b8066008410c401787360e02009c7810e3e3222008c1a1224d003e1dc81e0800b010c13984c31cbe150416880d904ea1aea001c01117f6004c59d803b000a003c0018cd901d213d466d8e9d0059000e0018d710009004e00b8013192600445fd800301022ef4012817d0035005e76d80058026324c04b800519ae335420884ad0072001466b8cd5187e00f420884ad0896008c0088bfb021201ac0098c930112003c0018b0302821e64087913f030e0c9466d8c7519a2023424e857b19ba095c65e804708de1cf400b81df1996141472a83770a8605ca01ec00519ae1044256832a804730fc66a800519ae00445fd800f167600ec01e802321c100f60088bfb187e04240028cd719aa1044256800f0fee00f466d87990073087435240238e5e1ccc6c8868101522c0a009c02300722ef400980650089004e009802319b21534076800519ae12bc0c7808900222fec00780411c521a4477e86a71c5a05e463a8067007e334c20b804f009230fa027c003004600e45de803f19a60164051808b0236309c7b2803504ee0d841bb81db1cce) (ReplayFast.packedGroup 6 0xac469853f1f5622d2015c8cd0c72013c0158040809f2194004803f109e0fdc3c88f07000e009c466402b8f86219401588b4808b1f7c2584043a0be39dc0518f8701ea101201dc2df060a048c38882bd05f100b60168448806b177c5714029814a01ba012c1a7079100460028087009e010c0088029207a00942ef85111ede158c0e280350156047c08c90fb007635dc05980250a2200440028087009e003c0218029207a158c2ef81c5006a02ac08f90fb007600247b781190c3e35dc27a86190272074c10382df0866124414e87c903ee3bac57d803f0196308c427403ba26609d42ef8f6f008644ac1a4880f047e43cc3d88610804b021c0e18043005240f40088005001e013c30f8009040e074c02c8c99221e009401a811d0076011427581430c6e203c2a386430b9a35b4243843300e1011605984f309ba18c4022832d08a500ee103803b04ae1f2c02a4025800a021c027861f0086009403280b280530014043800f0c3e0024021805f00c2070c0328059193200a417e40598aba0162014c0291932050c08e805d101d01960f481c080c30b24008800f000a021c027861f0086177c89985d50a22158c0e2826d050a0a2401a80ab023e3c2410381d300762bec3e4804110861c5c41f405f80220014043800f009e187c02180611932017c2ef91330baa07141428289006a00ec055811f1e12081c0e98afb01661f2400a884e80bf0014043804f001e018464c80110c3e002402181c3040e074c88780b309e6137415b805f0c620bf4142832d023a00ec229804480c315742b18059827601561a9804d840e074c3dc8ca88023003c043861f00120014021801f003a0bf464c8511002214ac15e843501920382008c005010e002400f801d05fa32642ae80831571003e0218d992076003c16c8011013a2dca008c005010e013c03080430cb6430479384870b52114c0048d992076003c16c861f0022137414c86df009a0ff43028318809f00240274011811a010c6cc903b001e196c79390c100aa0184043861f000a121c01a85a908a6004400487b70fca047403240118b520b640048fad0b9a0ff43028011053a00ec07b831880230b646cc828d002202441f380588123196c09d87068023094c008408d808600246cc903b0cb63c9c03080870c3e001457191250caa13742f385df05a2143c2028369016a13442e3829d19322efc12a820922c60ff4302881c810f010c178827b0652187c0028043010e14ac79380d1013e0a0c67d8553027e191c0468508810f09ec19480050266081c04384dd0122025464c8495091e112409d813f02e20ff41a991010f65025630f81e90086183417d8da3031202fc2f784f30c6209c2048c043000a0ca4043808d04f6187c7d7830b06fe35dc1578508811b09ec6138faf06fe0bec1e1814a810f098415840838412005202ec54904cd016626e810480ab00cc012c56b04f2017a002c009004a0bdc0028135000a017402d805500b214ac2be84a108f2060a02cc025000a016c306905907150016002820900b1017e2e7870b0ba5016600282bd004a00543068bdf1571001601282f505ee010c0029037006a1c440eb838a80770204131874e800b00943069167004a0bd417b805905e6002401a831700be02e400284f30c62049401d40458d122bec022403b8c1a0bd417b803509ea108c26180430076074c0d184290a9500ee17a860d05ee00d421184c3081607dc17986270086085404380d30182138c0f7874f19c2020c01d826d0b9e0ccc35d40878986189c021854b0c520ff430684dd010e0b9c32990f10662033a043c3fd0b92177c14c85c301dd001627580250c1a0bd417b854f0ba60a34136805f006a0bcc02c80b90b9a1edc2658009082e0c5c20581f7008618dc27c86430dd22f7435c81a30e9e020c01d865f0009020e578829306462ec202fc02505ea0bdc01a831700b2435c0fb82f30c1a0b7c0048627008602341a18341066a021c125854f082e17342e9826d04ea0a1414684eb0c6e175c0488d9907fe06cc6cb8bf10b6a2ae431787770efe1be4041875f00be184c1f28a910aad024626e865d03a6177c3e483530b8602ec2098d32810f00940468343066a000c1a0808705ea0bdc01a831700b20bcc0048627008613cc3188655069e074c0fb8325037200ec3e4828d1802325c0bc8c7880770fd4339803a811b016401282f505ee00d418b81f70c1a00243138509012a10f420e86ad089a17342e98631051a169c2eb8627206a19540e983310f9223bc49d893d0b6e02f2043c02505ea0bdc01a860d02923c4c04a841d0d5a18c415a83c52249020e38486f9060623ec4e6836b13e5017e181806e80b3009417b82f505e6189c046803500b206a40a48f13012a105c0ea808680b3009417b80b0804b189c02190490a2215ac2b4802500b2026402f90011f5e0c6c13d831d052e04fc0418035028e02bc6064083803a33f40b8405f8132009482485110c4e010c02f8527010e0d7410485690aba15ac83480351b0e40f48b58181049a01c4041405f8132016401290490a22189c02184f30c6e017c04880d1010e0d74169409980b2009482485690aba14443138043206e02641b8835d014e13ac21d8637018a021c068c5810cb9031618d865c814f0754059915d010d026602c80252092144415e84dd0aba))) (q (q (ReplayFast.packedGroup 6 0x6fc0188a5312fa008c0028a0880630b8c1cd82811ce619bc0fb803103d61bcc03d8ab0806300bc0048acd0116012c6e44029803a22e40178a79001201bc4a080490062289c09380290dfe1e040458ac680630e5423688b8803f1d7c023401d803e007401780090062274453e8a0f002600ec01a4031806200fc02089a700722b32020c02f0026008c01c89a280470e740df8022807f25bc01c8a28806301740188a27094628aa018c05d005e00fc0188013159900fe00489f100de185c2de862b037e13541b7403180ba00c401c89a6806316f401a401f803a00bc4828947002600e446e401d803a23743e782f3003e250a00ec02f05e600744068989003e29ea00ec01d158600744d1882b05e6007a00ec041009a0bcc00e803f134d00764d28be7071206fc02c802f063a09ec1c983bb077a32bc0aa801d006216ac565404d80820efc18e89a6808308d44d2808b046a250c3c082f3005e29ec1ed8ac2807f2f9c00f402f808200bc01f808b0eee1be40048aad009a00a409190b315850136036802e8083005c017803f01161dfc3af800511ba02b442f403f959a01dc017c02f159a00bc4d3802f06ce2ac2017c02f001a0164309803b008242cc2198123007e0d64609403f80b200ec6e4877f0ebe0024478806f007e011e0568016808300540fb800913be339c50f402f945200bc01dc5bd002d00be00489ed12860e8c09388ba80270024009892513aa1cfc4504013864a004c2bc85b70b860132009c013007626cc0208325002600ec0178353106e002405080468083004c55d803b805e16d41a9912b0ac644cc0088c990d320dcc27a8618805f004c30b862b0eee1c240178ce7074607dc00a803b12a62b6c1108a5b013e26ba01dc32519ce07dc00a86170c561ddc38486f900a644cc1368d5d007601f4020403b9bde158c01d8c9880a70c9467381f7002a0e8c30b862b0eee1c2400989570442297c09789b2805f004c00489ff11ea27ec017806e8027185c1ce80530c56004c1e5405380a63b7c7cf871a80a717c40ab404b8c2616dc2fb85eb1a5e1bac4ea8a1114821e34170870909761d841b240478f2627fc5458a3514be16dc2fb871707ae1d8438d87031bb1011622f80168087119400b403d88b2005a01acce701120e8a00bc06b007a0c942ae8043002e00d404587770df2188402381f706060b7c3074043806a00242ae804312b900f601e896b010a00d2021c20b008d00f601a803d0216082c4c8403d806a00242ae804720ea07dc10585b519ce257201ac03d126600d40228aab008629b41fb87911e0e001c0358027132d011655083fd0aba00d41b08821132e011454a8be100cd01160218a6d037e0ff401a8a9b214e048c8598a94806b292401a89968087265c5508a95008619045554043808600d45244043800a286c31c893306c20e7c10d8a9b0aba010c2938bdf152a01a48ab830680872a54868917b00d615742d28242806b20840358097152900ce129825f0ae500be0df905502d2384a016c1f700c1007e04b802c801f01d45c0400d801e02140078077001a196c00f83851e4d007e007801f00431574023401f801e080c006800f0aba187c004860f05fa3c24859400d82d6003c085801f001a187c004855d03fa1b7c03b8268803f003c085861f0cb60ebc3298d51068a16bc1c2816b0012024c57f8dab05f6161404d401b9a923cc2007c00f00361c3c041401b8c82003e0048965001e25c4431873f11bd003e1da903500f2007c00780451e21003e00f83b50d6219cc01a800f07fa196c004801b00660084017841d1ae6010c24d4033801e00d4358801f0ce6114c017c3b507fa0d6c1ff85671dae1eca00dc673002a006c0d8835b08a61eca00fcae70d6200d41fe800903f6007c00a801b0362093c22980a8803f01e4025801f005e00cc301404b95ce01e401a800f00da0b0404680870c1a1ac4010845315ce07ec2e9804b0cda014c07d83130851012e03883f10095021e81a83b50d621884043828a811b2b9c15d81fb00f240d41da86b10c4200d4007816b0cb6044c1608523040204fc2908087238e0d74277804a810f06b419d4079876a003c1c1835b011d00d601a83af001e1a64004865b00f20e3479382e880f3003c81a83b50cbe140c05b400f8b86003c1da903515ce165427c8c76801f020c2e1800f0c3a196c29583df209d003e00483fd0b8616d4317877f0ebe01e43bb87090df2020c331800f192a0c042958d991302177c09d859080f323d401f80ad00dd003e0048079001e2592041c00905d101f65059045123101e672b8ca714150186030895e809f1fac0274065a1024112030ce5712f5017e63f8c7d08b22c7202ec0590022264a02cca9d001227cc4608ad100b229fc4a4812700be18bc3bb86f9208a367402e8a2c80bf16f4568405d80da295202ccad1001223044f98ac91292049c39f8a2d0ce618bc3ed8c870f0229540fb80791351015619a811d1d9d013e5a18b770b062e1a015c8b5109e013c02088cd0056228c004803f086614ac03e88bf02be015437b8dbd1c763e4c13688651e2a366423588c71f52234a02ac00900b207dc01f804f00a90166466855d1f6222d2027c04f1169015672b8040805722d4427804f008200ac45f8009007e0f4c06690a7024642cc466404f919a1f0c04b88648057) (ReplayFast.packedGroup 5 0xdc26e800d0ade095c015825502ca13f400f400d800242cc01a8001216600840098005002204cc0064001805a10cc79882dd005a095c0178131000100be16e805b00fd00b601a820b05b9009e10381d300763292004cb7b0a1a2dfa002c00500ee0014004802700b610e457940278012001421c90b303a600ec01380510aee00dc12f84dd1949009e0028009087200ec0e990b30056137401b8cb11666009401e84fd196500260028009004e42cc0e9803b0056137401b801d17e5009e03f86c30009007e68f8b5b007a3492002c005006100760168127003d005e0138034802b115c00b40138a4e0072006c01f002a00bc1cf800c8007000c009402b800600aa01dc0030199001e00180068073000c11640378006104a01ac003133d00c600189b0805f000c511402d8006279a010c0031569007e001893c802b000c560400d949e000e001800d046a0082006c003004200542198dc3212a007c00686210aba3c8c1ab400d802a14ac006801f00120e447684021802e007c4d5800d074e122a00ac08b0eee1be400f8014801b00340368002801b003400e801f0006022c3bb86f9002a11ec010870906b6002403b853321a225944c0843502b63d9486583930b75003600f8003001a005c03b89ab1c6226ca00ac009005a0052010c01f0fc214ac3f1401f800a000a00dd0d70039004e009801b003e008456e801d005600244fe895515a626c40028a3300ca1662010c0111361007e4d8827d1571006e52e82e3119a2b4c4aa8127060a007c37e4013801227f2001c0210026000c10582570aba41d412040038042004c1058241004200240098001864214ac2199095002e157479882550422082c101874b003608fc2b0803709e642243f480031e12045c08a84790d120f04151805f00ae0d1c1e38de90186036c27b861f018e30e42f4812d02f6348c1b083b700023822010c021002700bc0188013142100c60188017145e128c4844031802600be00582e9001a00bc005801705de374c01887770df20bb2018ce31003a184c8a48704805f002c00b89bd0c2e00344ff806f0e0a14b4298801d1f56278a014c1e30589008e2dc8016803b00740178023147e00a402e8a7d005e00244e885bd0fb629ec09190b314dd00a6011802f003a28fc00489d105c6248c53e86130ee5008e0148009004623c40df803100ba122c4f8403180460024478801d138e00a44f681bf073605544f7802712c1008e014801d0046251c00e80290046245429d801d0052008c48a82e300ba251c2de87db1846048c0fb80152166250a011c1bf004601742458acd14a62ac403d84d5037e367426c86fc8047)) (q (ReplayFast.packedGroup 3 0xac0048023001d0026008800d000242cc01b84dd000a13fc27c84fd00122c04612804518390026584820707a600ac0048c8d1702354c0e3803d1972353c1f983fb0da9002600d8013002a01145b68b21086200240399065098a00a4027800680272dd40a98cb300aa3c0a008c02b000242cc01b84dd00320074605400d800242cc01b84dd000a009c0068011064e00040068005002213cc85984dd006e15b401983df001600ac21c9017004a2c247ad84ff0c02047417e902b0c9600d2008c001001a00ac279856d216600dc26e80050022020476b8ca5177e00e2008cc0b02ca2d6c7ad8153023a0612006c0012166) (ReplayFast.packedGroup 2 0xc0068001216600dc26e80050022081c003808104a62efc2bb806301f2002401c8bf2801300040088005040e42cc005801d0055001e00090b309ba00dc0028011040e00ac0068009004a0fcc1fd80071602309402186d51831001e00090b3001e005c003400f800242cc26e8037001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29116 : (runProg 6 (evenMask 217) (s29116,get4 s29116 0) p29116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h78 h84 h100 h106 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R u107 (R u106 Z2269 106) 107) 108)
  have u124 := (R u108 (R u107 (R u106 Z2271 106) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4413 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z892 84),(R Z5410 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1654,(R Z7108 u28 28),Z1654,Z1654⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4806 u76 76) u112 112),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u117 Z1067 117),(R (R Z5632 u50 50) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1909 117),(R Z7357 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3359⟩,⟨⟨(R u71 Z369 71),(R (R Z4954 u78 78) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,Z6743,Z1296,Z1296⟩,⟨(R u107 Z2232 107),(R Z7689 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3572⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5229 u22 22) u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1498 u125 125),Z6876,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2629,Z3864⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4508 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R (R Z5458 u38 38) u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1704 65),Z7158,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3057 121)⟩,⟨⟨Z292,(R (R Z4832 u50 50) u76 76),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1976 u118 118),(R Z7445 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3417⟩,⟨⟨(R Z436 u105 105),(R (R Z4980 u38 38) u78 78),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R Z1339 u122 122),Z6774,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2345 u125 125),(R Z7746 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R (R Z5267 u22 22) u38 38),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1574,Z6896,Z1574,Z1574⟩,Z2656,(R (R Z3984 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4737 u76 76) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),(R Z5515 u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1771,Z7220,Z1771,Z1771⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4882 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R (R Z5752 u38 38) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),(R Z7522 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3452⟩,⟨⟨(R Z517 u43 43),(R (R Z5029 u78 78) u112 112),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1379,Z6813,Z1379,Z1379⟩,⟨(R u107 Z2440 107),Z7777,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3689⟩,⟨⟨Z776,Z5327,Z776,Z776⟩,⟨Z1594,Z6975,Z1594,Z1594⟩,(R u84 Z2696 84),(R (R Z4043 u76 76) u124 124)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4777 u22 22) u76 76) u112 112),Z87,Z87⟩,⟨(R u84 Z1017 84),(R Z5579 u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z7276,Z1830,Z1830⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R (R Z4932 u22 22) u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z6713,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7598,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3506⟩,⟨⟨Z615,(R Z5200 u22 22),Z615,Z615⟩,⟨Z1447,(R Z6847 u28 28),Z1447,Z1447⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨(R u1 Z823 1),(R (R Z5366 u38 38) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1634,Z7048,Z1634,Z1634⟩,(R u117 Z2863 117),(R (R Z4212 u22 22) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4422 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z902 84),Z5423,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1658,(R Z7130 u28 28),Z1658,Z1658⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4812 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5641 u50 50) u124 124),Z1105,Z1105⟩,⟨Z1951,Z7378,Z1951,Z1951⟩,Z3376⟩,⟨⟨(R u1 Z389 1),(R (R Z4960 u50 50) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6748,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7698,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R Z5239 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1535 126),Z6884,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2635,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4550 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5482 u50 50),Z943,Z943⟩,⟨(R (R Z1736 u42 42) u50 50),Z7173,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4842 u76 76) u100 100) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5697 u50 50) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R Z7451 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3427⟩,⟨⟨Z457,(R (R Z4989 u78 78) u124 124),Z457,Z457⟩,⟨Z1358,Z6782,Z1358,Z1358⟩,⟨(R u126 Z2382 126),(R Z7752 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),(R Z5291 u22 22),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1580,(R Z6907 u28 28),Z1580,Z1580⟩,Z2660,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4744 u76 76) u78 78) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1005 84),(R (R Z5530 u100 100) u124 124),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R Z1790 u43 43),(R Z7248 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3254⟩,⟨⟨(R u71 Z325 71),(R (R Z4888 u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R Z5822 u112 112),Z1182,Z1182⟩,⟨(R u71 Z2022 71),Z7550,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3469⟩,⟨⟨(R u107 Z538 107),(R Z5035 u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1386,Z6822,Z1386,Z1386⟩,⟨(R u107 Z2446 107),Z7798,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3696⟩,⟨⟨Z780,(R Z5333 u112 112),Z780,Z780⟩,⟨Z1601,(R Z6993 u28 28),Z1601,Z1601⟩,(R u117 Z2761 117),(R (R Z4056 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4785 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1021 84),(R (R Z5592 u50 50) u100 100),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1844 u44 44),Z7290,(R Z1844 u44 44),(R Z1844 u44 44)⟩,Z3325⟩,⟨⟨(R u7 Z341 7),(R Z4938 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z6721 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2100 57),Z7613,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3522⟩,⟨⟨Z638,(R Z5209 u22 22),Z638,Z638⟩,⟨(R (R Z1471 u30 30) u61 61),Z6854,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 (R u117 Z2550 117) 121),Z3822⟩,⟨⟨(R u65 Z847 65),(R Z5372 u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1639,Z7063,Z1639,Z1639⟩,(R Z2876 u120 120),(R (R Z4248 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4464 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),(R Z5437 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1672 1),(R Z7136 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4818 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5655 u38 38) u100 100),Z1114,Z1114⟩,⟨Z1957,Z7404,Z1957,Z1957⟩,Z3384⟩,⟨⟨(R u1 Z401 1),(R (R Z4967 u78 78) u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1319,Z6756,Z1319,Z1319⟩,⟨(R (R Z2318 u46 46) u61 61),Z7730,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3610⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5247 u22 22) u38 38) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1547 u78 78),Z6888,(R Z1547 u78 78),(R Z1547 u78 78)⟩,Z2644,Z3886⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4654 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R Z5494 u50 50),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 Z1746 106),Z7191,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R (R Z5730 u38 38) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z7463,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3437⟩,⟨⟨(R u106 Z476 106),(R (R (R Z4996 u50 50) u78 78) u100 100),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1368,Z6787,Z1368,Z1368⟩,⟨Z2404,(R Z7760 u28 28),Z2404,Z2404⟩,Z3649⟩,⟨⟨Z754,(R (R (R Z5301 u22 22) u50 50) u124 124),Z754,Z754⟩,⟨Z1584,Z6925,Z1584,Z1584⟩,Z2664,(R (R Z4022 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u76 76) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1009 84),(R Z5541 u38 38),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u107 Z1808 107),(R Z7255 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u71 Z329 71),(R (R Z4896 u76 76) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1210,(R Z5837 u124 124),Z1210,Z1210⟩,⟨(R u56 Z2036 56),(R Z7588 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3475⟩,⟨⟨Z551,(R (R Z5041 u78 78) u112 112),Z551,Z551⟩,⟨Z1391,Z6834,Z1391,Z1391⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7821,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3753⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z5344,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨Z1605,Z7002,Z1605,Z1605⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z4094 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4791 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5601 u38 38) u112 112),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R (R Z1895 u38 38) u53 53),Z7300,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,Z3337⟩,⟨⟨(R u71 Z361 71),(R Z4944 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),Z6732,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2180 106),Z7630,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3547⟩,⟨⟨(R Z647 u78 78),(R (R Z5216 u22 22) u50 50),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1481,Z6861,Z1481,Z1481⟩,(R (R Z2607 u118 118) u122 122),Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5395 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1643,Z7075,Z1643,Z1643⟩,(R u56 Z2885 56),(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4490 u50 50) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z915,(R (R Z5448 u50 50) u100 100),Z915,Z915⟩,⟨(R u65 Z1692 65),Z7147,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4825 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1126 u118 118),(R (R Z5681 u50 50) u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1971 u118 118),Z7427,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R Z4973 u50 50) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z6762,Z1328,Z1328⟩,⟨Z2325,(R Z7739 u28 28),Z2325,Z2325⟩,Z3615⟩,⟨⟨(R u7 Z723 7),(R (R Z5257 u22 22) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z6892,Z1556,Z1556⟩,Z2649,(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4702 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z997 84),Z5502,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u106 Z1758 106),Z7199,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3211⟩,⟨⟨(R u7 Z316 7),(R (R Z4876 u76 76) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5741 u38 38) u50 50) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z7481,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3446⟩,⟨⟨Z496,(R (R (R Z5006 u38 38) u50 50) u78 78),Z496,Z496⟩,⟨Z1373,Z6801,Z1373,Z1373⟩,⟨(R Z2426 u43 43),(R Z7768 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3661⟩,⟨⟨Z770,(R Z5316 u38 38),Z770,Z770⟩,⟨Z1589,Z6941,Z1589,Z1589⟩,(R u56 Z2672 56),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4771 u22 22) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5570 u112 112) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1822,Z7267,Z1822,Z1822⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z333 71),(R (R Z4924 u22 22) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5855 u50 50) u124 124),Z1222,Z1222⟩,⟨(R u56 Z2049 56),(R Z7592 u28 28),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3500⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5049 u78 78) u124 124),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),(R Z6841 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2507,Z3758⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z5351,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7029,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 Z2830 56),(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4799 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1056 117),(R Z5625 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z7333 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z3352⟩,⟨⟨(R u71 Z365 71),(R (R Z4950 u78 78) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),Z6737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7667,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3564⟩,⟨⟨Z653,(R (R Z5223 u22 22) u100 100),Z653,Z653⟩,⟨Z1490,Z6868,Z1490,Z1490⟩,Z2613,Z3860⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5402 u112 112),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1650,Z7090,Z1650,Z1650⟩,(R u56 (R u54 Z2894 54) 56),(R Z4378 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4415 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z894 84),(R Z5417 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1655,Z7121,Z1655,Z1655⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4807 u50 50) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R Z5636 u112 112) u124 124),Z1070,Z1070⟩,⟨(R u117 Z1911 117),(R Z7360 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3372⟩,⟨⟨(R u71 Z370 71),(R (R Z4955 u38 38) u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6745,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2233 107),(R Z7690 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3575⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5234 u22 22),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1499 u125 125),Z6877,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2632,Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4510 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z5462 u38 38) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1706 u105 105),Z7164,(R Z1706 u105 105),(R Z1706 u105 105)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z294 u78 78),(R (R Z4836 u76 76) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1135 7),(R (R Z5692 u100 100) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z7446 u28 28),Z1977,Z1977⟩,Z3422⟩,⟨⟨Z440,(R Z4983 u78 78),Z440,Z440⟩,⟨(R Z1340 u122 122),Z6777,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7747 u28 28),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3633⟩,⟨⟨(R u71 Z740 71),(R (R Z5285 u22 22) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1577,Z6898,Z1577,Z1577⟩,Z2657,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4738 u76 76) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5516,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1787 u43 43),Z7222,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3245⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4883 u50 50) u76 76) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R (R Z5817 u50 50) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),(R Z7526 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3454⟩,⟨⟨(R Z518 u43 43),(R (R Z5030 u50 50) u78 78),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1381,Z6816,Z1381,Z1381⟩,⟨Z2441,Z7780,Z2441,Z2441⟩,Z3690⟩,⟨⟨Z777,(R Z5328 u100 100),Z777,Z777⟩,⟨Z1595,(R Z6982 u28 28),Z1595,Z1595⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R Z4044 u76 76) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4778 u22 22) u50 50) u76 76),Z88,Z88⟩,⟨(R u84 Z1018 84),(R Z5586 u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z7278,Z1831,Z1831⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4935 u22 22) u78 78) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z6714,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7605,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3517⟩,⟨⟨Z620,(R (R Z5201 u22 22) u112 112),Z620,Z620⟩,⟨Z1461,Z6848,Z1461,Z1461⟩,(R u121 (R u117 Z2544 117) 121),Z3764⟩,⟨⟨(R u65 Z840 65),(R (R Z5367 u38 38) u50 50),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,Z7051,Z1635,Z1635⟩,(R u117 Z2864 117),(R Z4224 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4423 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z903 84),(R Z5425 u50 50),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1659,(R Z7132 u28 28),Z1659,Z1659⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4813 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z5642 u50 50),Z1107,Z1107⟩,⟨Z1952,Z7381,Z1952,Z1952⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R Z4961 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z6749,Z1315,Z1315⟩,⟨Z2295,Z7707,Z2295,Z2295⟩,Z3593⟩,⟨⟨(R u7 Z710 7),(R (R Z5241 u22 22) u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z6885,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2640,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4624 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z944 84),(R Z5486 u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R (R Z1738 u38 38) u42 42) u50 50),(R Z7178 u28 28),(R (R (R Z1738 u38 38) u42 42) u50 50),(R (R (R Z1738 u38 38) u42 42) u50 50)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4843 u50 50) u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5707 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z7454,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3428⟩,⟨⟨Z461,(R Z4990 u78 78),Z461,Z461⟩,⟨Z1361,(R Z6783 u28 28),Z1361,Z1361⟩,⟨(R u126 (R u106 Z2391 106) 126),(R Z7753 u28 28),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5292 u22 22) u50 50) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,Z6910,Z1581,Z1581⟩,Z2661,(R (R Z4004 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4745 u50 50) u76 76) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1006 84),(R (R Z5535 u38 38) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1791 u43 43),(R Z7250 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3255⟩,⟨⟨(R u71 Z326 71),(R (R Z4889 u50 50) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1191 56),(R Z5823 u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),(R Z7568 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3470⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5036 u50 50) u78 78) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1388,(R Z6829 u28 28),Z1388,Z1388⟩,⟨(R Z2451 u112 112),Z7800,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3733⟩,⟨⟨Z782,(R Z5338 u124 124),Z782,Z782⟩,⟨Z1602,(R Z6994 u28 28),Z1602,Z1602⟩,(R u117 Z2764 117),(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4786 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1022 84),(R Z5593 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1871,Z7294,Z1871,Z1871⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z4939 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z6724,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z7616,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3524⟩,⟨⟨Z641,(R (R Z5210 u22 22) u100 100),Z641,Z641⟩,⟨(R (R Z1472 u30 30) u61 61),Z6856,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 (R u117 Z2551 117) 121),Z3823⟩,⟨⟨(R u65 Z849 65),(R Z5390 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,Z7071,Z1640,Z1640⟩,(R u56 (R u54 Z2879 54) 56),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4468,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,(R Z5441 u124 124),Z907,Z907⟩,⟨(R u1 Z1674 1),Z7138,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u57 Z3019 57)⟩,⟨⟨Z247,(R (R Z4819 u76 76) u112 112),Z247,Z247⟩,⟨Z1119,(R (R (R Z5657 u38 38) u50 50) u100 100),Z1119,Z1119⟩,⟨Z1963,(R Z7413 u28 28),Z1963,Z1963⟩,Z3385⟩,⟨⟨(R u1 Z402 1),(R (R Z4968 u38 38) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1320,Z6757,Z1320,Z1320⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7734 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3611⟩,⟨⟨(R u7 Z719 7),(R (R Z5250 u22 22) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z6889,Z1553,Z1553⟩,Z2645,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4666 u112 112) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R (R Z5497 u50 50) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 Z1755 106),(R Z7192 u28 28),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z310 7),(R (R Z4854 u38 38) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5732 u38 38) u50 50) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z7469,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3441⟩,⟨⟨(R u106 Z486 106),(R (R (R Z5000 u78 78) u100 100) u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1369,Z6788,Z1369,Z1369⟩,⟨Z2415,(R Z7761 u28 28),Z2415,Z2415⟩,Z3651⟩,⟨⟨Z758,(R (R Z5302 u22 22) u50 50),Z758,Z758⟩,⟨Z1585,Z6927,Z1585,Z1585⟩,Z2665,(R (R Z4023 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4768 u22 22) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),(R Z5564 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1814 u100 100),Z7260,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z4903 u76 76) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R (R (R Z5841 u50 50) u112 112) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u56 Z2038 56),(R Z7589 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3489⟩,⟨⟨Z557,(R (R Z5042 u50 50) u78 78),Z557,Z557⟩,⟨Z1392,Z6837,Z1392,Z1392⟩,⟨(R (R Z2478 u46 46) u64 64),Z7825,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3754⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R Z5345 u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨Z1606,Z7007,Z1606,Z1606⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z4096 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4792 u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R (R Z5602 u38 38) u50 50),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1897 u53 53),Z7302,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3339⟩,⟨⟨(R u71 Z362 71),(R (R Z4945 u78 78) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z6733,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z7636,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3548⟩,⟨⟨(R Z649 u78 78),(R (R Z5220 u22 22) u124 124),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1484,Z6862,Z1484,Z1484⟩,(R (R Z2608 u118 118) u122 122),Z3854⟩,⟨⟨(R u65 Z856 65),Z5396,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1644,Z7077,Z1644,Z1644⟩,(R u56 Z2888 56),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4492 u50 50) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5452 u100 100) u124 124),Z917,Z917⟩,⟨(R u65 Z1695 65),Z7152,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4826 u76 76) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1127 u118 118),(R (R Z5685 u100 100) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1973 u118 118),(R Z7434 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3412⟩,⟨⟨(R u65 Z424 65),(R (R Z4977 u78 78) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),Z6764,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2336,(R Z7740 u28 28),Z2336,Z2336⟩,Z3616⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5261 u22 22) u38 38) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,Z6893,Z1557,Z1557⟩,Z2651,Z3955⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4704 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z998 84),(R Z5508 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1761 u100 100),Z7200,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z3231⟩,⟨⟨(R u7 Z317 7),(R (R Z4877 u50 50) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R (R Z5742 u38 38) u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2010 71),Z7482,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3447⟩,⟨⟨Z499,(R (R Z5007 u38 38) u78 78),Z499,Z499⟩,⟨Z1375,(R Z6808 u28 28),Z1375,Z1375⟩,⟨(R Z2427 u43 43),Z7769,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3663⟩,⟨⟨Z771,(R Z5320 u112 112),Z771,Z771⟩,⟨Z1590,Z6944,Z1590,Z1590⟩,Z2674,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1014 84),(R Z5572 u50 50),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,Z7270,Z1824,Z1824⟩,(R u126 Z3294 126)⟩,⟨⟨Z334,(R (R (R Z4926 u22 22) u38 38) u78 78),Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z5856 u50 50),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2052 u38 38),(R Z7594 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3501⟩,⟨⟨Z599,(R (R Z5056 u78 78) u124 124),Z599,Z599⟩,⟨(R u84 Z1425 84),(R Z6843 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨Z811,(R (R Z5357 u50 50) u100 100),Z811,Z811⟩,⟨(R (R Z1630 u30 30) u64 64),Z7042,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u56 Z2832 56),(R Z4196 u22 22)⟩⟩,⟨⟨⟨Z163,(R Z4800 u76 76),Z163,Z163⟩,⟨(R u117 Z1058 117),(R Z5626 u50 50),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1902,Z7346,Z1902,Z1902⟩,Z3353⟩,⟨⟨(R u71 Z366 71),(R Z4951 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z6738 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7668,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3566⟩,⟨⟨Z654,(R (R Z5224 u22 22) u38 38),Z654,Z654⟩,⟨(R Z1495 u125 125),Z6869,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2619,Z3861⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5403 u50 50),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1651,(R Z7097 u28 28),Z1651,Z1651⟩,(R u56 Z2897 56),Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4416 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,Z5418,Z897,Z897⟩,⟨Z1656,Z7123,Z1656,Z1656⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4808 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5637 u112 112),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z7370,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3373⟩,⟨⟨Z386,(R Z4958 u78 78),Z386,Z386⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6746,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2234 107),(R Z7692 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3579⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5235 u22 22) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 Z1530 126),Z6881,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2633,Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4512 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5463 u38 38),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1712,Z7165,Z1712,Z1712⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z295 u78 78),(R Z4837 u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1137 7),(R (R Z5693 u50 50) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z7448 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3424⟩,⟨⟨Z446,(R (R Z4985 u50 50) u78 78),Z446,Z446⟩,⟨Z1341,Z6779,Z1341,Z1341⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7749 u28 28),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3635⟩,⟨⟨(R u71 Z742 71),(R (R Z5286 u22 22) u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1578,Z6899,Z1578,Z1578⟩,Z2658,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4739 u76 76) u78 78) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1003 84),(R Z5519 u124 124),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1788,Z7241,Z1788,Z1788⟩,Z3246⟩,⟨⟨(R u71 Z322 71),(R (R Z4884 u76 76) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5818 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z7541,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3456⟩,⟨⟨(R Z519 u43 43),(R Z5031 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1384,Z6817,Z1384,Z1384⟩,⟨Z2443,Z7789,Z2443,Z2443⟩,Z3691⟩,⟨⟨Z778,(R Z5329 u38 38),Z778,Z778⟩,⟨Z1598,Z6985,Z1598,Z1598⟩,(R u117 Z2757 117),(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4782 u22 22) u76 76) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5590 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,Z7284,Z1834,Z1834⟩,Z3321⟩,⟨⟨(R u7 Z339 7),(R (R Z4936 u22 22) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),Z6715,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z7607,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3519⟩,⟨⟨Z621,(R (R Z5202 u22 22) u50 50),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z6849,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2547 121),Z3789⟩,⟨⟨(R u65 Z843 65),(R Z5368 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,(R Z7058 u28 28),Z1637,Z1637⟩,(R u117 Z2865 117),(R (R Z4228 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4440,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z904 84),(R Z5429 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),(R Z7134 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4814 u76 76) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5645 u124 124),Z1108,Z1108⟩,⟨Z1954,Z7390,Z1954,Z1954⟩,Z3380⟩,⟨⟨(R u1 Z395 1),(R Z4965 u78 78),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,Z6753,Z1316,Z1316⟩,⟨Z2310,Z7713,Z2310,Z2310⟩,Z3596⟩,⟨⟨(R u7 Z713 7),(R Z5242 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),Z6886,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2642,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4644 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z5487,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u106 Z1743 106),Z7181,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4847 u76 76) u100 100) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R (R Z5725 u38 38) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z7459,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4991 u38 38) u78 78) u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1363 u28 28),Z6785,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z7754 u28 28),Z2401,Z2401⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5296 u22 22) u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,Z6912,Z1582,Z1582⟩,Z2662,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4746 u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1007 84),(R (R Z5536 u38 38) u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1802 107),(R Z7252 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z3256⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4892 u50 50) u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5826 u50 50) u124 124),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2030,(R Z7578 u28 28),Z2030,Z2030⟩,Z3471⟩,⟨⟨Z547,(R (R Z5037 u78 78) u112 112),Z547,Z547⟩,⟨Z1389,Z6831,Z1389,Z1389⟩,⟨Z2463,Z7801,Z2463,Z2463⟩,Z3735⟩,⟨⟨Z783,Z5339,Z783,Z783⟩,⟨Z1603,(R Z6996 u28 28),Z1603,Z1603⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z4074 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4787 u76 76) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,(R (R Z5596 u100 100) u124 124),Z1023,Z1023⟩,⟨Z1882,(R Z7297 u28 28),Z1882,Z1882⟩,Z3328⟩,⟨⟨(R u7 Z343 7),(R (R Z4940 u78 78) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z6729,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z7624,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3545⟩,⟨⟨Z644,(R (R Z5211 u22 22) u38 38),Z644,Z644⟩,⟨Z1475,Z6858,Z1475,Z1475⟩,Z2589,Z3824⟩,⟨⟨(R u65 Z851 65),(R Z5391 u50 50),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1641,(R Z7072 u28 28),Z1641,Z1641⟩,(R u56 (R u54 Z2882 54) 56),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4470 u38 38) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z908,(R (R Z5443 u38 38) u100 100),Z908,Z908⟩,⟨(R u1 Z1675 1),Z7140,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z268 u22 22),(R (R Z4820 u50 50) u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1124 u118 118),(R (R (R Z5661 u38 38) u100 100) u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1965,Z7416,Z1965,Z1965⟩,Z3386⟩,⟨⟨(R u65 Z415 65),(R Z4971 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,Z6758,Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7735 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5252 u22 22) u50 50) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z6890,Z1554,Z1554⟩,Z2646,(R Z3899 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4670 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z952 84),(R Z5498 u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 Z1756 106),Z7195,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4857 u38 38) u76 76) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5736 u38 38) u112 112) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z7472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3443⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5001 u78 78) u100 100),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1370,Z6791,Z1370,Z1370⟩,⟨(R Z2423 u43 43),(R Z7762 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3656⟩,⟨⟨Z761,(R (R Z5305 u22 22) u124 124),Z761,Z761⟩,⟨Z1586,(R Z6936 u28 28),Z1586,Z1586⟩,Z2666,(R (R Z4024 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4769 u22 22) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1011 84),Z5565,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1819,Z7263,Z1819,Z1819⟩,(R Z3260 u125 125)⟩,⟨⟨(R u71 Z331 71),(R (R Z4922 u22 22) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),(R (R Z5842 u50 50) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u56 Z2047 56),(R Z7590 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3491⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z5045 u50 50) u78 78) u124 124),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1393,(R Z6839 u28 28),Z1393,Z1393⟩,⟨(R (R Z2479 u44 44) u64 64),Z7830,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3756⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R Z5346 u50 50),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨Z1614,Z7017,Z1614,Z1614⟩,(R (R u117 Z2771 117) u125 125),(R Z4104 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4793 u50 50) u76 76),Z141,Z141⟩,⟨(R u117 Z1053 117),(R (R Z5606 u38 38) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1898,(R Z7322 u28 28),Z1898,Z1898⟩,Z3341⟩,⟨⟨(R u71 Z363 71),(R (R Z4946 u50 50) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z6734,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7647 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3550⟩,⟨⟨(R Z650 u78 78),(R Z5221 u22 22),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1485,Z6864,Z1485,Z1485⟩,(R (R Z2611 u118 118) u122 122),Z3858⟩,⟨⟨Z859,(R (R Z5397 u50 50) u112 112),Z859,Z859⟩,⟨Z1646,Z7080,Z1646,Z1646⟩,(R u56 (R u54 Z2890 54) 56),Z4368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4494 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z5453 u100 100),Z932,Z932⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z3055 121)⟩,⟨⟨Z285,(R (R Z4827 u38 38) u76 76),Z285,Z285⟩,⟨(R Z1128 u118 118),(R Z5686 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1974 u118 118),Z7437,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3413⟩,⟨⟨(R u65 Z427 65),(R Z4978 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u122 122),(R Z6769 u28 28),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7741 u28 28),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3618⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1560,Z6894,Z1560,Z1560⟩,Z2652,(R (R Z3974 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4735 u76 76) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z999 84),(R Z5510 u38 38),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z7210,Z1765,Z1765⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z318 71),(R Z4878 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R (R Z5745 u38 38) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),(R Z7491 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3449⟩,⟨⟨Z514,(R (R (R Z5010 u38 38) u78 78) u124 124),Z514,Z514⟩,⟨Z1376,Z6810,Z1376,Z1376⟩,⟨(R u107 Z2438 107),Z7771,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3665⟩,⟨⟨Z773,(R Z5321 u50 50),Z773,Z773⟩,⟨Z1591,(R Z6961 u28 28),Z1591,Z1591⟩,(R u56 Z2683 56),(R (R Z4041 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4773 u22 22) u38 38) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1015 84),(R (R Z5575 u50 50) u124 124),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1825,Z7272,Z1825,Z1825⟩,(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z4929 u22 22) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R (R Z5862 u50 50) u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z7595 u28 28),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3503⟩,⟨⟨Z603,(R (R Z5196 u22 22) u100 100),Z603,Z603⟩,⟨(R u84 Z1431 84),(R Z6845 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 (R u117 Z2538 117) 121),Z3760⟩,⟨⟨(R u1 Z814 1),(R (R Z5361 u100 100) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7043 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2851 u53 53),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4801 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1062 117),(R Z5630 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),(R Z7354 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3355⟩,⟨⟨(R u71 Z367 71),(R Z4952 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,Z6739,Z1282,Z1282⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7671,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3569⟩,⟨⟨Z657,(R Z5227 u22 22),Z657,Z657⟩,⟨(R Z1496 u125 125),Z6872,(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2620,Z3862⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R (R Z5406 u50 50) u124 124),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1652,Z7100,Z1652,Z1652⟩,(R u57 Z2940 57),(R Z4396 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4420,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5420 u38 38),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1657,(R Z7128 u28 28),Z1657,Z1657⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4811 u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z5638 u50 50),Z1104,Z1104⟩,⟨Z1919,Z7377,Z1919,Z1919⟩,Z3375⟩,⟨⟨Z387,(R (R Z4959 u78 78) u112 112),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z6747,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2235 107),(R Z7695 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3589⟩,⟨⟨Z705,(R (R Z5236 u22 22) u38 38),Z705,Z705⟩,⟨(R u126 Z1533 126),Z6883,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2634,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4546 u38 38) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),(R Z5481 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7166,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4838 u38 38) u76 76) u100 100),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1139 7),(R (R (R Z5696 u50 50) u100 100) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R Z7450 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3425⟩,⟨⟨Z452,(R Z4986 u78 78),Z452,Z452⟩,⟨Z1355,Z6780,Z1355,Z1355⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7751 u28 28),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3641⟩,⟨⟨(R u71 Z745 71),(R (R Z5290 u22 22) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1579,Z6900,Z1579,Z1579⟩,Z2659,(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4740 u38 38) u76 76) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1004 84),(R (R Z5526 u50 50) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1789 u43 43),Z7243,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3247⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R (R Z5821 u112 112) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z7547,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3458⟩,⟨⟨(R u107 Z535 107),(R (R Z5034 u78 78) u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1385,(R Z6819 u28 28),Z1385,Z1385⟩,⟨(R u107 Z2444 107),Z7796,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3692⟩,⟨⟨Z779,Z5332,Z779,Z779⟩,⟨Z1600,(R Z6992 u28 28),Z1600,Z1600⟩,(R u117 Z2758 117),(R Z4048 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4783 u22 22) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1020 84),(R (R Z5591 u100 100) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,Z7285,Z1837,Z1837⟩,Z3322⟩,⟨⟨(R u7 Z340 7),(R Z4937 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),Z6716,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z7612,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3521⟩,⟨⟨Z625,(R Z5208 u22 22),Z625,Z625⟩,⟨(R (R Z1470 u30 30) u61 61),Z6851,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2548 121),Z3799⟩,⟨⟨(R u65 Z845 65),(R (R Z5371 u38 38) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,Z7061,Z1638,Z1638⟩,(R u117 Z2866 117),(R (R Z4246 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4442 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z905 84),Z5435,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1666 1),(R Z7135 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4815 u38 38) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5652 u124 124),Z1110,Z1110⟩,⟨Z1955,(R Z7401 u28 28),Z1955,Z1955⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z4966 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z6754 u28 28),Z1317,Z1317⟩,⟨(R (R Z2316 u46 46) u61 61),Z7724,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u7 Z714 7),(R Z5246 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),Z6887,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2643,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4650 u50 50) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R Z5488 u50 50) u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1744,Z7183,Z1744,Z1744⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4852 u38 38) u76 76) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R (R Z5726 u38 38) u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z7461,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3434⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4995 u78 78) u100 100) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1364 u28 28),Z6786,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,(R Z7757 u28 28),Z2403,Z2403⟩,Z3647⟩,⟨⟨(R u71 Z751 71),(R (R Z5298 u22 22) u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1583,(R Z6922 u28 28),Z1583,Z1583⟩,Z2663,(R (R Z4021 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4749 u76 76) u78 78) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1008 84),(R (R Z5540 u38 38) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u107 Z1805 107),(R Z7254 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z3257⟩,⟨⟨(R u71 Z328 71),(R (R Z4893 u50 50) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),(R Z5830 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2035,Z7581,Z2035,Z2035⟩,Z3472⟩,⟨⟨Z548,(R (R (R Z5040 u78 78) u112 112) u124 124),Z548,Z548⟩,⟨Z1390,Z6832,Z1390,Z1390⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7810,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3750⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5341 u38 38),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1604,(R Z6999 u28 28),Z1604,Z1604⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4092 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4788 u38 38) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u22 22),(R Z5600 u38 38),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7298,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,Z3333⟩,⟨⟨(R u7 Z344 7),(R (R Z4941 u38 38) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),Z6731,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z7625,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3546⟩,⟨⟨(R Z646 u78 78),(R Z5214 u22 22),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1476,Z6860,Z1476,Z1476⟩,Z2602,Z3830⟩,⟨⟨(R u65 Z853 65),Z5392,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1642,Z7073,Z1642,Z1642⟩,(R u56 Z2884 56),(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4486 u100 100) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5446 u100 100),Z909,Z909⟩,⟨(R u65 Z1689 65),Z7143,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z269 u38 38),(R (R Z4824 u76 76) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1125 u118 118),(R (R Z5662 u38 38) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1968,(R Z7424 u28 28),Z1968,Z1968⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R (R Z4972 u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z6759,Z1326,Z1326⟩,⟨Z2323,(R Z7736 u28 28),Z2323,Z2323⟩,Z3614⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5256 u22 22) u100 100) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,(R Z6891 u28 28),Z1555,Z1555⟩,Z2647,Z3915⟩⟩,⟨⟨⟨Z35,(R Z4676 u50 50),Z35,Z35⟩,⟨Z969,(R Z5501 u124 124),Z969,Z969⟩,⟨Z1757,Z7197,Z1757,Z1757⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z4858 u38 38) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5737 u38 38) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z7480,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3445⟩,⟨⟨Z493,(R (R (R Z5005 u38 38) u78 78) u112 112),Z493,Z493⟩,⟨Z1372,Z6799,Z1372,Z1372⟩,⟨Z2425,(R Z7766 u28 28),Z2425,Z2425⟩,Z3658⟩,⟨⟨Z769,(R (R Z5312 u22 22) u124 124),Z769,Z769⟩,⟨Z1588,Z6939,Z1588,Z1588⟩,(R u56 Z2671 56),(R (R Z4026 u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4770 u22 22) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1012 84),(R (R Z5566 u50 50) u112 112),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1821,Z7265,Z1821,Z1821⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z332 71),(R (R Z4923 u22 22) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R (R Z5845 u112 112) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2048,(R Z7591 u28 28),Z2048,Z2048⟩,Z3498⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5046 u50 50) u78 78),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1421,(R Z6840 u28 28),Z1421,Z1421⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7846,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5350 u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7020,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2825,(R (R Z4116 u78 78) u124 124)⟩⟩,⟨⟨⟨Z156,(R Z4798 u76 76),Z156,Z156⟩,⟨Z1054,(R Z5607 u38 38),Z1054,Z1054⟩,⟨Z1899,Z7325,Z1899,Z1899⟩,Z3351⟩,⟨⟨(R u71 Z364 71),(R Z4947 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),Z6735,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z7650 u28 28),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3563⟩,⟨⟨Z651,(R Z5222 u22 22),Z651,Z651⟩,⟨Z1487,Z6867,Z1487,Z1487⟩,(R (R Z2612 u118 118) u122 122),Z3859⟩,⟨⟨Z864,(R (R Z5401 u112 112) u124 124),Z864,Z864⟩,⟨Z1649,Z7088,Z1649,Z1649⟩,(R u56 (R u54 Z2891 54) 56),(R Z4374 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4506 u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5456 u38 38),Z935,Z935⟩,⟨(R u65 Z1701 65),Z7156,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨Z289,(R Z4830 u76 76),Z289,Z289⟩,⟨Z1129,(R (R (R Z5687 u50 50) u100 100) u112 112),Z1129,Z1129⟩,⟨(R Z1975 u118 118),(R Z7444 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R (R Z4979 u78 78) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1338 u122 122),Z6772,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7743 u28 28),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3619⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5266 u22 22) u38 38) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1566,Z6895,Z1566,Z1566⟩,Z2655,(R (R Z3976 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4736 u76 76) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1000 84),Z5513,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1768,(R Z7217 u28 28),Z1768,Z1768⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4881 u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5746 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2013 71),Z7494,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3451⟩,⟨⟨(R Z515 u43 43),(R (R Z5011 u38 38) u78 78),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1378,Z6811,Z1378,Z1378⟩,⟨(R u107 Z2439 107),Z7776,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3670⟩,⟨⟨Z774,Z5326,Z774,Z774⟩,⟨Z1592,Z6964,Z1592,Z1592⟩,(R (R Z2690 u20 20) u50 50),(R (R Z4042 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4776 u22 22) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1016 84),(R Z5576 u50 50),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1828,Z7273,Z1828,Z1828⟩,Z3317⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z5868 u124 124),Z1235,Z1235⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7596 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3505⟩,⟨⟨Z609,(R (R Z5197 u22 22) u38 38),Z609,Z609⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z6846 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨(R u1 Z817 1),(R Z5365 u38 38),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1633,Z7046,Z1633,Z1633⟩,(R u117 Z2862 117),(R (R Z4206 u22 22) u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4802 u38 38) u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u117 Z1064 117),Z5631,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1905 117),(R Z7355 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3357⟩,⟨⟨(R u71 Z368 71),(R Z4953 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,Z6741,Z1288,Z1288⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z7688 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3570⟩,⟨⟨Z663,(R (R Z5228 u22 22) u112 112),Z663,Z663⟩,⟨(R Z1497 u125 125),Z6875,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2623,Z3863⟩,⟨⟨(R u84 Z891 84),(R Z5407 u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1653,Z7102,Z1653,Z1653⟩,(R u57 Z2941 57),(R Z4400 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29116 ok29116)
