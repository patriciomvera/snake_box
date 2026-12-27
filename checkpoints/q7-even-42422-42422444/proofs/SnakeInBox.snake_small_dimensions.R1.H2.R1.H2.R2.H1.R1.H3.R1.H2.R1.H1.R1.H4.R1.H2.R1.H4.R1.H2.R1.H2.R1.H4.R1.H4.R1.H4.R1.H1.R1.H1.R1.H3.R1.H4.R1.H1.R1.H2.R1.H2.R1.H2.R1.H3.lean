import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s28790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740903416971292) (lf 57349) (lf 57349)) (node (lf 10847144912193109417990) (lf 9150666010240467468316) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973286983) (lf 1117015860944044116) (lf 5973286983) (lf 5973286983)) (node (lf 7583965233) (lf 7453223284083444187168) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537246853) (lf 126453166161978) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 8043681235024925491252) (lf 3154468903) (lf 3154468903)) (node (lf 5704818709) (lf 1103473178103300116) (lf 5704818709) (lf 5704818709)) (node (lf 140753999085758) (lf 101166881570864) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1237015) (lf 1053936877918584856) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 9150593966940080570422) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843407) (lf 1103512765085892696) (lf 1843407) (lf 1843407)) (lf 3309863)) (node (node (lf 4228112407) (lf 1117019159478976536) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744817) (lf 8412697187890150195264) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016421) (lf 7969714097152671875092) (lf 8121016421) (lf 8121016421)) (lf 3539285))) (node (node (node (lf 1204363) (lf 810742494416699403) (lf 1204363) (lf 1204363)) (node (lf 1450149) (lf 8265006130714777223212) (lf 1450149) (lf 1450149)) (node (lf 14698504387) (lf 8412724221582542372950) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 6494019616045590200356) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 123154631229524) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8634058110177997701172) (lf 1450033) (lf 1450033)) (node (lf 53332287348821) (lf 1103500666028621846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1116992771199516696) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 1080973869248479290) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 5682272791614206427148) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 87046200935750735069642768) (lf 819740899725983772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 963880277192114248) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 909828289731313684) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539307))) (node (node (node (lf 1613957) (lf 864790088797028363) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438154) (lf 8855419034664868462636) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 5436465223) (lf 8486529214475047567450) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 828755801064947750) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 981884780365168694) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 134701180911652) (lf 53332287234073) (lf 53332287234073)) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 1008916274136809496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629402) (lf 1026943867054456890) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806309) (lf 6272640659568023879692) (lf 6778806309) (lf 6778806309)) (lf 3244351)) (node (node (lf 2617548835) (lf 8043681221830785957916) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565910847266820) (lf 8634058121173113978952) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1974509) (lf 7453250300183650320406) (lf 1974509) (lf 1974509)) (lf 3449251))) (node (node (node (lf 221195) (lf 100061195714571) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 8486322028001467220020) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078722576) (lf 9150666047623862812768) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1153058410315284664) (lf 7010555475006696325162) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 29138736029715) (lf 1117024658312331376) (lf 29138736029715) (lf 29138736029715)) (node (lf 819754100241744018) (lf 1053942375477051446) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1794139) (lf 1103512762401538096) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 103914386186381) (lf 1117010363385823256) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575607) (lf 8412616123096857378880) (lf 12953575607) (lf 12953575607)) (node (lf 61029808136231) (lf 5682272796012252938260) (lf 61029808136231) (lf 61029808136231)) (lf 3227975)) (node (node (lf 10773348923200854310916) (lf 8855401011470265925660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497987) (lf 981902372551442516) (lf 118210990497987) (lf 118210990497987)) (node (lf 16175194343) (lf 7453223280784909303834) (lf 16175194343) (lf 16175194343)) (lf 105557411430411)))) (node (node (node (node (lf 155655) (lf 85767544340491) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 8043591158634331406380) (lf 12282355879) (lf 12282355879)) (node (lf 5973352521) (lf 1117018059967332436) (lf 5973352521) (lf 5973352521)) (node (lf 1153054011731837104) (lf 7453277327278972731424) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385041) (lf 136348770959418) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 981883680853753908) (lf 7449468967) (lf 7449468967)) (node (lf 12618104419557713788998) (lf 1103489670777962516) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105537) (lf 7453376415266868084784) (lf 2105537) (lf 2105537))) (node (node (lf 84023517438318590189256710) (lf 98961684070424) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503480342) (lf 8855473083357955145782) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794255) (lf 6051198665889813790732) (lf 1794255) (lf 1794255)) (lf 3244331)) (node (node (lf 1319071) (lf 774704903452196892) (lf 1319071) (lf 1319071)) (node (lf 106115288670369) (lf 8412724209487914467392) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016393) (lf 6272640663966070390804) (lf 8121016393) (lf 8121016393)) (lf 3318163))) (node (node (node (lf 1597587) (lf 94567328596012) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 8486403088396713525292) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 8486529212276024311894) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 7969759141945038684196) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 126450682986507) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8486511179185817124916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769431) (lf 134702523744288) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 1071975470918910040) (lf 3514795) (lf 3514795))) (node (node (lf 10330573015638421454868) (lf 131948912001048) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12416639157) (lf 125351037141050) (lf 12416639157) (lf 12416639157)) (node (lf 7181459523) (lf 6051225687487578062860) (lf 7181459523) (lf 7181459523)) (lf 3522869)) (node (node (lf 123705863954589) (lf 8486322014807327686684) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 1035937872303784008) (lf 15235326147) (lf 15235326147)) (node (lf 131407411765419) (lf 909808493958610964) (lf 131407411765419) (lf 131407411765419)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 981883680853491723) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 8634085127377715462188) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 9150621008329054142554) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7453277330577507614758) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1117012563684425818) (lf 1812127763) (lf 1812127763)) (node (lf 16174817457) (lf 8265006136212335362102) (lf 16174817457) (lf 16174817457)) (node (lf 103972048137830297584074776) (lf 1103492970520854566) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3227925)) (node (node (lf 18143888236565) (lf 117653516222488) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1117015860944044090) (lf 12953559197) (lf 12953559197)) (node (lf 130307497435301) (lf 828755799320117260) (lf 130307497435301) (lf 130307497435301)) (lf 3375425)) (node (node (lf 11476967587) (lf 9150485866255372320796) (lf 11476967587) (lf 11476967587)) (node (lf 15369576645) (lf 8486511190180933402696) (lf 15369576645) (lf 15369576645)) (node (lf 1941677) (lf 855785094336987158) (lf 1941677) (lf 1941677)) (lf 3219847))) (node (node (node (lf 1269899) (lf 1053942377691824182) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 981883680853540916) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 8855491123045232099428) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 909828291207708714) (lf 2105589) (lf 2105589))) (node (node (lf 46732801155093) (lf 1008892084880637976) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387137825643986964) (lf 8486466144289054965814) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698504347) (lf 134703731900490) (lf 14698504347) (lf 14698504347)) (lf 3293467)) (node (node (lf 103914386137229) (lf 1080983764853276696) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 963875879145603136) (lf 12819292319) (lf 12819292319)) (node (lf 127008828350631) (lf 7453160227091591118868) (lf 127008828350631) (lf 127008828350631)) (lf 3162443)) (node (node (lf 125905692565667) (lf 8855419025868775440412) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 1080981565829988436) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943847) (lf 6494019610548032061466) (lf 16040943847) (lf 16040943847)) (lf 123154631229464)))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 286739) (lf 286739)) (node (lf 1035927981531652258) (lf 7379517379178834346028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270277) (lf 1080992560946430036) (lf 14564270277) (lf 14564270277)) (node (lf 140753663525040) (lf 891800692518862880) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 81605370723245044590002182) (lf 1116998270033264704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 1053941275965423668) (lf 12819243183) (lf 12819243183)) (node (lf 119311441649815) (lf 1103500665894404116) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248952545) (lf 909831590682116158) (lf 17248952545) (lf 17248952545))) (node (node (lf 100615985488019) (lf 1080962874132037656) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091735) (lf 105558753935418) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008926177661403294) (lf 828743704692031500) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3440941)) (node (node (lf 12819095703) (lf 810733700471226396) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 9150593972437638709312) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8121098313) (lf 6494019607249497178132) (lf 8121098313) (lf 8121098313)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 1035922481624170540) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1008900880974118956) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 9150621006130030886998) (lf 15906414733) (lf 15906414733)) (node (lf 1108019663920054450) (lf 855785095276511268) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 3288604689) (lf 131948912214027) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8486529193584326639668) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882073) (lf 134700912476192) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 909835981749305414) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 963875879145439256) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 136347495596090) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 7969687071156861091852) (lf 15369789603) (lf 15369789603)) (lf 3473719)) (node (node (lf 123708011454609) (lf 981870486714007580) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 8043744296414825070664) (lf 14161633475) (lf 14161633475)) (node (lf 1071986469458493610) (lf 6272586621870053474326) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3359091))) (node (node (node (lf 319495) (lf 1035926879670681652) (lf 319495) (lf 319495)) (node (lf 1351106279510458404) (lf 9150611975841031946284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1695943) (lf 8634103170363527299168) (lf 1695943) (lf 1695943)) (node (lf 2023639) (lf 909828290939273254) (lf 2023639) (lf 2023639))) (node (node (lf 14161191059) (lf 1080989262411497483) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 8486403093894271664182) (lf 3691421747) (lf 3691421747)) (node (lf 136903762043081) (lf 1103489672254357546) (lf 136903762043081) (lf 136903762043081)) (lf 3211543)) (node (node (lf 1946378261) (lf 126450682986520) (lf 1946378261) (lf 1946378261)) (node (lf 864795044384964764) (lf 1080990361923141690) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 9003074083391570215076) (lf 7010555458514021908492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 12013887651) (lf 1026906483659014172) (lf 12013887651) (lf 12013887651)) (node (lf 1026930679425286276) (lf 8486529204579442917448) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110620845065368920025317422) (lf 6051252716781923729434) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 85771235328024))) (node (node (node (lf 80999653353768227677749252) (lf 105557411708939) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486540) (lf 1080962874132086836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 9150666050922397696102) (lf 14698602707) (lf 14698602707)) (node (lf 2007229) (lf 7453376411968333201450) (lf 2007229) (lf 2007229))) (node (node (lf 99516339626131) (lf 1080949679992307736) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 8486484158687564480566) (lf 101716973625493) (lf 101716973625493)) (node (lf 745501) (lf 1103490773510832196) (lf 745501) (lf 745501)) (lf 3277089)) (node (node (lf 846763051944411276) (lf 1053965465221333016) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028272) (lf 1035933474257272896) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 6493947549655459119124) (lf 135805189808295) (lf 135805189808295)) (lf 3178833)) (node (node (lf 15369412773) (lf 8634085118581622439964) (lf 15369412773) (lf 15369412773)) (node (lf 1035945575462789314) (lf 1035947767908483156) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040943791) (lf 7453277323980437848090) (lf 16040943791) (lf 16040943791)) (lf 128652189450264)))) (node (node (node (node (lf 1138821) (lf 1053928084040663068) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 900814488306401324) (lf 12416589991) (lf 12416589991)) (node (lf 12175328513094792527882) (lf 8412697199984778100822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 972865486348484640) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 117653516222475) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 8855401024664405458996) (lf 16040452267) (lf 16040452267)) (node (lf 16577650887) (lf 134702523662358) (lf 16577650887) (lf 16577650887)) (node (lf 3187075) (lf 909835988728627270) (lf 3187075) (lf 3187075))) (node (node (lf 117658348609682) (lf 1008906378532012056) (lf 117658348609682) (lf 117658348609682)) (node (lf 135802505322647) (lf 981894675969933370) (lf 135802505322647) (lf 135802505322647)) (node (lf 17248821465) (lf 7453151215494289850380) (lf 17248821465) (lf 17248821465)) (lf 3211569)) (node (node (lf 35736342732825) (lf 8486313007608072929308) (lf 35736342732825) (lf 35736342732825)) (node (lf 9445602263833815416992) (lf 8855473088855513284672) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 7969759133148945661972) (lf 1925227) (lf 1925227)) (lf 3342697))) (node (node (node (lf 4630814725) (lf 1116987274916986924) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498147) (lf 1080958476085788716) (lf 129204227498147) (lf 129204227498147)) (node (lf 129755929673868) (lf 8486511200076538052698) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 909817290051633188) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 981902375839809622) (lf 10805715085) (lf 10805715085)) (node (lf 16174686383) (lf 9150620987438333214772) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 1103478676735262756) (lf 66526426865737) (lf 66526426865737)) (lf 3326221)) (node (node (lf 87421711769747) (lf 1116998268757737496) (lf 87421711769747) (lf 87421711769747)) (node (lf 1116998273120780468) (lf 1008926169741606970) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15772442819) (lf 7969714092754625363980) (lf 15772442819) (lf 15772442819)) (lf 3440955)) (node (node (lf 8265006124671624773776) (lf 8265006121918684200988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042054213) (lf 9150548940839411433544) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906726117) (lf 7453223278585886048278) (lf 15906726117) (lf 15906726117)) (lf 3252619))) (node (node (node (lf 1646737) (lf 1116991671687872523) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 7379517383576880857140) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396716473473078771784) (lf 8855473106447699329120) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577650871) (lf 7453340380972290916390) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1117019160754192486) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 981884780365381686) (lf 12148170915) (lf 12148170915)) (node (lf 136354476007638) (lf 134702523875376) (lf 136354476007638) (lf 136354476007638)) (lf 3326231)) (node (node (lf 1946329101) (lf 1008923970718318616) (lf 1946329101) (lf 1946329101)) (node (lf 11732417495893935505438) (lf 900825484228100160) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024039) (lf 909828289194442764) (lf 6913024039) (lf 6913024039)) (lf 3260741)) (node (node (lf 55528894275619) (lf 1116978477548601372) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090855) (lf 7969714100451206758426) (lf 132507192090855) (lf 132507192090855)) (lf 100064886702104))) (node (node (node (lf 9887652997285959254020) (lf 119852807700491) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 5704933397) (lf 1103478675124649996) (lf 5704933397) (lf 5704933397)) (node (lf 17248936127) (lf 8781559999676346351658) (lf 17248936127) (lf 17248936127))) (node (node (lf 98966516703378) (lf 94563637493784) (lf 98966516703378) (lf 98966516703378)) (node (lf 9002857884217955877012) (lf 8412724203990356328502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101288663) (lf 1103500669249847366) (lf 15101288663) (lf 15101288663)) (lf 3162407)) (node (node (lf 2214846487) (lf 1053967664244621336) (lf 2214846487) (lf 2214846487)) (node (lf 106115691421873) (lf 8043744292016778559552) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108012517094375590) (lf 6272613642368306118676) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293521)) (node (node (lf 8412526040113556504708) (lf 8855464061865049227292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 1026943867054456916) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 7453340374375221149722) (lf 1974385) (lf 1974385)) (lf 136348770959384))))) (node (node (node (node (node (lf 155653) (lf 85765799510027) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 810742494819418156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1035953265466703956) (lf 48933703852101) (lf 48933703852101)) (node (lf 1657386792661942320) (lf 828753601639006240) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11610988677) (lf 131948912001035) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 8265042163909842763828) (lf 4228243499) (lf 4228243499)) (node (lf 12544182333624451366932) (lf 1103475377126588436) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2105593) (lf 972878686393663536) (lf 2105593) (lf 2105593))) (node (node (lf 30238247673875) (lf 1080958476085461016) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 8486529194683838267446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843359) (lf 5534689831825006821388) (lf 1843359) (lf 1843359)) (lf 3326247)) (node (node (lf 10805829787) (lf 1080992560946429976) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 8486484164185122619456) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040457) (lf 6272631656766815633428) (lf 6913040457) (lf 6913040457)) (lf 3359063))) (node (node (node (lf 1335435) (lf 810742500255236140) (lf 1335435) (lf 1335435)) (node (lf 1515685) (lf 900814489111822380) (lf 1515685) (lf 1515685)) (node (lf 15772246211) (lf 8486511197877514797142) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 828755800930730020) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 125351037140999) (lf 1695903) (lf 1695903)) (node (lf 62126769446957) (lf 8855419039062914973748) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106603593) (lf 1103512760656707606) (lf 48934106603593) (lf 48934106603593)) (node (lf 3350935) (lf 1071967774337515594) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 5637619736) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076653869361651826838) (lf 1117002666804314170) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 87046201075363972919820304) (lf 8043600157037493141532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13356277955) (lf 981894675970031688) (lf 13356277955) (lf 13356277955)) (node (lf 131407546245323) (lf 101165002522644) (lf 131407546245323) (lf 131407546245323)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 900818890849321012) (lf 10000375941) (lf 10000375941)) (node (lf 1053936882281627786) (lf 9150566939844758159404) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449747535) (lf 8855464095949909688410) (lf 7449747535) (lf 7449747535)) (node (lf 7986798647) (lf 7453250308979743342630) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1053962168901124186) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 1008906378532044854) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769369) (lf 1103500666968145956) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 981871590655615114) (lf 1035937872303685656) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414162721943142426) (lf 1035951066443415610) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778560549) (lf 828753600296828940) (lf 6778560549) (lf 6778560549)) (lf 3277119)) (node (node (lf 2885984291) (lf 8265042150715703230492) (lf 2885984291) (lf 2885984291)) (node (lf 13490495683) (lf 8855419050058031251528) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 7969759134248457289750) (lf 16175177901) (lf 16175177901)) (lf 3506553))) (node (node (node (lf 352267) (lf 100064886947894) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 8855256909476329340980) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 8634112179761805312100) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812229816) (lf 7453277332776530870314) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004497941) (lf 900805692213133336) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 1080963973643927606) (lf 1482805) (lf 1482805)) (node (lf 6107521051) (lf 134702926594110) (lf 6107521051) (lf 6107521051)) (lf 3195163)) (node (node (lf 88521223348365) (lf 1008926169741606936) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 8486403099391829803072) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563297027211302) (lf 5903633724897170210836) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260743)) (node (node (lf 10773348927598900822020) (lf 8265123215508996046876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127007083520195) (lf 1008923970718318676) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 6272640667264605274138) (lf 132507192058031) (lf 132507192058031)) (lf 5637341195)))) (node (node (node (node (lf 155659) (lf 85771235786780) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 8264952087519248678956) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 1053968763756265556) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507124990128) (lf 909828290536620064) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647185) (lf 900825483422728203) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 1008905279020630068) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419557713788950) (lf 1103490770289606676) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17249018097) (lf 909823887121399856) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546404981246148614) (lf 1008905279020367896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091763) (lf 9150620988537844842550) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794207) (lf 6124985642184786214924) (lf 1794207) (lf 1794207)) (lf 3260715)) (node (node (lf 10671579287) (lf 8043555121041219354652) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 8486511185782886891584) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121098341) (lf 828753600833699860) (lf 8121098341) (lf 8121098341)) (lf 3391845))) (node (node (node (lf 1597603) (lf 94563637493771) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8855337969871575646252) (lf 58827831877675) (lf 58827831877675)) (node (lf 15906463941) (lf 8855464093750886432854) (lf 15906463941) (lf 15906463941)) (node (lf 1859795) (lf 7010555471708161441828) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 128649974677515) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 8634085131775761973300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287348761) (lf 1103489671583268896) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 7453367415764194721854) (lf 3547567) (lf 3547567))) (node (node (lf 1261056276323049494) (lf 136347495383064) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 12953526455) (lf 126450682986554) (lf 12953526455) (lf 12953526455)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 106113677893777) (lf 8855256896282189807644) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 1053952271081701448) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 8781559987581718446100) (lf 129207851638955) (lf 129207851638955)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 981883684142137396) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8855446056262632734764) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 9150639022727563657306) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 855785095410728998) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 1035951066443415563) (lf 10134659219) (lf 10134659219)) (node (lf 16174686353) (lf 900819986669961270) (lf 16174686353) (lf 16174686353)) (node (lf 103972048137830297449857048) (lf 1103500667102363686) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3277077)) (node (node (lf 18143888236557) (lf 119852807913496) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 1035953265466703930) (lf 12685058221) (lf 12685058221)) (node (lf 1099008066820260036) (lf 7010528436916257636364) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408193)) (node (node (lf 12013838499) (lf 963856087936303132) (lf 12013838499) (lf 12013838499)) (node (lf 13490495621) (lf 8634085142770878251080) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 909828289865531414) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 1400971) (lf 1080963973643681803) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 1008905279020417076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 9150639028225121796196) (lf 5839151171) (lf 5839151171)) (node (lf 2105581) (lf 972878685991010346) (lf 2105581) (lf 2105581))) (node (node (lf 46732801187861) (lf 1026906483658555416) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347742228) (lf 8855401025763917086774) (lf 169328347742228) (lf 169328347742228)) (node (lf 120410617757850) (lf 16443179088) (lf 120410617757850) (lf 120410617757850)) (lf 3178785)) (node (node (lf 720662262378037388) (lf 1117012562409111576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 864796144030826654) (lf 981890277923520576) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941383) (lf 7969669061156398088212) (lf 135805726941383) (lf 135805726941383)) (lf 3195211)) (node (node (lf 12148121765) (lf 9150566931048665137180) (lf 12148121765) (lf 12148121765)) (node (lf 127008023044291) (lf 1117010363385823316) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411994831) (lf 828755800259641370) (lf 131407411994831) (lf 131407411994831)) (lf 125351036649483)))) (node (node (node (node (lf 548883) (lf 1008892087766876188) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 819749695819005996) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303684) (lf 1117021358502264916) (lf 118760746303684) (lf 118760746303684)) (node (lf 974899) (lf 7969885240535582031904) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 109960491597896) (lf 1187979) (lf 1187979)) (node (lf 16040468655) (lf 1080962874132299828) (lf 16040468655) (lf 16040468655)) (node (lf 14430134471) (lf 1103512760522489876) (lf 14430134471) (lf 14430134471)) (node (lf 17248952513) (lf 972881985465417790) (lf 17248952513) (lf 17248952513))) (node (node (lf 118209782145171) (lf 1116991671687872536) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 1008911876090232890) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 1302679) (lf 8043591149838238384156) (lf 1302679) (lf 1302679)) (node (lf 9445602264933595545760) (lf 8486529200181396406336) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621357445350457416) (lf 828755799856988180) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 1080958476085461003) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 1026915279752036396) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15839346884) (lf 9150639020528540401750) (lf 15839346884) (lf 15839346884)) (node (lf 2040053) (lf 909828290805055524) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 131950724382804) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 8855464075059188760628) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 1103500666699710496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 1071967769371213898) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 981890277923356696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184565) (lf 981902372551442490) (lf 136902151184565) (lf 136902151184565)) (node (lf 15772475619) (lf 6272613637970259607564) (lf 15772475619) (lf 15772475619)) (lf 3522871)) (node (node (lf 864779649745649808) (lf 1008892084880883740) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15235375299) (lf 8265105225299742343240) (lf 15235375299) (lf 15235375299)) (node (lf 1062978719843958954) (lf 7453178242589612261398) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3391859))) (node (node (node (lf 581639) (lf 1053941278180196404) (lf 581639) (lf 581639)) (node (lf 1351106279510458380) (lf 8855473077860397006892) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714439) (lf 8855464099248444571744) (lf 16040714439) (lf 16040714439)) (node (lf 2023607) (lf 101166210482214) (lf 2023607) (lf 2023607))) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 8633977046484216512566) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1103490771766001706) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 1946378253) (lf 128649974677528) (lf 1946378253) (lf 1946378253)) (node (lf 1564735) (lf 1117019159478976570) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 7453277316283856453644) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178821)) (node (node (lf 15235113123) (lf 1035913683047972892) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8855464086054305038408) (lf 1630279) (lf 1630279)) (node (lf 13503521126143666798638) (lf 6272613645666841002010) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 94560952975371))) (node (node (node (lf 9887580933094851559428) (lf 109960491499578) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709974640019669132) (lf 7379562419573154644020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1103463281961631756) (lf 14430134419) (lf 14430134419)) (node (lf 1941693) (lf 8781541985277836836906) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626117) (lf 1116978477548142616) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 8634058111277509328950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 794709) (lf 134703328395332) (lf 794709) (lf 794709)) (lf 3326241)) (node (node (lf 846764701413179532) (lf 1080987063388209176) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028256) (lf 1053947873035190336) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846534) (lf 7453178241490100633620) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211601)) (node (node (lf 15369281669) (lf 8855446047466539712540) (lf 15369281669) (lf 15369281669)) (node (lf 1035945575865450695) (lf 1053962166686400596) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911055) (lf 855785094605422618) (lf 16040911055) (lf 16040911055)) (lf 131948911722507)))) (node (node (node (node (lf 1204357) (lf 1080949681804935196) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 94563637608492) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385788735498) (lf 8486484176279750525014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 6272640672762163413028) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 117657073008724) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8265123228703135580212) (lf 12819226791) (lf 12819226791)) (node (lf 14430036119) (lf 1103489670912180246) (lf 14430036119) (lf 14430036119)) (node (lf 3195139) (lf 972886383511928902) (lf 3195139) (lf 3195139))) (node (node (lf 117659959222418) (lf 1026920777309929496) (lf 117659959222418) (lf 117659959222418)) (node (lf 7010591510958326464662) (lf 1008916274136809530) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272225) (lf 666609716033650700) (lf 15101272225) (lf 15101272225)) (lf 3244337)) (node (node (lf 53330676293661) (lf 8855247889082935050268) (lf 53330676293661) (lf 53330676293661)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 7010555462912068419604) (lf 61030076604459) (lf 61030076604459)) (lf 3359083))) (node (node (node (lf 1155205) (lf 819754091852234763) (lf 1155205) (lf 1155205)) (node (lf 129204361715875) (lf 1116987273641623596) (lf 129204361715875) (lf 129204361715875)) (node (lf 15839297676) (lf 8634085152666482901082) (lf 15839297676) (lf 15839297676)) (node (lf 8121147495) (lf 7969903257133114802212) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1008926172627337306) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 9150666023434607001652) (lf 12953460909) (lf 12953460909)) (node (lf 48933972287513) (lf 134702523777060) (lf 48933972287513) (lf 48933972287513)) (lf 3162383)) (node (node (lf 120407194837147) (lf 109956800512024) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576050203) (lf 1026940568519524410) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442787) (lf 7010501415318493364236) (lf 15772442787) (lf 15772442787)) (lf 3473723)) (node (node (lf 1008911880453079184) (lf 8486367050803601473564) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 11953868501719538221060) (lf 8265123239698251857992) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1941739) (lf 828753600967917590) (lf 1941739) (lf 1941739)) (lf 3375481))) (node (node (node (lf 13422952580) (lf 1116991672963498036) (lf 13422952580) (lf 13422952580)) (node (lf 97318390292621) (lf 819754093865517108) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 9150621011627589025888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 7453367402570055188518) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 1080992562758418538) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 1008906378532257846) (lf 12148170899) (lf 12148170899)) (node (lf 136354006221000) (lf 1103489672657010736) (lf 136354006221000) (lf 136354006221000)) (lf 3408153)) (node (node (lf 88521223397525) (lf 1026938369496236056) (lf 88521223397525) (lf 88521223397525)) (node (lf 11732417495893667069982) (lf 7896107289032050409536) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7449927751) (lf 7453340366678639755276) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 55528894341157) (lf 8043744272225569259548) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175194347) (lf 6272631660065350516762) (lf 16175194347) (lf 16175194347)) (lf 3892510731))) (node (node (node (lf 86321394720901) (lf 123154631229498) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719399) (lf 8486367063997741006900) (lf 3288719399) (lf 3288719399)) (node (lf 5973385285) (lf 1103489670241091596) (lf 5973385285) (lf 5973385285)) (node (lf 2023663) (lf 8781623050071129653290) (lf 2023663) (lf 2023663))) (node (node (lf 98966046916740) (lf 963864884028997656) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424645268) (lf 8486511180285328752694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843419) (lf 1103512763877933126) (lf 1843419) (lf 1843419)) (lf 3211559)) (node (node (lf 4228128799) (lf 1080989262411497496) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 8265105220901695832128) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 828750302298767380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342673)) (node (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1035951066443415636) (lf 4899528773) (lf 4899528773)) (node (lf 7584211025) (lf 7453367395972985421850) (lf 7584211025) (lf 7584211025)) (lf 774704900767711243))))) (node (node (node (node (node (lf 286725) (lf 85771235573788) (lf 286725) (lf 286725)) (node (lf 12282290339) (lf 7379508371979579588652) (lf 12282290339) (lf 12282290339)) (node (lf 5436416069) (lf 1053967664244621396) (lf 5436416069) (lf 5436416069)) (node (lf 141303419363505) (lf 7453232291282698944544) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 11611119757) (lf 131950724382778) (lf 11611119757) (lf 11611119757)) (node (lf 7449468971) (lf 8486403092794760036404) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 1103478675661520916) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 1071957878195994672) (lf 2105585) (lf 2105585))) (node (node (lf 47832447000599) (lf 1116987273641295896) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437512784544503578646) (lf 8855464076158700388406) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602703) (lf 5682263784414951669772) (lf 14698602703) (lf 14698602703)) (lf 3162411)) (node (node (lf 10805829783) (lf 1117021358502264856) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171361) (lf 8855419045659984740416) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121098343) (lf 6493992585651732906004) (lf 8121098343) (lf 8121098343)) (lf 3408215))) (node (node (node (lf 1597579) (lf 819749699509993516) (lf 1597579) (lf 1597579)) (node (lf 1515697) (lf 8043681230626878980140) (lf 1515697) (lf 1515697)) (node (lf 15772377291) (lf 8855446079352376918102) (lf 15772377291) (lf 15772377291)) (node (lf 2023651) (lf 7010528450110397169700) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 125351037141003) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 9150566944242804670516) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882133) (lf 134702523695130) (lf 66526426882133) (lf 66526426882133)) (node (lf 3449251) (lf 118759604551760) (lf 3449251) (lf 3449251))) (node (node (lf 48930482233367) (lf 119852807700504) (lf 48930482233367) (lf 48930482233367)) (node (lf 9076653868811560468630) (lf 119852807913530) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 7453160222693544607756) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 87046201075363972919787536) (lf 8264961085922410414108) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 1008916274136907848) (lf 13624713411) (lf 13624713411)) (node (lf 131407411962059) (lf 972878684514615316) (lf 131407411962059) (lf 131407411962059)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 98961684070411) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 8412724198492798189612) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 8781415882289246978086) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1080983766665396314) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833297) (lf 864791189650931766) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426767385) (lf 134702523793446) (lf 66526426767385) (lf 66526426767385)) (lf 3326223)) (node (node (lf 981871590588432522) (lf 1080973869248479256) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 1053965465221333050) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 7453232280287582666764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309887)) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 1941733) (lf 7453277321781414592534) (lf 1941733) (lf 1941733)) (lf 3539321))) (node (node (node (lf 614411) (lf 1008906381418037302) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 900818886352912436) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8855473108646722584676) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521802424) (lf 7969786166841337839658) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46731190542357) (lf 85767544340504) (lf 46731190542357) (lf 46731190542357)) (node (lf 169328347856932) (lf 1116992771199762486) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569931) (lf 134703329247300) (lf 14698569931) (lf 14698569931)) (lf 3244315)) (node (node (lf 103914654638229) (lf 1026940568519524376) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 8855337980866691924032) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 6272568606372032331796) (lf 131407143526599) (lf 131407143526599)) (lf 3293511)) (node (node (lf 12148056227) (lf 8412697168098940895260) (lf 12148056227) (lf 12148056227)) (node (lf 118211393167559) (lf 1026938369496236116) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194319) (lf 828753601236353050) (lf 16175194319) (lf 16175194319)) (lf 9328820248)))) (node (node (node (node (lf 286731) (lf 963856091493089308) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 8486313016404165951532) (lf 15503646887) (lf 15503646887)) (node (lf 13490512069) (lf 1080990361923141716) (lf 13490512069) (lf 13490512069)) (node (lf 1153054011731837104) (lf 7453340377673756033056) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647179) (lf 105558753935371) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 1026919677798547508) (lf 11879702699) (lf 11879702699)) (node (lf 14564384967) (lf 1103492969312894996) (lf 14564384967) (lf 14564384967)) (node (lf 17249018081) (lf 8781560002974881234992) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546408279848181766) (lf 1026919677798285336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761487) (lf 6272559594774731063308) (lf 1761487) (lf 1761487)) (lf 3309867)) (node (node (lf 12819095707) (lf 8264916049926136627228) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 8634085138372831739968) (lf 141300197630113) (lf 141300197630113)) (node (lf 7584129097) (lf 7453232284685629177876) (lf 7584129097) (lf 7584129097)) (lf 3424613))) (node (node (node (lf 873787397950750852) (lf 94567328809004) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 58827831894059) (lf 963864884029325356) (lf 58827831894059) (lf 58827831894059)) (node (lf 13624713357) (lf 9150611998930776129622) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 128652189450324) (lf 3288473613) (lf 3288473613)) (node (lf 11216124835161333678096) (lf 8855446060660679245876) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426882121) (lf 1103490771094913056) (lf 66526426882121) (lf 66526426882121)) (node (lf 3383707) (lf 7453376422963449479230) (lf 3383707) (lf 3383707))) (node (node (lf 1261056276323049492) (lf 900825483422728216) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 136902151184567) (lf 128649974677562) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772459235) (lf 6493947545257412608012) (lf 15772459235) (lf 15772459235)) (lf 3408183)) (node (node (lf 123705863938193) (lf 900805692213379100) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 1080973869248577608) (lf 14161600707) (lf 14161600707)) (node (lf 1071986469458690250) (lf 972858889278717972) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3457393))) (node (node (node (lf 13221798021) (lf 1008905279020367883) (lf 13221798021) (lf 13221798021)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 9150666044325327929434) (lf 1695947) (lf 1695947)) (node (lf 16712130743) (lf 882806693175001126) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 1053965467436007520) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827497320592) (lf 8043681236124437119030) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509769) (lf 1103512761730449446) (lf 123709622509769) (lf 123709622509769)) (lf 3326229)) (node (node (lf 2214830107) (lf 123151745450008) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 1080989262411497530) (lf 12685058205) (lf 12685058205)) (node (lf 1099008066820260004) (lf 7453250294686092181516) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440961)) (node (node (lf 15235063971) (lf 981870486714220572) (lf 15235063971) (lf 15235063971)) (node (lf 125907571875973) (lf 8855446071655795523656) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856929895) (lf 972878684648833046) (lf 62129856929895) (lf 62129856929895)) (lf 3383707))) (node (node (node (lf 1663115) (lf 1116992771199516683) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 1035926877187293236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 9150666049822886068324) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 7453340383171314171946) (lf 2105533) (lf 2105533))) (node (node (lf 46732801122309) (lf 1035913683047514136) (lf 46732801122309) (lf 46732801122309)) (node (lf 103916265447589) (lf 8265123229802647207990) (lf 103916265447589) (lf 103916265447589)) (node (lf 794715) (lf 134704671424600) (lf 794715) (lf 794715)) (lf 3211553)) (node (node (lf 846764701413228692) (lf 1026943867054456856) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 1008911876090396736) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 6051225691885624573972) (lf 135805726941351) (lf 135805726941351)) (lf 3244363)) (node (node (lf 15369347237) (lf 8412724189696705167388) (lf 15369347237) (lf 15369347237)) (node (lf 963883583378350274) (lf 1008926169741606996) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 131407411994799) (lf 7010528444612839030810) (lf 131407411994799) (lf 131407411994799)) (lf 125353654517784)))) (node (node (node (node (lf 548899) (lf 1026906486276390940) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 8043600165833586163756) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 1117024657037197396) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 909815091028377632) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 981894679258415176) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1116991671688134708) (lf 11745452199) (lf 11745452199)) (node (lf 14430134423) (lf 1103473178237517846) (lf 14430134423) (lf 14430134423)) (node (lf 17248821441) (lf 909834889216999492) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782210711) (lf 100061195714584) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 109956800512058) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223393) (lf 7231790286609372577804) (lf 6510223393) (lf 6510223393)) (lf 3522861)) (node (node (lf 1564831) (lf 8264952078723155656732) (lf 1564831) (lf 1564831)) (node (lf 9445602264933595480224) (lf 8855464081656258527296) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361844068073544) (lf 7010528441314304147476) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 1035922479140995116) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13557596300) (lf 9150666042126304673878) (lf 13557596300) (lf 13557596300)) (node (lf 2007269) (lf 7453340379872779288612) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 136347495596043) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769429) (lf 1103512761327796256) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260685) (lf 8781623067663315697738) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1008911876090232856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1008923970718318650) (lf 16711622837) (lf 16711622837)) (node (lf 15504007363) (lf 7010483400919983849484) (lf 15504007363) (lf 15504007363)) (lf 3359035)) (node (node (lf 1008894837821505680) (lf 864776895999770652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 8486466154184659615816) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071985919098699946) (lf 7453205264187376533526) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3424627))) (node (node (node (lf 1187973) (lf 1080962874132037643) (lf 1187973) (lf 1187973)) (node (lf 1351104630041640972) (lf 9150620983040286703660) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1958095) (lf 9150612004428334268512) (lf 1958095) (lf 1958095)) (node (lf 16577781975) (lf 972878685722574886) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1117018061242564708) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 8855337975369133785142) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570696) (lf 1103492970789290026) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277079)) (node (node (lf 18143888187405) (lf 131948912214040) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1117021358502264890) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 7969786150348663422988) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 8338730055520019054755) (lf 1053928081825890332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 9150611991234194735176) (lf 56630151012419) (lf 56630151012419)) (node (lf 13503521126143398363182) (lf 6493974574551758274586) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 94567328481304))) (node (node (node (lf 9887652990688889487364) (lf 5637619723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488437388) (lf 864790090139303988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1103472078054785036) (lf 14698569923) (lf 14698569923)) (node (lf 140753864851644) (lf 909820588586516522) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 810733704834072708) (lf 94561892663320) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002857885867424759956) (lf 8855419040162426601526) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794653) (lf 1103500669115629636) (lf 794653) (lf 794653)) (lf 3195173)) (node (node (lf 1302559) (lf 1117015860944044056) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 1080969471202066496) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846502) (lf 7969687075554907602964) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3244369)) (node (node (lf 125906229502117) (lf 9150593952646429409308) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575865442498) (lf 1080983764853276756) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911023) (lf 909828290133966874) (lf 16040911023) (lf 16040911023)) (lf 131950724382744)))) (node (node (node (node (lf 1335429) (lf 1116978477548142603) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 1008900880973905964) (lf 1515687) (lf 1515687)) (node (lf 13893198019) (lf 8855419057754612645974) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 828753601907441700) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 119852807913483) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8412697181293080428596) (lf 16040452263) (lf 16040452263)) (node (lf 9076770979996205891734) (lf 1103490770423824406) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 1071965575314260038) (lf 3227907) (lf 3227907))) (node (node (lf 117659959279767) (lf 1035927976698888216) (lf 117659959279767) (lf 117659959279767)) (node (lf 9076653869361651925158) (lf 1026930672914726970) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 7969660049559096819724) (lf 17248821409) (lf 17248821409)) (lf 3309873)) (node (node (lf 53330676293657) (lf 9150395794262824747036) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 9150639008433912496192) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 882806691967041556) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441003))) (node (node (node (lf 1220741) (lf 819754097556504628) (lf 1220741) (lf 1220741)) (node (lf 783720904639398026) (lf 9150548925446248644652) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8781559996377811468324) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 1026940568519524363) (lf 1319057) (lf 1319057)) (node (lf 11879686289) (lf 900819985864540214) (lf 11879686289) (lf 11879686289)) (node (lf 66526426865689) (lf 1103489671851704356) (lf 66526426865689) (lf 66526426865689)) (lf 3211535)) (node (node (lf 120407060603027) (lf 963880277192015896) (lf 120407060603027) (lf 120407060603027)) (node (lf 32439015923739) (lf 1080983764853276730) (lf 32439015923739) (lf 32439015923739)) (node (lf 8634112179769926238370) (lf 7453223273088327909388) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522875)) (node (node (lf 1008911880453062800) (lf 900805693018800156) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11953940559313576148996) (lf 8412697192288196706376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906726061) (lf 7453232285785140805654) (lf 15906726061) (lf 15906726061)) (lf 3408249))) (node (node (node (lf 1138699) (lf 100064886734902) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 8043600170231632674868) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396716465226540187664) (lf 8855491120846208843872) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 206716307161176) (lf 909818389563260966) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 1117021358502264843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 1026920777310175286) (lf 12282388643) (lf 12282388643)) (node (lf 1117015867454570696) (lf 1103490772168654896) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3490073)) (node (node (lf 88521223397517) (lf 1035945568885194776) (lf 88521223397517) (lf 88521223397517)) (node (lf 11732412989545260630046) (lf 8043681241621995257920) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7449927719) (lf 909804095912099852) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 55528894275589) (lf 8265105201110486532124) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 8855491107652069310536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090831) (lf 6493992588950267789338) (lf 132507192090831) (lf 132507192090831)) (lf 9328607256))) (node (node (node (lf 10537279629) (lf 125351036928011) (lf 10537279629) (lf 10537279629)) (node (lf 4228259887) (lf 8855301945472603127860) (lf 4228259887) (lf 4228259887)) (node (lf 5973385237) (lf 134699570298892) (lf 5973385237) (lf 5973385237)) (node (lf 2023615) (lf 855785096081817648) (lf 2023615) (lf 2023615))) (node (node (lf 810733704834072708) (lf 981879282806915096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 8634085132875273601078) (lf 1499191) (lf 1499191)) (node (lf 15101255887) (lf 134704670638160) (lf 15101255887) (lf 15101255887)) (lf 3227943)) (node (node (lf 2080595991) (lf 1117018059967332376) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 8855401031261475225664) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870067985174806694) (lf 7010483405318030360596) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)) (node (node (lf 10846928735012479320070) (lf 8855473069064303984668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852103) (lf 1053965465221333076) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584210993) (lf 7453376403172240179226) (lf 7584210993) (lf 7584210993)) (lf 774704907143184412))))) (node (node (node (node (node (lf 548869) (lf 900805696709787676) (lf 548869) (lf 548869)) (node (lf 15503515811) (lf 810742496564248620) (lf 15503515811) (lf 15503515811)) (node (lf 5973286981) (lf 1080989262411497556) (lf 5973286981) (lf 5973286981)) (node (lf 140753663541484) (lf 7453250305681208459296) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 6346382602072256233604) (lf 136347495383051) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243495) (lf 8855337974269622157364) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 134702523645972) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105569) (lf 7453340386469849055280) (lf 2105569) (lf 2105569))) (node (node (lf 84022336846697872777953286) (lf 900818886352863256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512780695877238806) (lf 9150611981338590085174) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794263) (lf 5903624713299868942348) (lf 1794263) (lf 1794263)) (lf 3195179)) (node (node (lf 12819112095) (lf 1117024657037197336) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 9150566950839874437184) (lf 106115557105825) (lf 106115557105825)) (node (lf 7584145481) (lf 7453223277486374420500) (lf 7584145481) (lf 7584145481)) (lf 3277145))) (node (node (node (lf 1335443) (lf 94561892663307) (lf 1335443) (lf 1335443)) (node (lf 101166882275492) (lf 8265042159511796252716) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314768067) (lf 9150593984532266614870) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023635) (lf 7453250307880231714852) (lf 2023635) (lf 2023635))) (node (node (lf 927837191354318986) (lf 125353654517844) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106603545) (lf 1103472079396962336) (lf 48934106603545) (lf 48934106603545)) (node (lf 3482023) (lf 130854232637520) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233365) (lf 123151745237016) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115288719541) (lf 123151745450042) (lf 106115288719541) (lf 106115288719541)) (node (lf 7181492323) (lf 5903651734897633214476) (lf 7181492323) (lf 7181492323)) (lf 3473717)) (node (node (lf 106113677910173) (lf 8412535038512355262492) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 1026930672914825288) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962027) (lf 7969885233938512265236) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 98965375320116) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 8486511174787770613804) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8855473103149164445786) (lf 7449731147) (lf 7449731147)) (node (lf 2040055) (lf 828759099599880230) (lf 2040055) (lf 2040055))) (node (node (lf 1812111379) (lf 1117012562409111563) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 8043645207327418089526) (lf 12953460881) (lf 12953460881)) (node (lf 103972048106303450790821912) (lf 1103490771497566246) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3195157)) (node (node (lf 1286173) (lf 1117002666804314136) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1080987063388209210) (lf 12953559213) (lf 12953559213)) (node (lf 125909316706469) (lf 6494019602851450667020) (lf 125909316706469) (lf 125909316706469)) (lf 3350935)) (node (node (lf 11208532131) (lf 8855337961075482624028) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8412724213885960978504) (lf 15369543875) (lf 15369543875)) (node (lf 15906676909) (lf 7969786155846221561878) (lf 15906676909) (lf 15906676909)) (lf 3187075))) (node (node (node (lf 1155211) (lf 1026920777309929483) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 98961684119604) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 9150621013826612281444) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410180837560) (lf 855785095679164458) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 29138736029701) (lf 981870486713761816) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347856916) (lf 8043744286519220420662) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569883) (lf 134703463465030) (lf 14698569883) (lf 14698569883)) (lf 3277083)) (node (node (lf 103914654638221) (lf 1053962166686400536) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819292335) (lf 9150485886046581620800) (lf 12819292335) (lf 12819292335)) (node (lf 131407143526567) (lf 7010438369321756573716) (lf 131407143526567) (lf 131407143526567)) (lf 3342663)) (node (node (lf 15369281699) (lf 8486484144393913319452) (lf 15369281699) (lf 15369281699)) (node (lf 127007486189767) (lf 1035945568885194836) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175194287) (lf 7453232287984164061210) (lf 16175194287) (lf 16175194287)) (lf 119856096296984)))) (node (node (node (node (lf 548875) (lf 981870486713761803) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 9150395803058917769260) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 1117019159478976596) (lf 14564270279) (lf 14564270279)) (node (lf 140753663541424) (lf 7453376406470775062560) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 647199) (lf 1026926274868150283) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1035926877187506228) (lf 11879702695) (lf 11879702695)) (node (lf 14564384919) (lf 134700107169812) (lf 14564384919) (lf 14564384919)) (node (lf 17249018049) (lf 891817192172601406) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546408279781031942) (lf 1035926877187244056) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091751) (lf 9150666024534118629430) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761439) (lf 6493920523659648335884) (lf 1761439) (lf 1761439)) (lf 3375405)) (node (node (lf 1302683) (lf 7379508363183486566428) (lf 1302683) (lf 1302683)) (node (lf 7121298999747529801888) (lf 8855446067257749012544) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121000009) (lf 7969741118750436147220) (lf 8121000009) (lf 8121000009)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 1008900883859898412) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 981879282807242796) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15906463885) (lf 8855473100950141190230) (lf 15906463885) (lf 15906463885)) (node (lf 1728691) (lf 7969786163542802956324) (lf 1728691) (lf 1728691))) (node (node (lf 5435957261) (lf 131948912214023) (lf 5435957261) (lf 5435957261)) (node (lf 11216124835161333661712) (lf 9150593965840568942644) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106505241) (lf 1103492970118201376) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 909831583702794302) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 105558753935384) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 131948912214074) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 7453178237092054122508) (lf 15369789635) (lf 15369789635)) (lf 3424567)) (node (node (lf 123708011454621) (lf 85767544586268) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1117002666804412488) (lf 15235342531) (lf 15235342531)) (node (lf 1071986469458690218) (lf 6051225692985136201750) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3482023))) (node (node (node (lf 188423) (lf 1026919680415924276) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 8486529189186280128556) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 891813892429758502) (lf 2023655) (lf 2023655))) (node (node (lf 12013707411) (lf 1117015862219309152) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8265042165009354391606) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1103478677137915946) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 15944730714125) (lf 125351037141016) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 1117018059967332410) (lf 12684992669) (lf 12684992669)) (node (lf 1099004218327990436) (lf 7969759128750899150860) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522881)) (node (node (lf 11476983971) (lf 1008892084881096732) (lf 11476983971) (lf 11476983971)) (node (lf 15369543813) (lf 9150593976835685220424) (lf 15369543813) (lf 15369543813)) (node (lf 62129856897071) (lf 909809593470238742) (lf 62129856897071) (lf 62129856897071)) (lf 85763786211339))) (node (node (node (lf 1155085) (lf 1116992772475125814) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1053941275965210676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 8855491124144743727206) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 7453367404769078444074) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 1053928081825431576) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447573) (lf 8412697182392592056374) (lf 103916265447573) (lf 103916265447573)) (node (lf 745557) (lf 134706147819630) (lf 745557) (lf 745557)) (lf 3244321)) (node (node (lf 846764701413228684) (lf 1035951066443415576) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738356162593) (lf 1026926274868314176) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 6272586620770541846548) (lf 131407143297191) (lf 131407143297191)) (lf 3342667)) (node (node (lf 12148056197) (lf 8486511165991677591580) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177416278210) (lf 1026940568519524436) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16040943823) (lf 7453250302382673575962) (lf 16040943823) (lf 16040943823)) (lf 128649974185995)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685531148316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 8264961094718503436332) (lf 1368229) (lf 1368229)) (node (lf 12175256455500754599946) (lf 8265123247394833252438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 8781559994178788212768) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 1117002668079775816) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8043744285419708792884) (lf 12819226795) (lf 12819226795)) (node (lf 118211661586583) (lf 1103478675795738646) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 972885284000301124) (lf 3162371) (lf 3162371))) (node (node (lf 100066162565266) (lf 981884780365135896) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015642742935) (lf 963880277192015930) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287299617) (lf 7305577262904345001996) (lf 53332287299617) (lf 53332287299617)) (lf 3178801)) (node (node (lf 1318945) (lf 8412526031313100505116) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 9150611986836148224064) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361844068057160) (lf 7453250299084138692628) (lf 1621361844068057160) (lf 1621361844068057160)) (lf 3309929))) (node (node (node (lf 4630683653) (lf 1116987273641295883) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 1053936877918912556) (lf 129204361732267) (lf 129204361732267)) (node (lf 15839346828) (lf 8412724223781565628506) (lf 15839346828) (lf 15839346828)) (node (lf 2007221) (lf 7453376408669798318116) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 136348770959444) (lf 1187981) (lf 1187981)) (node (lf 12953460911) (lf 8855473082258443518004) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 1103475378200330276) (lf 53332287332377) (lf 53332287332377)) (lf 3293453)) (node (node (lf 85232590957989897410068490) (lf 1053947873035026456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711688377) (lf 1080981565829988410) (lf 16711688377) (lf 16711688377)) (node (lf 15504007331) (lf 7453205258689818394636) (lf 15504007331) (lf 15504007331)) (lf 3391803)) (node (node (lf 1008911880453079196) (lf 8043645193033766928412) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613893) (lf 8855401035659521736776) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 6272631657866327261206) (lf 16175177963) (lf 16175177963)) (lf 3539315))) (node (node (node (lf 1646725) (lf 1080962875944468532) (lf 1646725) (lf 1646725)) (node (lf 1351106279510409228) (lf 9150666019036560490540) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62128917192783) (lf 8634112177562782056544) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 1071957877524906022) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1053968765970890854) (lf 14161207443) (lf 14161207443)) (node (lf 12282405043) (lf 9150485880549023481910) (lf 12282405043) (lf 12282405043)) (node (lf 123159866687688) (lf 1103500667370799146) (lf 123159866687688) (lf 123159866687688)) (lf 3293463)) (node (node (lf 2214830101) (lf 136347495596056) (lf 2214830101) (lf 2214830101)) (node (lf 96111964126363120197550110) (lf 1117024657037197370) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913024071) (lf 855785093665898508) (lf 6913024071) (lf 6913024071)) (lf 3227973)) (node (node (lf 1351717) (lf 1080949679992766492) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 7453205266386399789082) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98965375057944))) (node (node (node (lf 9887652997286160605194) (lf 9328820282) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1433647) (lf 8043645206227906461748) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1103475376589717516) (lf 14698569875) (lf 14698569875)) (node (lf 2105583) (lf 7969903260431649685546) (lf 2105583) (lf 2105583))) (node (node (lf 85771907383428) (lf 864785690750451736) (lf 85771907383428) (lf 85771907383428)) (node (lf 9002839869819446395028) (lf 9150566945342316298294) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 696349) (lf 134703462613062) (lf 696349) (lf 696349)) (lf 3227941)) (node (node (lf 2214846491) (lf 1035953265466703896) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421881) (lf 1116998268757901376) (lf 106115691421881) (lf 106115691421881)) (node (lf 1071983720075411622) (lf 6051252713483388846100) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260753)) (node (node (lf 125906229436549) (lf 8486529180390187106332) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1117012562409111636) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 972878684917268506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 136347495104523)))) (node (node (node (node (lf 1597573) (lf 1116978478823964700) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 864785692092792876) (lf 12416589989) (lf 12416589989)) (node (lf 15772278987) (lf 9150566962934502342742) (lf 15772278987) (lf 15772278987)) (node (lf 2007267) (lf 7453232293481722200100) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 119856096297044) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 8486484157588052852788) (lf 16040583343) (lf 16040583343)) (node (lf 1777753) (lf 134700241387542) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 111063023091786) (lf 3260675) (lf 3260675))) (node (node (lf 963870386419851410) (lf 1080963973643681816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653869361651925142) (lf 1035937872303685690) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589619360) (lf 8781316788803793485836) (lf 140752589619360) (lf 140752589619360)) (lf 3326257)) (node (node (lf 87045020344130017658339344) (lf 7379517370382741323804) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 9150666030031676768320) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 891813891221798932) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457387))) (node (node (node (lf 1351813) (lf 98965375107124) (lf 1351813) (lf 1351813)) (node (lf 8633859947400709554314) (lf 8265123224305089069100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 9150593986731289870426) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 6494019617145101828134) (lf 8121147447) (lf 8121147447))) (node (node (lf 1450129) (lf 1026940571136852058) (lf 1450129) (lf 1450129)) (node (lf 16174686381) (lf 100061195747382) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769417) (lf 1103490771363348516) (lf 66526963769417) (lf 66526963769417)) (lf 3244303)) (node (node (lf 711654513434574986) (lf 981894675969933336) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 1117012562409111610) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (lf 3211583)) (node (node (lf 1335331) (lf 7896107269240841109532) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 8486484168583169130568) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175177957) (lf 6494019608349008805910) (lf 16175177957) (lf 16175177957)) (lf 3424633))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8264961099116549947444) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298454544) (lf 9150639026026098540640) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1153058410315284696) (lf 828759099868315690) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1220629) (lf 1117021359777448042) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1035927976699134006) (lf 12282388627) (lf 12282388627)) (node (lf 136354476007624) (lf 1103500667773452336) (lf 136354476007624) (lf 136354476007624)) (lf 3522841)) (node (node (lf 86322065875085) (lf 1080981565829988376) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372719) (lf 8265042170506912530496) (lf 106115691372719) (lf 106115691372719)) (node (lf 6912794663) (lf 8781559983183671934988) (lf 6912794663) (lf 6912794663)) (lf 3211591)) (node (node (lf 10773132750418740527108) (lf 8412679153700431380508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113812943986883) (lf 9150666034429723279432) (lf 113812943986883) (lf 113812943986883)) (node (lf 132507192090799) (lf 828752501724708890) (lf 132507192090799) (lf 132507192090799)) (lf 105557411430407))) (node (node (node (lf 11611021453) (lf 125353654517818) (lf 11611021453) (lf 11611021453)) (node (lf 7449485359) (lf 900818887158333492) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1103472078591655956) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958079) (lf 909828291610361904) (lf 1958079) (lf 1958079))) (node (node (lf 98966516703364) (lf 1008900880973791256) (lf 98966516703364) (lf 98966516703364)) (node (lf 34638307581975) (lf 8855446061760190873654) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843415) (lf 134706147213392) (lf 1843415) (lf 1843415)) (lf 3260711)) (node (node (lf 4228112411) (lf 1080990361923141656) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 8265123235300205346880) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145509) (lf 7453205263087864905748) (lf 7584145509) (lf 7584145509)) (lf 3473749)) (node (node (lf 10847144907794593103878) (lf 9150620974244193681436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416071) (lf 1080987063388209236) (lf 5436416071) (lf 5436416071)) (node (lf 62129856716849) (lf 909811792493494298) (lf 62129856716849) (lf 62129856716849)) (lf 810733704162213916))))))
set_option maxRecDepth 524288 in
private def p28790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbc7e14d699ad202dc7b58247055218046e74fa782fe014417f8fa69ef3379c7bc8e5d816a39727bccdbd019205fc721833b00c609f47bc814702661b9c3d3870b046a070c70f82231ca13de605b827d1ed63de412387070f921c6415490038c023972800c1891da73b4c1a381b29ef3018c03382350466070c1238f791c3d35a6030814702c604cc0638d689fff062428d81b48e7f1c1c3e4873f06b93ff628d81b69ff708d438487b90dfa3d1a7d1c2351f461b9a7dfc7890d6e01d23a2c7890e890e5e143805102fe3efc1cb8f469f5b3eb43804741850e05fc19d8f4706ba0e5e37e87b90e810e3e1cb866d071d3fe67288ff785fe372a3b7c7470edd1b863e386e09f0f1ee43e486f70dfa1c640f081ff0d7715fc1544699816201947c385170d321aea7fac55f0f953fce0c280a69fe30e8c1e84f579eae08d2763c06b1d8d3fbe5788af50afe2bba7f6c54318c93fae02881fe9fd3088c13646c18d8202427c3c43f1f0d3f9e300845c9fcb133402d4fbb80a23eea7f1c05105fe1c727f0cf6d00e93f7e0e081fc9fbb0adc0534fdb8572029a365c7a70d953f6617f8f469f8b02447e286ba9faf051c0d94fd580ce01b421b46ef8dde06927e3c3a11f8d1c7638e80909fa70a047a34fd18ebe1dae3e4876a858b0b140534fcf8a26116a7b0c0911ec20422214c06d08513f363b8845a9f9305fc0308fc89f9717fc22e4fc981920bfc7c446c58d8a02427e3c59b08353f163e3877108b93f0e12482a69f831aec0484f4b85920e523e5cf4b03fd1ece3e587b30c353efe19d83569f7b0dbc156471d8e3a08023a1c7a70e853d060488f4103493eee064817d00c60cec17f81331f4e1b4c3724fb98f121c327dbc193091e04627d8c17f00c23ec27dac7b90ead3ece0658f908ecf1d1c3b34fb186ae04cc7d7c7451f5b1e243744f6d9eda024235ec6bd01213d6619d80911eb204ca76bc0911dae116a7d5c09108be3b5e76b86ba9f530a4c3034fa78192041a117c33b045d3e96031822e8e6f1f2c39b46ef8da61bba7d1c7a70e153e863bd87470d713e7e03889538e1a1e2435b426180ce02ec1308f788f7f1efc3a648ef91de038c07489d491df254c07588ee8f7f1f043df4f9d8d8602423bec7cb0ef93e6e09082e69e0b0b4c17347058e0a3c141534f759eea3d1a797c3710e6b3cbc39a421384260c727ccc78305c93e5e0d783949f2b0b4c17247ad81721eb27c9c0b71ed53e460c88311022d3e3e1be80bd03653e161698f849f1b08c47abc0911eae1c1a7c5c7b90df93e2602780911ec2043a7c3c0b501213e161728f2506813e0e3e687349f030e9421d4f7f80be093c03a4f7d8e0e3d8c1544f7b807a3bf2358c7c90d613d0e7a182a89ef301140434f7780c601440e28f671eeb08c437d8f738f921c1a38ec71d0df93dc60d783989edf01447b34f6d8d761f1c3574f6b80ce00ec04346a38ece024435186c48d7f1afc04847618f721d827b4c7010f121d927b3c1c503fd3d9603882a70d623d8e3e487188da71ee43694f618da61c763dc86be8d431a8438e47ad80ce058c3d646cf8f8e1b3a7afc7a70dcd3d760be81069eb71f1c37c46e38f921b8a3aec7c70eb93d663718f578f921af234cc6991eab1bac0d04f53833e02447a0cf410dd5050e03481429ea3032c08b4f4f8daa1e9c37f46c78dda1f243634ec185a63b043dd87cd0f613d260358f489de701b47794f4d8d421c027a5c70101221a843614f49852e09020a2c06902893d1e0e281fc828b034c0a24f45854e3d0e04887171e831f1c35d47ad8086021a353c6a70f593cfe2778a229e7b07c47094f2b80d20512399c6850bc21a02355c6ab0e653c967958734948b3c945224f3b80fa10ea78fcf1f0e693ce61698f378cba0b9c3c1c7bd0e471f2c39146ad8f061ab43dd865c9e6b0d3433a4f338c661a2c3304f31839a00b2797c6ad0e913cb60ce83728e571d24392c7cd0e551a9639283730d4a1d32795c7cd0e413ca616882e69e4f04141824f2589e628ca3dac7b50c353c8e32386809e43036c36ec0d90c611aa635486dc9e3f1f343dd4f1d8c66197a78dc7cd0f053c663e087248a7b009c014853c9e2f19142558f15820a122a789c61f1d913c4614b823c9e1f0a5411f4f0d8b7610942194f0b8d06198212ec1c904ba08f2784c49b0926037276cc4410c023b6270cc06d08960eac2144e138c6e0cc41a282f29c23384470983ff1c31384620484011c21199e34686669e0f0aa437c8f058f8e1c5a781c6891e030d1c33a4eff8132028c0da4efd817a016a000c0070006000422083fd090e0f5c0848efb8ec63be63d386d49def027c01641cd839607343184ef588960fb2779c44d08513bc605e818503653bbe30386111ddb0a4c775c455014d3ba60c485109db3001c00083ff07ae3b6422e4ee78d1e199a772c0bd030a06d20dec0bd0822016a0dbc1bd012a06da771c4d30ccd3b8631986470cc53b7e05081b89dbb0e1c06082cc9db7116c76cc75d1daf1f1c3b84ed58c6e07c42a94ed3831206cc0da8ed18d2a19d2767c63f09861972766c34f0ce93b2e3108ec9869219d2763c29904813b160e7823c8f171f2c3c54ec38b9219d2760c5250c353afe31e84b10cb93af675e8bff094a309275ec4a9096a2fa275dc63f0cb93ae616a8355067d3ade0e782950421) (q (ReplayFast.packedGroup 6 0x1d5237ac7c90de9186e3db861a8d3f1ec430d40178d3e005a34ec69d002d1a6e34d80168d2f1a5c00b4fd3867605fc14183569f1f01447e94f5d8192013c7ae4f67809203d2788c1771ecd3c3e0c38f8e9e1701ac7874ef580d63c42773c6331e15199e319866684bb01ac12e4ec58c663b9a2a6c6350a990bde31b82f685f318dc17c424580d6091211ec06b047908fe035823e848301ac1204dbd80d63b12121c06b0485021e03380868a9718d42a545538c6a154a2a7c6350a9d154631a855085eb18dc17a42fb8c6e0bea179c63705e5198631986608ccb18cc33246638c66198a0a0c069028104fe034813e98d30eac77a41bd808206f2178c03b02c60bc239fc6870ce907fe39f81ff18d23962382c705046131a60c98c69022e047406a8e6d1d0e3dd413d8f771e1236f27bacf751d213f662e286749f0f032c07d4f6b830a3d427b3c061018e05240994ed18a7200b2646c25514df1c9c389c7af0e2523be2db87578d2218421c5c38b0cea171419881f885e302e4033808703660bc42e4834704d91bf605c806706763d8c0a38087036a06cc2e48695068e19d431b861f191a16cc4778a6e85e302e40338087036a06cc2e482671da107fe39f81ff1be20bc472443d5830a045a178ce63050e01840e2833b046a1c243dc86fd00a23d9c2af8e890326126c08e41ff8e7e09f43ab82f11bde0f54703836f03fe39a46348d4d1b2e00bc7038def029602c40308f65049e33561118e2683ff381c1b78def02fe09f473481ff18d3032c7ef41ff8076088c71381c1016e016c70380b11bde018466a8d97018e00d40ff82471ed605b43368349069a0ce432f88f58326047232fc4d10cbd0f560bf806104fa02f40c2811d022e006c06180d50196016c1ea8d4d1cd2365c01780ad017a33541118e270382093c0ff836d036623d41a682f887ab3b0c0b38185022e006c06580d5023a39a405e805b19aa088c71382f911ea0e2c33a8e750c0216ec21885c10b8a39bc2a18c6883ff01441538f450e361ee434e86f70dfa005c0f081ff07aa150c738840d1cdd23d60dd83390d1a133432fc64b0cbd1c1e02887091f0e1c1a178c27d00c6071447a8fd905e234bc6eb824b04621c1c3e487191f450bc60e2827d05e2356470580ad0496052c3864ffb849635627fac0c301963d8c7f4cfe90296052468c4fe99a6e053c6bf42f1838a0bc41258249044634f2178c27d00c60cec11a87070f921c6438487b90dee3e8c69b80ad0e1a053c178803d1afd1c36031833b046a1c343c486b71ec6000c0384fa384fa3e8a178c1471a6e053c6bf80cb01ea0b8c1788e010062077a7eccfd91f3f37d40e2806304fa088c6f082491f3e08c27ecc1c500c609f419d82351fb23d8c0618fdf8326045a7ecc0b7028e3dac1238f9e9f7f382c0a48da09f4702c41b782a69f3f1c1c3e487191f3e02d40588e149f3f09f415382a906de35ce3008e1491eb0714031827d017a061408b80c301963e7c47a8d2f1ae602b4125802f04621c1c38687c90f121c6435b82a700e20db47eb48f5838a018c13e833b1ec608d40a387071de21f2438c88f51ab2053c6d048f586da088c1c2833104d623d4501c24b049234f247ac2a711ea280c05680e31a313e7e0c28117018604740e2827d1d86051c7b1827d1bea088c6f082491eee157c24d8dfc9ec7018c0bf833b1f4604ca761c0bd1de23b947b58695068e17247f483908eaf09f47218de702fe0cec3ab8e051cef0dbc058833b04fa394403182231c3e070c12487050469396e7b187068eaf018c0c28117004e006c06180d5019636343ab8d45015a092c017814f1f3e08ca3abc0bd00b633243738ef11dca3dac34a83471d851b9e1fb80631992051c0b381330dca1b9c3dc87a70eae1c2c11a8233002a00140e182471c3e088c17a81f90a7e0f241de8e5a8e7f1cfc72c8e871cda39dc6fc4f758492088c71a4e7780c235a26e2ce3504463a426b4ce911ad202d47574dbd8abe3ab26b4c1c504f6088c71a824904621c1c3e48eaf0e321804154473f9ad237c47248e631b8a01840bf833b050e071417f873f046935a613e80910daa35a46f78dc11a9a018417f87011b67389c1118e688e0302b402881c1049e00c40fe8fbf0e0135a613e8063038a35a46d98d25067608d438487070f721f2437b86fd0e32372c12580ad038a01441118db900623d9c154857f03c135a617f81c500c6014413e8d691a5e092c7ba4d6985fe0714031805104fa0cec7fd46d584fa390c6f38dbd1a8a018c0bf833b019202b412582330e0e1c343e487890e321ba409981470296381405e82a706da06240d9409184fa02dc01d8f7900a235a46f78dc100c205fc17f86d500b6024470380b1024a39a473b8223081e389c73a8e71038211047fa40919cd2024437cc0b51ce91b0e2e484328123032403080511e8e1c0437c87890f8e1b0c36b86e90e2e0244087843d090a3f640a38163026a365c27081231cee146c7744fd9816e3dac12382a90c0239d236ac2ff1f4e1b543d386ff04fa39a47a3c05104463f7c7134d6984fa35a46d982ff038a018c0288f470dfa1ee4384823104923f0e6f082231be935a60e2806300a209f419d82350e121c1c38687b90f921e2437e87190dd235a405a8fd91b9d35a619d817f00a209f47a38ff905fe35a41118db51b72) (ReplayFast.packedGroup 6 0x145c4b941cd838a09e43848f8b1ede02c411181cd1eba09242ae867f1c79073613c80510162018c0bb8f730d7a1c2c3788db30292068422b81cc9ae707147ad8d3783fa0bf41b54cc98322332247bc48511df15541fa47c984de3e52380c6370c660ce2137c69f0e4107366d48e051c71054e0ff8279012207341378d37049602b40a9426f91ee09ba37cc54303c107360ff81cd0df202d470a46e78abe1b9c7b746f99c1607141118e01049235cc7ae41cd83fe073405a809111de1be237fc55f1d311be605a86f9049238e237cc0b9030e02d403387ab054b157c2ae8eb10e0a3aca0e6c1cd0549125618887c886331c1c11841cd812207fc37f82231afe091c01d80b90f5a088c02d82791dc600ec05c87ad008a088c02d818719d21c0418c831505ea1be401381cd092a0462771c1c500c63a7c736cda11b9605f40918ea1081e3a642af8e1f88821f0237fc227038a09e47878e6d02c608c470f8f5c854b1bfc15288f69cbb157c480c39d07b123de05680b51ab90a9637f80b51c2a02d4152824911de38e2152c091016a0a94477c2231d3d19e667486750aba19e475142a5830e02a4113837d1e1e23dc0dd8167054a397448088ef1205397613685bd0b86260a47bc37d1e1e24dc47b81670b7a09b237fc1ff04f2024437f826f1a6e092c0a9c1531e8d09be0c3826f04463fec6bfc1c5195f39747ae426f817a0714137836d0366051c0e28a031eba09e44bccdf91a8a18046ae4705853e114c053426f80c63354382824b1a7909ae137867304d51bfe0ff80910dfe35fc65789791f2605a47a38249120216ec33a86790b6125e60e282470f563d747718d6902d209b42de85c70afe25e26b4c5c904da0d2c6b44d7f838a018c0c380b90f5a058c123870506da06ca37fc1ff0dfe35fa7aec2791efa08c26bfcd7f1c0a3d1e7008ee38446382a702c1c504f2092470282309db3018c1b68705048e3e4c133c34902d9011602280b904ce3b0e0b380869cb316ec33a4e05838a09e470246ff9cb202440ff82471f26059c73686fe8f9b18444c146ff8172061c6748e5d0f9a1bfa743cf8f1e9e3d7273bc29f014d39b601d80b90492061c0e2827906fa088c0dd805b0a260fdc71c860108c21dd47c581fd1ede0bf42ae8e3d053e0daa72cc1ff038a09e41188f730e320aa472c8e5d8c023a7a72cc1c504f23dcc38c82a90446387e6d98df91c0b00d43834df98c0238e26d9c6011b513636355861a9ad3010c07f4d458062070c038895304613356031824903861c12664c48f0239054e01881c304623ee435b815284d309a43e685bb12020a8c49b47cd8b8216ec4c147c989fe04720ffc1ff1ca11c0601d80b9030e0f5402d802701aa0bd437c82690dff19d41c1868703751be60fc83238b8a0f2421942338dee1c220ffc2790446387c12481c3200608c47b987191cba0aa2048c1ff046602446f88e631d0e0714141833b05fa0c8a178c14f0dfd024604882330df20bc47368e691a9a381c1b78def0296335413d80ad0062093c3e446f983fe08cc1788def0122353437c82fd0e011f2e36a811882a7054c038470d809203ea380cdb3015a09ec01881c1049e07f437d8f5b0d621c5c03882a7028e0db477846f986360bf4030827b04461c0471346d58cb20c72186c51b0375024611981ff05fa1b54048823303fe0bf437c8e071cda39a46f7817706de0c3237cc6f91f3e37e237fc0c70f711be60e2827b1f1e1bec7b9823504620cec7ba4091846607fc17e80910dab3a1c6f88e6305060cec0e28323846a1c247c581fc86370c6c3148322812300ec05b823303fe0bf413d82f11bde39b4048818500b60fdc37c86d506da39a40dd8f470a261c0c3bd8e750dfb180423046e79ed20f6236ace6902fe0c3613d8f470dfe1d0c1ad42f1846609ec0ff82fd038a3e3c37d8f73046a08c412482f106763f0a178c0631ad108ce0ff82fd1bce39647218e4906760a0c1788d45049608cc38587431fa60db41b78e051ca235140568e430496379c36a82231de2387c0a381c30e190bc66f38e5902fe390c141833b1c9233240ff80b71ef239dc01d8e05030a3b0c178805b1b1a031c37e81bf0dce0c34728470584f21c12386c2830e191f2602f8f648f8f017c7f047c180a21f2a38ec0510e391ee61418f628e8301443a0422f80c608ba3dbc27d1f791ed60328fc68f630a1c7e447af816a3b623d5c2811eed1ea63198ee28267018409941fd80a207f203ac05f00e901e602f80788463018c118413580c204d209bc061026d0f6602983d880e3017c038441980ca10621ebc05307ad0f7602983dc87b7014c1ed420380a2080a100c0510401043e027810e8213013c084410b809e042a086c04f0219041e0278106882f019420b407380be01ca03bc05f00ed08d603182348837019420d423380c608ca32fc6330cbd1e9e3e087b48e5f1f04397478d8f821e3234ec7b90d391e563dc87948def1ee437b46c98f721b223d1c7c71f811a5e3e386968ed31f1c3d147518f8e1da23a7c7510e9d1cf63a8873c8e531d4439447158ea21c5236fc7510dbd1e7e3d7879e8f271ebc3c9478f8f5e1e3a34fc7cd0d3d1e6e3e6879a8e8f1d1c3d547998e8e1e623bdc7470ef51d6e3a3875a8f131e243d447978f121e5a3c3c7a70f0d1bc63d386f08d371f2434d47558f92))) (q (q (ReplayFast.packedGroup 6 0x1dc6eb8281038a0cec3dc8fbb046a030c3848f8b1b5208947c78f6f05fa1bfc24d811a9b5308946e54d5d9d2207143dc80c71b41349603b8d451aba34946d48de7844a35626d4cdc1028e0a040e2806300a23e4c12382311ee61af46d48dd7844a3a426d4c067087a029c0e28281028e3e4c12382310e123e2c6d44dcf850208947198e950a8600e41194da983263e3c1128ff69b2f0aec7c94d259aba051c6a28281038a018c02880771b2e356c19d817f046a1c247b986d30d7a3e9c21e8d25030a1f740534d97850207147c9824704621c2436982bb1de208947488fa71b9535766a2807705260a040e280511b52365c6ae4da9828e36a26e0c17f02ee38326d9c6d31f4d36ae05081b29b530ac47c94d9780c6356c6af833b02fe110c7ab4d8786da0e247e982fd1ed63fe26bfc19506d535a634286749aa70cec0bf81329a9b0dfc0c381b29a8b01e47284d3d8b8219d266ac1950df108ce0e1823104660782664c03b04423e4c1318caf81ee03fc06782f2940714cc2d949798a2e116a49bc39d07ad17762ee80a680f3089403bc07900ee39fa38dc55507dd19e608c802907d90c6617e8f8e83ff01cc35886ec80ef01e403b8e68839b3fac00a83d882a709ec2ae85fd0ba1024629685b280ef01e46fa81ff038a09ec048824b04623ee435b80ad02a6052c03b409180f237d403c80911ab1067e33c8f6e8123019c0a98177016207fc13d8079012202dc01d819f00b60734134c26900c601446e581910196045c17e8f8f1e9a3e7421e80a7053e3a8c2218e9e84d3071403181251d42103c37f8e991c3e3a7a0cfc26900f207fc0cf815284d302dc03c81cc833f02dc13440798122067c18c8e491cc601e46a98e49050237c4704814b01561c1c1118e2c8e0f09346a240799cc607141408d5304463c3c7168147006209341188fb90d6e01e218cc19f03fe1c6c18c80b11bde071413d8d2f049608c41118de100621c1a35dc2d3067d0c6605883191a9a052c11186bb0062389a3e6cf951e4a0cfa35dc27b0446389c0e0824f0d750c660e280b104f6088c5018f5d0632052c4bc43199aba0c6469e471b83fe09ec0cf80910e3637bc6978dd7049602b41118f0f1bc2051c6a2471b83fe067c04881531a9a1c6c70347ad87a2171421b471b815a09ec1118f0f1c4e051c0e0824f00621aee03886b30d6e1bdc7c586a103c21aec7f541ff83fe390a382c2e50e461a763a58370892b145c0d0446f86fa02e40c384950375116613d855d0bfa3c1c7f5419f8122067c7248e8b00ce02dc34e8df100c2398c14081c508b238240bb80b30f820654237469d832a1a7222cc0b70076016c1fb8e630502019c0c3837d0376144c2378f6f0e061dec34e84590bf63a3437cc29f1dd51a7621e8443014e0a7c746446f8aba157c74687051d11067e048819f1c8611bc73a45598f463d52237c0b51bde018413d8051007602dc033805b04460fdc71386010df2091c043846f1c0e05dc7e28195087a110c053829f1cf111be0a381c10c0202d46f7806104f601440c3837d03761eb428984951b2e11846e080c7006a1dd43b9877902fa1a747c586e30d4204cc0fe8feb026a0ab416a86430ab211bc75c861b8e7a186a37cc1c104f60aa438d86f71f163fac2af8e71081a39bc01c86f8833f067c6f38dff038a02d41118de1063318046b44269838a00ec02d81970632091c113808702d2019c3e684330cd60e6413447cd87860f2419e80fb004e07e219ec0f103ca00b218cc0b1195d0a9623f80ee839b00ec02d8153016205dc0cb81ff038a014413c8063039a3e743e08fb90462091c043816d0ce610cc20686fe839b00ec02d806702a6024449b81cd024e3a7c7508441081e3a620e6c1530122019c49b8149007607fc0e280b1032e3b640bb81cd048e021c0b682270ce619b43e641cd816209e41188f5d0e161bc474f84570341067e05b809103fe054c0e68fb3008605dc02d822319aa067c1fb806701620714028827900c60c641528f9d0f463ee43b88231049238e46fc845c863302c413c86fb0e063d6c7b9877b0e2e08c41248e390c0211840ce82ac854b02c413c8f6f054a110418c8db91c6e04942078e3a863307141248f5d0c020a920cfc1470446016c058831907ee019c0bb81c500a20cf40cf4319838a09e400180c91b72092418c419f816209e40318f9d0f463ee437587710462067c12482a308ba38e219ec1c504f210f46648231049238e4221833d1c7933260588177038a09e4384870b0da63e2c7af86f11ede04d40d084e11992103c152844108ae38dc6b4c2491eb90a960ca82a499ab35a47c94cc9832a144c21e80a7053e332422185171d6933266e78109090a144249bc43d1b52110c6d5833d832a39da0e6c0b7038a09e40e6833d0462091c12480b1032e00ec76c805b1f26088c6c3816d0242049c1a68db91c760c440c8811d09a20ce219ec1c504f21c247c581fd05fa0d4c111833d1b0e04840938db9199238ea19ec2790e123e2c7b781c503fa190c3858f5f0dee02c40bb805100c6092466a8f5d033236cc06381211e2200d409a833d03c21a74182852308de36320e6c1c504f207341188249048e35fa3e6c34d1c0a24dc15187cc9c0b16cc296853b03f135fe0cb803b00b63e4c1118e3902da1804339866d086618442088e3b0a3e) (ReplayFast.packedGroup 6 0x3c647824d4d8a5a16b26a2c1af072534de298802c91970f2421d48c18f7a1972454c6351fb11c1e298852f00590b1638388cb115213ec46042b5856a0b122f3c5e7014d1efe3df83729a5f06b40d480a699d30a8c12948a989de22a238ac71504a9332616983428e13019403185a08e0f13cc45445d385760e422d0c5250b4111be02887650ec23d3435f800d1fd50ebe03380b9014d0e5e339843286bb0e8c20583ec86af0cec1ae43199f0210a2186c6b10ebd0bc629985ac84cf09f41b78f9d0e8a0d5a132c5c9087108c62fd855b0ba1024606c813e81173b1433381b880f316e4048407780ee01e46fc4089830a0dfc0dd407980f237c41184079846201dc03c80890ba634bc0578dfe811308c405480771a8a01e4178818706fe06ec18c808880f301e46fa8079046201dc04482670152022c0c2837f04ca06ea133c23100f2022c03b80790112099c0a38d5e84cf365c7784089846201dc04480b3075d0226044807708de08c40548d4500ee0894133837f030e0c32133c0a9011600ec02d840f04cd02261188d45011201dc383839708df0894705439781520894178837f030e06cc0b1808a85e308841788f7b02c60e5c2374707844a3a846d081231b951bfe042816e8c3714ec76846058aca15ac3184319819613fc08c42658522019c2808dd684630994118426989360462133c281038a1bfc7488f6f0676186c37d423180ee08946fa80771a8a0894110831900ee02246a280bf04ce08940338231007a016c1408e0b02ee09a2118c267046202fc01e805b044a08846e08709017e07140288e911d3e33a4383870b081a110c6e78ea3048e1812384cdc1046202fc01e805b044a071402883930cd610cc20687079d223a7c74c84410e150c661408d591c1638cc0a5870684cf02fc18c82250e1233240b5829100ce00ec02d8267050207140318e9f1c1639b40bb8dd7032210f469b4709844202fc140822519920a446a68fe90e1135366648281038a014470581771b5133267df8d5c84cb09946a2828100ee08847bd8cc91bc2174c6978031049a08cc3d585430abe37ec2068dfc999301dc11282211a8a0a04178814702c61c266ac87071c650e5e1408db285e33dec112822101820bc41cb8d4d08dd0e5e14081c506760e5c11a836d0e123bc47c58dee88df0a046ad8e350062093411987ab0a86157c755840d1d590e5e2378ff9072d0bc61128cc884cb01dc1128df500ee02246a2822505e209940b88673086d099603b80891a8a0894178814701820a04033803b00b63b8c0c28d5f05220dfc1328dd69abf35746a242f18182357c6a682f09abf0304140803b1b2e016c7788ee2875f089474f43ad875e0eb43184caf80c60a0c7ac4743869a0bca385c06305060cec7ab461b9ee608d22e9c03d044a08841188163195d0e1e17f8fa71e9e07f2131c61b067d022603b80891bf1077e7fc8e90833f0e341c38674811301dc18c81df1a8a01dc3858089044a022e6ac80af1d3d02260458089033e1d0a118c26302d23e4a0cfc163033d022e7038225011635640558e0a8117089414881c501160224054837f030e361c778822102e20d3c76e836b0bf20bf47c786fb0e063dcc3a382310ba638246af824d1c7938262ed85e50fe2375a6c3cd871b95381e054874306fe061c1488067014e099628081ba833f08940e28f93048e099413182310e123e2c0cf470b8e16077c6f8c0770e87089470580b31d3d1c2e3a180771a8a077c38580891b66356c0578eae9b67071419d82350e123e2c6f88f8f05fa3daa385c0df02c61c2a3a1cd4500ee077c044874300f23572178ce91038a0bc23a1c2251f7e08940a387431b663bc41b68d9708de356a6d9c1c51ab23e4c12382310e123a446d98dca9c0b0b5c1794e01881e016a0efc1df00ee37e61128e689bcf11441fa4dd78322029a178c2f11ab1181614982cd0b82181433a4d738b7616ca3dcc72b06e111be0e2839705fa35647b582f185e236820efcd4500ee077c18c80bf0f7211ba692c6cf1ea91ee63dc8281044a35cc6924dc58a5a152a6b9c14b1c151ee6140837f044a1ee477881471a4b1c1c1108e328f73061c1bf82811fae1c1c6c387b888df11bc6b9846f1a4a379a6dcc5b71b6b176c2d84d2583220a4403380a7087a0a0469281770df2114470b8e151c1e15847b787030e8e17ec2e84d2583220a4403380a7087a0a040e2806300a2349435f8d371f160de47c782fd1ea205b26b9cde71b6a08940338d730522382c0ca828100c60144053843d1a6e0db47a94db59ae60a4414081c500a2051c6d4c1951a4935ce0bb817d1b6911be6d48de7030e0dfc0dd851305220a0401d846f00b60fdc6b987711b7134de14081c500c6014435f8f8b1a6d36e61488067014e10f422d8e9e9b5336a46c3c18706fe0a441b582fd1d0d349603180671f26029c123843d1f19077e03b80bf00ee077c18cc2251be9077e6a280771a4a0c640ef82810e0e08841128e328f7308846dc41df80de0a040e2814702963fa4706803d067608d438486d30dee3e9c6da8ff5044203d470082e3006209340ef43198e860a043838dc50502071419d87b9046a030c3848f8b1be20c641ea4743828e053c385cdd70502071419d82350e121c2c7c587431be23bc41c48d871b4137c61128def9ff23e3a692cd251a8a)) (q (ReplayFast.packedGroup 6 0xd4c3404829868a0bca412c24f1a912066323866090271924330480b80ee191c3eac68f0cc1198e267866286ef1f541bb80771032202c27b88a109e213ec44f481180da019c412480b9026204440548258b7610da408c4ef09f62042411c5b71b6920661c588a10fd212f41a4865b00ce008400c806902e203ec31b8819119a16ec1c24819914201ac1158e6b09b2141c27788ba901b16fc33a48058d123f621bbc37700da01a427984ed0fca227c767850709d61eec44d84631e363c5a3fec2c90c211f760f8854c8fab20b43ea84f70ff91f561c584f3105d01de19b8e2d00ee1f7475088250662208c3ea82d50c7e20b4400c4bd01d23cda3ffc5c11fa91fc63e2865c8fcf1e3c39347dd80ee0cdc716806700d620a43c188850b160aec43f87d983da09aa3c1c34700ce01ac1618e9e81eb019c034817080ef0cdc716807701ea21721c5c34900ce01a46db43858d1219d207ac33101ea0dee40284f710ed03d641f82d10fba019c03483491d1206bc43d8ecf0f7a1c8c6b182e680ef0cdc7168ea300ee0d2474481af01ea21941bbc4f310c503d619883491d120e241be81af01ea019c035837706f608741c2824f1a460bfc6a043859b7e0bfc71f437b80ce01ac730824f1a950dde19883491d120e241be81af01ea01ac1bb821d1acd0dde1238019004607e431a834907163a2207ac24700da019c00c806b004608ac1bb833b1aa203d469d43778456091c036801900d6008c6968ddd01eb07e403c886910a61fc44668f950f063b3a03bc331066e38b47518021003203d403b838906fa0ddc1bd8385108e35c21c2c021003203d4033833b108e344c1258d9a86f70e141be83890042006407a824700ce01ac011837b107a1f640718c831a1a3644127838b1b050dee010801901ea019c035806906f6351c4238d0d049e35846ca8d8305fe08546c4437b9a5636c46f48ded05fe093c6f182151bb50dde033806b00d220043ff82d506ee0dec1a18d2b1bd21ce412787d19e323e521bdc24700da00640358023045634b440c8ddd00f207e21bbc7d10136024c0da806d00d613fc40684b1020a0dec115833b103201e41bb437b812601ac7ff8dc286ef1ffc1238067003201ac01181f9102a076c69d8e2480ef008400c833101ea0cdc7168ea300da01ac034837710021ffc3e8863f05aa0dec3f3822b0676206403c881503b63e5439087290e4a1f1418283031d9e04140fd8813101a01dc27c84e310211f9e3e887ff0042006407a809300d6211c6bc8d651e0a049408287291b3220343e28fe51d9e204a1bdc06d00d601a41bd8079103208ac6d88d6f0242374a1bdc7ff048e0064011806903f220540ed8d6d1ba204846d743778042006419880f5048e3a8c036806700d6008c0348d3304560ddc6b88dd51a42349c09087f10fae01e40fc87ed03b634a21bbc3310042006407a8d330456019c19d81311a6a0dec1bb88ad0fce212a456ce2b09ee22b23f3c1310042006407a8d330456091c036806700d6008c46187e700f2038c0fc88bf03b635dc0a58d089bab092c12681551baa087c6e84d7180ce01a4682824b049a35c410f8d6c9a8f019c0358d47029e36426a8c24d04923542715c06d00d601a4275862b0b6a1a2433f83949a5b019c034824d049234b269dcd3b049638aa70dc22b1a6701ac7488d330296053c6bc4d339d22019c0358d0d029234ca461c8c3103136de0d7816e9acf38946db82ff1c35358e06f81709ac33ab46b0837d1acd211e6b188470fae03ac3f2484781ca038c4234d638fa21ffc074880a9ac33584681814b1ac53ab66b2833b1ac13aae3228f269c5b38b440f84f7116d38b61a480670042006403483311c593776033806b00d234a46ed824b1bb93a8e04d8021022d35f61a58d7c9d43172473fc34700ce01ac73f4e9f8b8609c274cc22b0686167c74ac79f0e753a46033806b00d234ac6e981551add230e09888c29b6b01b40358db49cff0aec1384d7d83d609ca355c63f0d5534d673f8d7d029e34d2746c7370e591aae182865d0d561f126aec6371ab93a2e31b8f349d13019c034816e8cc7192c3314e878bb6183273fc1490296344a69cc14f1a7139e60e881d30c6139de0648e0a831b063409f4e75818239c60c380a69cdf0304736c189014d0fce22983f284b30a3412c8e69839208f2731c03f00b538ee71d8c1297b3163c2c58bd897a716142c4858117a5396e2778c4c9c9313bc6224bbd89de2ef2721c18709fe06ea71ec5250a8938ee2778c4a8f7f1efc75d4e098c963822184c0b91a350c0618086130611254e125807112a63e9271cc56f042138de1d184349c6b3d7c719c6b500e538b607d81709c13133c7044e278b8a152a152c0370549387e0358297014d385e2dd85ae9c2b03140648d049c1f03647954e0d812e0daa705c04f1ec138263468f1c854f09e41538e5b1f49381e224855b07b137fe2468dfd88a20fca6e7c44b1b9d37ee16b834d05e937e60c6829706d51d3678c874c9beb02140b94df1866e3b126f7c68f0ce903fe066813e81f303fc00d80f89bc318cc3458d3c84bb0a6412e4dcf87560fba6e5c68b0ce9185e17486170a8937062df86109b673c74312854c9b531ca41724da18cb20c7a6cbc34503e20bea6c3c0c103123bba6afc6910a3d35761a286749ab710942754d598e72) (ReplayFast.packedGroup 6 0x40127d9cfb316d540b65fb84ed180140ae5f784ed17f140a62778b86a04f119460f49e389ee278a61dc4ef09e630ea4f1c4ef09e6278a812c2d10f662302811c4f309de30fa810c4ef09e62a6a80fc61d0c3e15ca80ec7970ec9269627989a4a0370b44321869ea0330b2c308501789ea300269bc5530a9a0f3c69b47e785920e42175c7e705d5405627a8a8a9f533ea430850138cae0c82808c52b0cae3f82807c4f3172140362798c5e91c703a447149f589e627d2805c1db1f333e6475d49b989e626e23c5c65d0f7a1e2c3918e3d09020baa804c4f31329401e3459002a00b065c1ba4fdb85963f6a801c64d065e19827fdcff714753fe610d85769fef076c7fac2d105c9183e1d8860e9fd31a2c3034fe5894a12d461042c3858618427f0c20d0af13f2615f8fc89fb3113c3064fd78caa15ca7e8c04108253f260f6826c9f8f119c2328c189f330b447cc4f9f812e02647cf4f6b868e3daa2bdc57b0cb93f0e2c5858f138d3f06195831a9f7f0d1c6f74fbd86aa1efa7ddc737199304bc6644fb98052007c07d4fb389da2db27d5c6330d1a19d27c0cf81155d0ece1d984289f4f193c2be4fa583a607242a64f9f848a00ac2144f97896a12e45e54f91879221a27c6c18b01a605027c0c4ed15493d6615d8f589eff3c64175457b8af61ef27bec4730c611d363a683749ef302d47e24f7789de30da6e5c6331b9537be3198dee9eeb02840dd4f6f99923c947ca4f6b857609d27b4c3c90aa1366e6cd8eba9ecb060c0534f63879e10ea7b0c589189d3d760f685529eb707b42a64f5983da09d27abc097012a0914013813e9eab033407e4f53896612d42508bb89e9f12a44a44f47857a09d26a8c4b5096e244a001c27d00050cf60f7833c995f05fc657470b82fe1c2a475c39f11d534ee6a88d3a86af0a0c1ab4231889208c21c3c287070d1be603386f8811303040444f3580623dfa6eac0511ba90976339825c97b316045ec4f27815e01ca73ac2911ce93c8e2e086108f6f02c43db47b5888a1ed2758c43f1d61374e0178dd29e23061408c449181a6124271cc29d1c71365e1988d968f531a343d44ed98d123b626a6c5b91a9900160c7800483eb0d2c0fa46638d1a198a787c6831e4536f614a8dbc9e1701840318cc89e0f115414c80a69def1144246835c9dcf0d4c43f4ee383b6095238ac6611e3a15d42b98451091a0d7410a854e8e131c240ed87150f4121364268ee189f63b72426c84d09e6211276ec84909de211276cc36100213b4600d802907a13b0e05c8ec29c8718b42bc4dd98a5a16e42a64d3986fa390a101c1c5040534c62c5858516952f6e6988d391bb1252e4a584f111c92f562c685870b22319a4a1c9470b0a250a5e9c57f0b1a162c5ed4bd197aa2f4c5e8400581b6001237cc0b70df13b3e7a7810c9d6b070414381fc81ff063c07f4eb38a6e00b2758c39f082d3abe0e78f0a9d5b00e4202854307793a860698f909d3f16ec29c84230b593a463008faa9cef011c04344ab894e12ac2588c009c7f007c1f649538ac2254a71ac6b30dee0782716c4db09fe137a715c6fb1fd537d627481409a6305540a48d309bdb1a1c28f4de985460dd26f1c1670ce937767958ddb89d210da356c63d0d5a12226e9c1551ba5375603181c50d35374e05580729ba317042a64dc38abe09ec058846f07ba003c00a8d209b7f0bf438e4db78efa120a6dac22b1d7136c63c0872905d536be31e865c9b5307143e0471985023dba37ac6f50e31366e3de87231e51366634f87ba9b2b1d8c3b08ef90d7e002c0844d898a5615326bcc62b0c4a12722bdc72305d515de2bd86250aed35de274842d02d535c621285ac9adf1724042843a9adb07046904d679fa2105a6b2c3a1082d358e0be8e769ac30cbc6914d498b7e152a186c30d00e52066347833710311f56326832d0fa9351e2e386748e0b0b443824d418c8e1a0c78e4d359c6a04d2696c33501f534ae1a78df49a531c8c1734d278a5615e2691c6471dcd348613d87c099071cac1b944918316124408c4a038382254e1448fea923700ec05b805a91d710fc20b83bb0edb3ed43b646e99dee0fba273c45307dd08be29985b4826717ac29985728023194c340400589ce3caa001c33b049600140998003002223aa002c6e91ebe3ee435a822f000a01c2475c27912a5233e05c815d010d183e1d9863084070a04101460b8c1619ac30748c389fe230a466c16f02e6033479548c38c7a230c27d8c1c918718f42778be891770c6421b48ad8f361c82450c8a1115a23ac07489d0915b038c075894e914324344cb80e51519227e08c8021014d226e48e858112351dfe32c86308c2f0ee430b84830c2a18642a287e705cd185e3bf87810f1e1ca430b487f8ce619ac7cb487b866e1f5212ec52d00f209742d64877884a10e2434c52b0a9521962e685270b3909c61a785c9010a09c21e6c3c5079a00b2431c06d00d6280a42ece411ca2166c72b48538c921f523c8cda90f21212e78c82e4907f20f41bb41f580ce01ac2e381f504e520f6033806b057607ac135437b83d60bea1bbc377107a21ec1c5837a907b13cc43b480b9e36122a1bbc80b06ee01dc34a8ee109a6207e0368067004a00643d6843486ef202c1bb881f09f6232240fc38b09e2207a405c377101620be46784f3116d1cce3278732905b)))) (q (q (q (ReplayFast.packedGroup 6 0x152c81983cca2270d2c33a48c18c7a2302888c1b12089443e169910d81c63cda2f3c5e50bcd442e1498e6ea08b0d941b180a68fbb14ac3ee4f9785be0b7429590a5079a411486c4bfd9f2e2eac25f8bfca213011c025816aa20f019c0368438a20b01a403684ea9af3044c6bc510382260c822f1c31f042a0c9215cc2b90bc6182a880c6270c52037287fc5bf079e41a2878c657041a3e42001c0ad000514c63168625063d075629881e7040a07522b6c56d0c613e961a481af02e52d9e32b857895af2b5c5b341e98a6207a42a64f759f4a091272fc0971ee938be0b9816f019a1c32711c04b01f503c61a6817302de03c4711425184560942714c8ad0b3d389612483709c4701a40164d5589e62932412ce5f104a388a6a5cd3b1cc2352c1278e249a9f01b48784d3f8cda1822510ca211cca35541268e2e94432884124824f1a9d288669f824b1c5111c686c84708eff287c2798a2088e311c43bf50fd851a0a4c2d750fb851a08f287cc22b067d43de0c581189e4f00cc79350f58392090a879c18b01a6045a878c3a50059439e8738b1b09722c9a873c4b521cd002e084800b0f4543be0628108a1db0a5c122505586420c747d8c19102312b5e82a84bf15ad1a9635282e49f5f0a0c19d8fb086af031c6a98faf06ad43ae22883ee827304e40b6818501b91f2e3e5831aa157139c3055027a156409c5fb4ad795962b3c25a8ad6a1d3195c86c8630a01f403c5bb479b8f36167a873c4bf1629439619090e381ae18c27bec6591ef943862a6862d0a5e14c417c90df81e200b286eca27096a288a86dc2d905b600b286cc2dd05be00b282ed05d219724ec2618ba4a0bb12f425a8940a0a3432c05c44c1a0ba41442608c00a0b7196423982df0c61415e042843696cf416c57244b3a0ae2d9c5bb84b31721415e82b84b9096a2d7a09dc13b09d5435e2778b3e81a3033c0688630a1ab026405181baa1a70b7c18e50cb831205b27adc52d0b7a3d6a385c1c50e152d6e54a84f3155d24c60f68272925b2d6c49684bb094624c25adcb6916b212bc497492d925a129c5ad4bb9896225524a3d0cb128e12ec2538bb8a1a330544c384a7186942ce8598436a19f13bc5e14949897213144a44a2d804242d247dca2d094a12f447d4a2d945a12c447c50cda19a12e42528bb0a19b2f842568ba2a1972fac4ab84af175d251e4a384a312c10f2e1e58434947b28ec51e84a712093f7e7ef849ca19316042c58ab6a18f147c2808d2ea18b0e8c1f850c38a4a1672860ce63044d31c62c18c70a17f119c2328c1c952313bc54850bd820a3732853c4ef15450bce85382f2a177119478a50b988ce11945bc50b789de2a9285ac01901f603d230bc0e90c2d42ce2268318a1631924857c68d09a63c72856c4d31a8142ae233846917d542a6261894e9f63031c7d84eb38caa18c429bc5351d65081e29b820685d7076c1754bf189e62fc23fec5c10ff91f9e34987e68f231e4471e426f83b60b44137506385a2418a853c1e503de00b2852c657041a14d41f18578a147170421d50a198aa13cc604509f9f42116a84ec6850bc2181a812c15f08691e2e2c5895488f718fc81242eb8f1611ec23e82eaa1370b2c3054785897a12944ac448b85a21494232826e85cf0b9c3c2848a98af214c62b5099987a13bc5ff4a3f947e13bc518426f8c8a09bc7fa4dc78546371a84bc4f31809425616880e905cd214e19b8852a127105421a466589a219921bac2a306e9424627684f3145d418e0ed906293e314942cf425583b627c412a508f988613bc603505f89e6417a846ce19086942262799088a08f13cc823508b89e62a42844c4ed17dd421e2268510a10b03a40ed8616a1070cd4691508182da05bc02180fa97e72fcc5fe44c189822eba38ac52b0e2941fe22a8510a0fb035c08d507b8c9e1a0283cc1f10a9d07de07981f705f141de1e6854aa0eb0cbc33250738bca181a835c65520d5081e1038578a0e30fa47eb506f8cae41aa836c5bf1b1141ae1f4857886eb06741ba40179ebe005a834c1f30aa5417682e9050a0cf12d425c84bd1281419625f8bfaa0c73234172502d89de13cc5765023a04640b2830c3c90a953d8e2e280811ec5417e2768ba2a0bb12dc25d8bcea0b72c042598ad6a0b30b4431f8302a0af2db425f8b58a0ab2b6c25c8acea0a713cc2778b7ea0a325d44a384b312ad413e2b08d2095172a2c81084ed1511411e2768bf49ea7413c7a9904712ae12ac5f5504fa0a64144827505397c630042568ba4a0a3129425c8bb295174084545504f979e128c613504d92d613bc4ab504b8a4e17342cf4a858b222a12824ca830b222ab2823c4c3095212fc49e4e898126026c0dd8e88817305b40b880b9037541160f9854ea08719ac340504181de1b1c0d04d698c6a16fc6b4503f842a198281ec657041a14ac2ba4f918af215d422983ec9eff17147c849f19efe1c424eac9f109e613d44ea49f197fa13dc4f8503ba0762fce27984ed17e540ee61d8bfc8f0b1c8c3c250398546076c38250378b96182254dc6570a6e18c2107c62b0c4e083a4cad037132a13c454d503789da13d44c9503585a23cda107c20f0af940ce29881e70a990bae1758e3ca063081c29b81d4a05f13c454447fd8d261ff25f6cad909da2b6a4e7cbed09da13c44e74bed97da13d44e650058542) (ReplayFast.packedGroup 6 0x2eb208acc09182a16345d7407b893e467c31a86330c6e15cc07a820500f604540e38fd6822b18d431991b680f746cc24f857301ea081430e862100f6045455791ad07ca028c8a383e1037e062430e86230c6618dc24d818f032a0c942828339193233146718ca502460e1a282c6710cd23d2a1f0c49f01ea46b41f2861d0c42028c8a383e101be188c24d818f01ba015c01643e5a32a029a08ac0f5093e361c751811509fa34ba08ac6690a3d01ee24f857301ea081406f86230cd2188428283e5022a084403d811301ba063c05391ad1d462abc697851e840b127c31a8205097a158c6c3884712ee1cc62c2897a8ac712f425a8d510b0225b2102c49f0c6a46c46c381cf0b0242a45fc41cf97f6130c4a84115840a0f4c0fd86350cd218cc3378637022a2a546048ae5181e255c16885230afe190c0918307182a1cc43c985630b96181a08ac0f5093e18d4319863708fe3f5c08a8d87038f46d455a857f157504560e381cf040a2abc20686710c6619bc6688cbd022a0b241368cdb0492293208ac6330c6e0ce4672407b8a0a0f941f080f5093e15cc06f86230ce219a4108802d00f6029c08a818f031206540b68da11d4608647914d51896a12f44b7407b81ea037c31a8671235a3a8c03d81731a5e2abc8d88847097a12d44b64aaf8c6a18cc8db86330c6e46d46a88aae9d4718d431986371142211c8d588f3133b2764074899c908f46c42c585811d45141628280f581be19c431b80f5108d1416310861d093e12740c9857300b2029c27e8505232a3e048d89159237312d425e89729f0318d431986371f0246d48dbcc09182a15fc60751b58c6a18cc7eb80e9130e15fc4be4ea3897a25fa2b9c61f0c3a18841f485730af21274106829d032611547518664a36719a43378fa8a2b318d431985850b1645628d8c635236216142c58c02a36318d48d7cc070b0230328d6c6690cde40628d5c6330c6e46ac2bf8c1501d62aea8d5c6330c6e303c0758ab8a33f18cc8cf847d17d5467e23e86350cde2f942c5858117d242745f34d878cd219bc6afc7571b0e357a4adc4bd12b54656334866f01323bba7f4c0e9130d3f5e3198637130203a455c49718cae0c924acc2d304560d0a49ac5bd0a6616ba48cc5b70bb63fa2245c5330bd216ba238c47112da1fa44b9919f1fae122c3f4897308e225b4319868320060cd448c890b126a25644a684650cea082c4b8852504de13dc47f834f11d1082e42986832006193c29985e9232a1a041058d7e89cb123463443b18762139421451a981a200b28d3c20d234b17a4299864f0ae9468e344834706c2174a8d0c0ff09d5122e2458fd79fae348c4ba448b8fd225cc238896d233e11c44b687e912e619ac2e488ff0b7625c48d0890b126a25640ed90031232122c4a651a19fae0cd44ba519f8b1625d2416c5cb10593f5e238896d0fd2162c4b949638a6625061f485e91fad24d62c5858d12ea197c4a049278bd215ca3f4c5c1213911c629585c50a9625346c481d7079e0f1c7bf911712e618d48cd81f111fe242c23889750d06214c801893512320a8c493870488e31fa48338f9909de24644b1847121e146762f48ed8924f0d54493519b83da171c2a65199817a06d238ac6830e29442e22a910aa32f0ce411351958c9e17a42ba51938862378a8c8c67302dd463e2c589f6a31b0f241108552a08303140bc90408edb0e7c20c876d0779462e2218fcaa31317142a95187865238128c2ce8f0abe392a8c1cc311302129c6075181850e08028bfc421076945f613d917b8abe11ba8bcc17b01661b128bbc4550bed45d614c8244a2e73ae41aa8f2e9aeb34746ba814b1b0145c646a883903b6216a71ac031049e38d479a516f819204228b6c34902dd45ae73c823ca2d31dec22d434185aa0d0209fc18f027d459e35087b6854f070c12482a68ddf05e43778106a2cb0484688516384f20ab28b0c04100b6104428f50758eb61ae2326c64d20e926ee4f788ed033a26ea8afc0bd030a06ea24ac0b3092902e605c818502d943de06990f6a2bb00f407d515b817a06ea8accc4f180612d4633515788960eac1fa51558aba280c38187990b2511be23783d9001e454e00a87c092f30ff44bc512f8b7244ba715c04f00a20c1a6eacdd51c5545463398610a29f032c08d514d81d234a28a5c46508f615047cc5149887e11728a3c49d0326199602c80a68c97192c33242b985720daa1f5c53507d615e251eca3d11fe12d447c4a4d9476293425b8904947b130c25e8a3091f723ec51e51458b7637ba8a0c3452281450e239849ca2830c9c702404d809a353a89fcb89227b13cc5b7513b833e06ca89cc183027d3f2e05a8fcaa26f02d4154845d226b1dec38f5133888a0e841eb5131818e05dc09a41d3848208f40e985aca25f14b42d7512ba2561d2a896cfb5077944ae39b82d30681155e2ab869ea25314b42dc9060a24f0b4c34f51258d0a0042891c2d506aa0c0a7acce7904893cc61a38f5893c704847984265810a09920fbc34d03ed273e4f189cea2431a2c79146f9832a1be279ac0ad1e6921de2dd887683d3171c0f4511f81963c42133c17b04cd36560278d948e2b192438a4f3182f243ba6b1c0611ac51d3601f8f3085831d3478242b385820acc053511d807a016a88dc64f0bea1a0288cc20b0ae9445e2df909ca22b)) (q (ReplayFast.packedGroup 6 0x3c40fa81030ffe3a8c41a85850fda1f762e287dc8fdb019c034816b102e235c70d8830804b03c401246e98ffe040c41e87ff01e2040c0338069004a05ac42787f50b16205437487ec8feb019c034802502d61fd4374881a906b019c034816b103620d4699484f820622cc2c588a68dd3009432d806700d212f437484fb0a0e1362412cebb1e3e3ae2403c06700d635f2374cbdb1ae9189e3ff82e301e2040c31385910b0a213c37480670042006403488248dd3201c27b86e91125201e4038f7f102d213e08186270b160b8c07880670042006403480fb114e05ac27b88148c4f03c417180670042006403480fb116605ac27b881a81e303c43ff88910ffe03c4081858b0b22213c31388c4909f1ba48c688949087040c42b858b0b22161442788431efe2142462c103118a162c45f48df8b8a1cfa41ec83d0b16224646284ef116520f645f862789de229a078c0f10136024c27d81b481e313ec034806d09d618bc313809b0042141c08c809303760d2485a883d06ee0c9c1b0831e804b019c01280210032008c07b80f101f520be34284d08dd301b403383c9086913462e0860682072244417810300320094011802111be1ba404f83f509a2350246fc8910c92214c46f8ca50cc2224404988df0032026c42981bb00ce01a40b580211a5932963368e8891bf237c04f802502060fb444889318a0e273a46fc10307d2027c036806711be3502470c24d0496361246fc35d08692246081809f004a224470483ed21620fd246cc5c91d99224627d919491130ca4691422f80da01ac117479b84a208ac3cd870e90df08ac8b94839868e0dda412c0fb02d51f66234901a83bf17147ea410383be040c801866b1fa9040e08188910fb23a8c46f8839104a2224115886f0b7e225e3428610904b040c44887d910723a8c46f88890456019c035821d104921be43788d902063a8c46f809f013a01ac2fb88e10b9a225c739489190de077c0818ea3013e027403588910faa0b2415d88df11b222242fb88e1107208ac2e68e730436225e2af8e449123088408181df112221bc44b85bf0a9a18ac8829194912f224446c809d01260b3447085c703da161c2a983c9112d224604e809300ce01ac80190070cd619b449882cc90df077c808810283bf040c0ef886f0a5622448cd8376912314ac04e809b06d6466c04e80930e660b32437c1df0206019c03588910b8e3cc48cd81ed044a1894139866d0cc221ba448c221044a02740498377059a16fc2a686251e6621be04e809b06d6008c108886f1122222446c83552309236e316854e83bf077c08187d9235523562e2854c83bf077c08147838b8a36220efc78303bd216e111854c8f0717143c147f9843a15e23c1c68301260064691822300b636cc208855283bf3a8c46f886f013a01ac011878311221f6441c81df0422085c83688e1054622241aa822b1cc1077e3c1886f03be2364295864f0af11f66033806b0fb11e0e03b9146820702740118dd522e22354437810311b208442bf88e10ff21e0c65281df9122077c033806b230a088c6a5478391c2027404d836b0f0646aa3fcd17111aa040c46c857f11c202740118211013621bc16482251122077c1b5918483bf0d5444441038136008408b91710ff221bc03680670aaa467c42d82a10442086c11281df228e2244444835522e63a3c6e48d571c9638c41d0810311b5216e8b888d5233e1ccc47085550136008408b886f00da019c03580691a76091c135888903ae088c10b81eb05aa077c8a3885b11220b941aa87271d1e37cc7338e4b0f1e138c6b38e3d0f5534ee437806700d620e4444837711220d541518e611cfa088c69d519f813602748cf836b235b0aec1bb519fa33e019c035821704d646ae04e809b06ee0daa6a5c26b1a9620e2721c6291c8545c6049806d00ce00646a0805b082210d27f4cd090a863452710c6931ab937566b091ab1baa23843998fe911b1209610b88249bab46ac6b0888911aa194c033806b0afe23644938dd511be08941118329065609ac8b88891107208ac1518e20a35735847f488d9041a467e33f8576a32b232427788b6a31b13bc4494d67874211141fd8d6707b145663b39178a28f1a241bb85d3868e174a6eac20d0af218b418e4077865601da46dc281038a00c46ea4835906a236c1158884924f193c29989269fd323542bf87ff11c134de2e28d369fc317148c68f229faf373c21b49b3805600a417049af9fae26cc27989ae9faf13d427b8b26827f00a423a813f09d53e065b684f5136927d64fa89d89e9713d427989d0936326c427884ef135d26c64d88edb89ee2c92751c06b00da01e2136c34b03d609b2737c41521853686319863715763fa460a4d879de610ca652c78306ed2ace30f861d07d23f82558c6690cde1842557c58112fd211e8648ab10b0a2aca3c9c4e91dd1042e062810a8ae7113422a85ac8ac70afc79145058882116a1c3c75d0ea50c362208edb2265071e057830d226504560c090ee80f701ec0e38387022a417223ec4f7138904568cf807b01ea045424f86690cde3ea428f861109fa39ba1c3c63509720e1a0e3c1c708021024203863519e633dc1f2c0411fe10f8631a8ff0838f18cc23e8bae822b071c23e86350c6604520e3c63508fa071c2c78591180d0e1e262858f129d071e31a8ba70b16) (ReplayFast.packedGroup 6 0x35d268ac40f1a2a15546ff4d1584f607047f586fb0eaa114c2468ef707da34541cd8eac831b36541eb417582ea0eac71b417588a21bd468390eb07da1214246849b1a3a340c0ba8d0b0ade347c012818d1a36358e2218d62831b00e413b827f0319358e0bc804f1cba145c2fd84090016117a0bace151a36114437a8d07007200940ba827704f606366ba8d0e82eb43ac2aa845107da121424d8d0302f205d46898e5d147a358c686818d1a09385668d86f51a0e11441f6849b1a0605e424290eb0aaa110c68f81750ddf19fc689417585fe3b3c8c0403980720fdc68d809500b601042028d148073346c0ba843f1a3200e468b86ef1a3a24de20784e48ddf13746858d1b032a344c0c98d0305fe0624683818f1c2a397428b81251cce1bba0bace611a36397449b81751c61399e1b78d4a82eb13746858d1b1cba399c0ba82871fc539ce0928d1c9ccf01840c78d049cbb02cc70649378aaa00e468b8d1b0dea341c72e840f1a3a145c49b8d1b09ba342c02881751dae137468582871cc306546894e5d8072345c05183ef1b9e38da49bc0651a32143c8ab4039807238c2086c3f9126d00e668d844109ba342c0288175007234740c48d07016606540c78d131a0a0a1c17f80610d7e1d847c5810d07ee104472e8d14821b137468580951cc6399a01cc4dd021a00e4683410d9a360ff422080b30a2e04348b486d8821b049426e8d0b021a06547304e679d6a3422730c2ff1a25391668c85a9048938c60c98d029c3702c4706c6f51a0d0ab613f82ac861f0c3c6894df38db21d9c1ed4da99a1e331e10c8d10855b17f41564bdb88a60fd208fc191023d227e0608ff28e8310fc1cf84188463086c1188d0e8deb00e426ec21d1a2100e601c84dd1a39078630091488073346c6f98bdb1a16009405e889f1a2e114c6d48d0d0072029c7f981870306340c6898d0505fe1d0201ccbdb1a160a4c68780b50c02054c0e282811a2a34247f480390492331c37a81e097b72f6c6f9c1bd1a3a010405e805b081a346c44f8d1697b7342c68f8d1511022f6c68e840702a637ca5edcd1f110234546858bdb1be6101468d4bdb817a398c2078d1b17b6345a6f9cd091fd245526ead01d0b2937261cf8eac9b53114c05e806b053239b26c2c33b026d359e2ff8f788553018c2b78d1700a602a404c8095012e024c05e8d751a36341c68784410c0209e41248f4305521c7c3bd8d67108634726bec0d521c51b762218d1a831b06542288e1f031a02fc68744999a220854684418d800a11440ca8e1f18e6063468c8c6909d23e7c24c8f2b0b561b720c6cd7d000a11440ca8e1f01520a5c0278c7300ca10fc362876f031a347477b848d1a2a0fb41cf841900561a662cc8244831b02a4027843f00ca1b04378806b024a145c34c81a5028e0db40c68f571bf2006c014853321d135f60278dcf21d637fc68c80291a3a063409281470d311dc60a98d0880171dd43b886d3001535d605f80a68dcf05ec13e87a289bb02f40de81890a3634548ad84dd1a2e346c1ce844107f200945ed8455014e09dc14c829d1a1a1b9c68544dd881e37fc246885309b9359e0ba817902ee340c682848f01a604626abcfb71a3934e60c981189a43157c6904d2d8886347a526ca4d07b12f6e44f8d1d037a34541ce8d1f046217ec687822117b5227e01280bd1aae003c00a83a11a32359c69c844f113e157c685829d1cd9227e05e8d2d08820f6c24284871a06061487b889f22163354682829d1a1e344c0bf8d0b016a34826abcd571acf347c1188d4a9aaf02f469684411a720f641eb855f090a121c6858d03053a061422a889e9a73009405e87651e9a115469c4d4b9a1e08946884d3b816a180422f4d398312029c13b8299053a343468581c51a67157c7f54d2d87fa0fe468e81bd1a29331e12482a8994b0c4c6884bdb8ab634547f483fb1c0e293680e8592861f0c3c6884a3d80c636a2473c01512a5235e2208d1a918b13a470c4747837e07148768d0c88b317f42ae827b112a018c0068d0d08b23fac14b82470e0609043a385990ba1225613d80510f823d0c0df81c5048e3bd4686415384463442047c08f1a3608c468b88950756112c2fe84290b3211740a988b38f121de244acd1b0462345c2ae808f02ea09ec2748d0502fa340c24d811d05fa080444a8702914f103402d42318ab60ffc220823107b21d84453423187fe110411888a78eea3f2a118c0150bfe09fc05a88a70552091c2ad83ff08823e2c7f58d0b042e34241248d0d1d5e166411887690ee23f2a453c3ff08821c7c44ac77b1f950f560c8811d091e100468e437d82ea225468383d501a60474682817f1a260df47068d38912b05dc0bd8d051d42344a448c67f1a3d22164a98d16910317ec68d44c18982417483384c5097e2532439c4bd09862fe242bc4ef11cd214651e8a4c909f0e74703410d82f2121c08648438882145c1fe845e907b45242cd87730ed6106207ec04b01f920d641a855d0abe33ea41acccd0ab6331a418c193031e03721f0cfa108b9011e02383e09037382c6ca801307ad205e47689d301d2266240acd5d069203e23fad05f17491fb65d484ef177d1ba62778627a0be2eea081c04b1f0d009601286e90ffe040c44285910b0a21cc7bf8880804b00943ff8627108507d611580f1854645ca012c0250dd2))) (q (q (ReplayFast.packedGroup 6 0x1dac3a28485090e343468e8455048a16642d48d190742106c27085110a360d6c1b78d06826f386c1338d1f09ba342c0478d0302fa041c68b8289018600a4052829f0532344c68682ff067607f40878137088a138468c85f10851099e18781071a2e112426e8d0b011e340c0be806104ce0df46874267811e340c26e8d0b1a22041c68b844902fa0a24030804f1f3a3d342b0821f14063422101c10711ad043e0838d17011e340c030817d01860a247c484871a3a013c7ce87450d7a1b8c6a9833b1fa6051c133836d1ffa341a083c107011e340c15482a70406043c0478d030dea341c0bc8d1b1cba15546398d11044a088c6878d091ada11640308d1f1a0a15ac2b28f208553344c17f82a789ba342a087c43d020e023c6818d1b087e110c68c8d1f021e342c17f86ee8407346c014845107ea123468e83ef090a023c681828901861bd41018d0702f2358c0848d1f0db236543bd8dff1a1d041e2288029020e0fb40478d03091a34740bac6f502ea0494683410f811e009c63984431a3e38e42b782df118a0ec406e4107820e1b643bd86f5081e341c68d8d1d1bfe343c0878d951a59041e0478d03020e08d60bc8e0c820f023c68180c3020e080e37a840f1ce6341a087c08f1a06013c14480c30052080c1478291051a342c6898d0d0302018c087830f0d7d080e01080391ae9043e3698f8b021e23dc10141fd8dca3e2c0e282ff03f9023e01482a71a3e0f5404786c11a2d023e04782a71a3e0a7468582991a1a07141448d33011e0a9c68f829d1a1601440698d05053e344c14c8d0d067607141498d0f1c360aa405280610512030c01486fb1f163dcc37186bf046a04dc222859906110f5604782a71a3e0a7468582991a1a07141498d0f1c360a7c68980a501a6341406b80d5051231cc2aa86051a2e169c7d68fea854f023c1538d0f051a0a3c6868d0b07aa1bec22385550e31111e1ea86fb011e0a9c687828f1a160a3468681c5110a023c06980d5014a00a478483f487ab034c682808f054e343c1488d13051a343419d828f1a16071415480a50512030c0148f730dc608d409b85990b360c2627084291a310a9e0698d05011e0c24685829b1a260a54686833b1a261bd4683836f1c360a9c24c437d9c3615846b6877086131b740288e1b0552034c682806105123e7435083091a261bd468385fd0f6d0c2670d84588553034c68281771c19023e014802100720aa4685837d014e02a42b48d1f088e34641ea8d170bae341c44f8d0f0612126c1f683f7011d0c26010803906fa029c2eb8d07061215a468f889f1a1e17fc22180a909c6344c1548d0b01a63414030846f1129175e2b48d1f0dba034c682817708de15a468f802100720df405380a90552342c02880610512009c2eb446f8ad2347c154855d1a150f562b48d1f004200e41be80a70152138c68982a91a16034c68282890ac2112437a8d0702ee0f52223c5691a3e008401c837d014e02a41548d0b00a2034c68280610512009c223846f1a2e158437a8d0702ee175e7ce8a3d0f12343434c85d688df15a468f844706fa138c68982a91a16035c06a8289005231cc23783f50aaa193c3188533110217543d28f8b0e8e3faa237c0d301aa3c221eac0610e3a11bc17e83d48ad3138c377437d86fa114468b437d8552342c187837d1a1a15a42d2c4551a3d15a60e2801b12a6158438187670b4a0e842268d1886fb138c68985691a220c441be4569887a0aa4685805101a63414030828900363e7435f8f4d0ec2115468f85690896345c2b088e70b4b10f404c83d90adb0fdc02d456981a634141548d0b004e091468c843d00c20a2402886c50ede16642288d1707421062271c56908aa16947af8569061e034c68282a91a16035c06a802718e6138c2aa86051a2e169c2b68d0c8b4f05fc14480c30052071419d8a3d0e3204dc22286fb09c234647b984290b3208d22b6c2450b4e15b2271c5a51ebe15a418780d31a0a05fc1548d0b018600a40138a9b09c634645ed82451de634342708d8489c700a42b4830f01a634140bf82a91a16035406b8a9b0b4a3d7c06180270cf60914686833b09c604da33dc05118e6166433d86310b4e1c2a5edc0510b3216a4385c70b1a192a6e36088d791ae345a360c49b17b516962b4830f01a634140bf82a91a16014403080d701aa0a2463986c11a36110421f8d171a32126c30291568ae316942b6c67b0c6115a61878d1f01a634140bf82a91a16014403082890ad215b435f87610ae2121424d8d170ac2454c1ee45718ada00a46f38d1711ea0aa4685856101a63414030828902fe36fa2b6c0d501a611242238d171a323c248ab45698c9e155468f80d31a0a05fc1548d0b01ae0354144802718e618c429982451a1a1b7451e42a9994a035c06a802718e608441548d170ad215c4318430f9cba346a154cc7301ae035401382110ace347c1188d1a851309dc154856d1a3e009c144830f0bd20842187c289198e343c13e830e8adf00a40138e390ade169416f8a9a8adb15b41444a9b9efa2f6a154c2890552347c2b6c27f1b510aa622a828904ee00840138039014e091468682791a1e15b415484988adb0b2c2fb45678ace15b2144cd0b050e344c1448890841f0b741078a9a9c2b110c14586be92f311044bc4dff87ee145c72e86fc9b2b114c01c8293004a) (ReplayFast.packedGroup 6 0xcac360493d858e06ac1cc480d8c6a2032480c6491b12085469348919122422c55548f785aa3aaa477c209041a17da473c3c91eb9236e1068fc091af19242958d89207e3e4245dc6491e3922e631a8d468f7f0d541a081490f7d227e25890bc8f57448c3d58eb8912b0d9c008489189f62a44550488580fe42ca3e5c7cb022d2206212866b0cee16c243bc509102f142c05347c18ca641523dbc0d505c11ed61e48d488f6310948d0847701ee012c02188768f4b1a546ae479b8f3612b44a4479b8f3612c425e8ba08f3724ec252893c8f27012c1e8472b818206ea174c2d305d1084e1b0821286071cac181478589ea262206dc5b901b51dc616a87b28edf110422e476780660eec83a80728e8f08443158d5a8acf014c2b3471d895236ba38cc48f21ed1c2e16383988e072cc42798b488deb30542798c608ddf05e40d046dd891e23d236cc85320060a6c2bb46c7818244ea362c3c923111b06344839307221a8e88586808d330d347d543ad875a0fb233dc01d004e03da14dc29b1afd177604b8daa8baf009c0158d3707a116ae40b85ab01ca03ac48745ab92a2038c54741c380c2070c00b8d528b4f049c24a86c705491696115904a8ae3167c74a833e828303340a043f1875a0fc2047c08f17aa15c42c7858918c915c65ea857118d9166e2dd8d708ae314fc5ea8c708adf00ac11e824305323a7a2b4c4251b71159e42784490d45159601980ab029634d22b0c5db0d01138e3428fa889bb44548198707079a41a2161c6930b860b0a255c5df0bb912661a590db05f111be46d8f3c86b70c3c31d8c3906b618fc576903d186e18f460b846f0b1e2eea0a8cdeb02a2364a187c35b09fe18f431d8c1b0c7e2b9c81e8c190c721a1c3408503117214041b380a72136162c187446f87d211661068576888f15343398e048837172411a43f5869607ac8c34213868a0b5c8a0832704260e421f7c4f7136d0f5633988ba86b718f431d83d5061e17841ad43d58c7a18ec31f86390b1616441ad83d51776305c5768c3707d2083469343d58a0617cc2fa85910b16009431e8639014e0f5427f867f18322ec431a852b1f2e0834318897101ae04621eac63f00b22b321d8cba306fb13dc4e0435b987213fc60d430f918630f2184c30901ca03a44cd430993ae038c54942a789560a9c25e84c317c5073e6a881ce85ff01b42268e6c855319ac3398390854f12ac61384ab096e2faa14fc18323310a26144897512ae12844b04295831e421a147c18f1e550a26144878512990a2625a8f4e84f71a541a48d4484d30b44886426794de0b9211ac637222508c636480ee842310946b9420393ea13dc80b42018b92415a0fec62d0c4a0c720e6c5cd0a4e1e6a0e2c5c703da36220d2c29f1ce105d61a4839482a700f4700410f8b9210ea047cbd117b22f4c5ef408d8a36080a028c77b1fcd00e61d183ec8017352c68d82a7011e00e40058d03021e00341348d16801b09ec22083ff0abe34ec3ba87611f160732005c27b1c361bd468381790016345c22083ff22f5002e0a986f51a0e05e413d80510c02386c005800d1a3a103c0468f9d0d421edc6898d1108b2088c68f8d151a11023621f84e51a31003600586f51a0e05e43008e1b004a10240ba8059001a110c68f8cd51bfe344c8b38778801b09ec0288e9080171bd4683817904f6014470d8065011a003468c83ab0896069468e8409024a34ec3ba800b1f1612144778fea834b019449b8d1882a71bd468381790072144c28b8d1d02a60194030808d1a32341422684e90a2212142468dc31a2d054e37a8d0702f2054c37a8d070a2e34742898e1b1a1207040d28d17091a103c26b41a588823482087c6f51a0e023c28b8d56820f11041fc890081b714b42a8408f98e600a40838d17021e341406c80db011e10f422484451a3e346427485710851023e187808f1a0608d40d28d0b020e345c1188d1303fa0a4414b829f1a1e343468f8063038a413a0fec20103fa084468f4201834a342c10082fd0462344c0838d170abe0694685810f1a0a023c681804f0512009c51e87c11a1a070477a8df91a120964123836d1e8a343a100c1071a2e06941008d0a8463041c68b808f1a06069468582ff040308041188d1f03fa157c14481a50e3a342a118c1a51a16041c68b82890ac21c74108c1071a2e069468585610b96043c682802900c601941628d0d1a32113427484290b563e9a100c1a51a16043c68281071a2e00a4052820100c601946868d19053213a42148d1f0b5615847d382c484030694685808f1a06013c14486bf1f16080468f82991f1e3432100c1071a2e0a242b08200834b084414a8d0d053a347c0318289051e343c70d808f1a06013c14d8d1303021b143b782310f461bac7ce8745014a030c01c86f51a0e0dbc0d28e0b043a45920d2c181090a144428981a5020a0d6a118c10f1a0a041c68b84e109d21ed468c42119a3608441188d1e8423023c0878d0501b603640138c730ace084433f8653043a0c7a118c1070462345a101c44d0f2507f6013806300ca391468641378b5245d2087c10f04ce347c0108039052635d413385a4821f023c68184dd1a16043c17f8136821f343c08781379a26099c448410f826e386c1338d1f09ba342c0478d0302fa01840838d17009e0a24013803904061af47ce87b1021e)) (q (ReplayFast.packedGroup 6 0x2ef45d387c9056a098c3748ba5111224625dfc919174922265d68b590d0618cc46c8a2305462efc5d588891cba29fa444c6830c662364511822b16b22eb41518888977f10942dd8d0f0afe2ea24e1c4f709e6270a5dec2630dd22ef4279850717652ef63e486e9090a38da58ec22b0ae11f2613187c916392c8e2e48f02963b2ebc27d8b1789e62f3a3e4c2630f922eb427d8a1989e62f324d6c37104520a8413847c98b161f224a4c6531291246627a89bc910b0d5475c837104520a841518271144d1f265d386410dd313ec131464189e62f1a15ac263162a13ec15a42eb89ee26b215ac4f31635098e175864710f6098a137c3491bc1098e175826304de2e8c58a8ba716b20ad44de908314fe19040988d1101c624ea15ac5c10c661a1474588d914fe288c15a8641a00e2b2a15acff70e423e0c75c822b12322eaa137c26f139e09bc175863304c6170439f85010c820d443ff85c10d0a140c15a860d0bb622142f34641a1060baa137c2eb04c61ba4342863311b21704745909d04de2ef46a084cf09de28945d88a81177e076c232864105a6148c3e4426f963a2c6450c8a65163e119c2919007157a13fc1378b169127439c59142eb84c617041758ba7175e1fd62c0909d17511a664de84f117450bae17586e886331a1446c861d057e36fc13881c90632198e1229175052e1a0218cc685057e170474342358d0a08d2175c26306320c9c3318bbd09de2f145408a25061e0bac5e046638b821a14745837c864f1ffc2e086850bb6183428185011fb50c66131837d0b821a140428201057e3f64743831884c7398434c8e77162a2e9c1318a7f17461a7451187f5064e13c44de432783b60b4c1a48fab1d062eac115884b0e221ce412886bb05423b9a131c8931746191c1998345064e1b0456583530d3a288c3fa82d50cc645145d08bab08d2098a73bce77219d3a0e1a491449cfb13dc4e34e779cc21a645de84ef0afe214c5df42638c8a149411582628d3b17247df46999cc21a0c319869d17462c545d68ba716b21a6453f84f1137a236451182a31cbb076c739900315951a665ac8683162a2e8c20d8a230546288c27684f1174a26f434c85bb175608ac444d17311122b2a34ece611cba433c84186330d06348c2778b5d150213dc19789c1159a24fc46c8355212a289439182a30d3939ce1aa87049ce316ec687437d89de0df2736c7270f3e27c24a4c3611291084e32982129cc339845d68ba70b162eba733c5c9010a09ca730cbbd09de2f0c2c58bc49cbb13bc58c4e4590a62ea2193c653064d34a63398da9058e34a271cc64f0bd2410c6874e3789ae3502690c5b71a41205633988149c6316f433a4e258b8a10ea70dc16301f1383607990de9c171a443034e05819604626becd7d02311e962dd87a48d271a4c6e04e018d2a0d247b84dff81d23ce2173c10505a20b9a6f9c1d71bb137ae22083d69b8b07c46ec4dc386aa389475c4dbf869e02142e482749b731a1c83d4dab88ca202e082880a846b170c11a4da9a08a1b026ccc5ad0b660a648b547158bd21c526cac72f2245364e1e48e269b0b075c3624d7f85a61c8c7ca87b303ae14846e84d758052347c19e9186987305cc339843a8d871b0c7c9481b80d23d921c3cc3909de2fea0c6c03307f20e7408383870779003e40d800f031922ce6f981088bab117c45985d4889311241ed45d5888609fc2ff85d4854f170c3ab4289854e0a226aec46916d514466ae85109ae31a1c88d4d6d8c62359e23b84750059359675485ff1d05358e5878b9f06aa2d5a652c62b19493576343868088bf110c2ff845e8aa3062428f40fd9ece03f42a84d579d7a318461a84a11829354627b8c148a7716f429d82390b5d352e2fd897b155e261a1bdc34b06f52ee62528bb89a8f11dc06e41e1816a10140f04d4580d63c1a69ac03d235134ce18488f101d62442696c4431acd2386470800a94ab295452b857f14a102b605680729a531a54154911107310c9e1b083270d8102ee3488611086e02ec68e4d218d0a3a1a68fc3291bf5347621b8e770865346e1a789d9040613bc27d89ea9a330eb42be4d0d825e3432181c30306e5345615f8d149a2f13c454e4d158cda3702689c18f028534467948f250681184e3098d289a1f17a41784d0da2560dca685c4ff0a0e0d3c4e74d09857e3702683c66d22a1341627789ea9a070d3c3388673017a3b4a1f7c4ef07dd331e2788b6a83870e740e1499d89e22fda4c8c99309de2642479c8f3133a03940718a9491e7255c47980eb1225329606e853698e72cbc2c28b2a86830d541a04c7189ee402260bd015132123a647284f311d12f6e55484f5133126e67c084f713712f6631682df20ed2f5663084b718292f4e10e832497a30a1c1418e4095db3f0c4fc411f81aa047a237c1f108dd210e0598842827f108409f48cb8b8a232a001c17f00052b9e2228d6487e3187c1f848e78b92239a086c44102190c3e289830e8ac31a142b04aab8b8210ca32ac32b23450fae32a83ea954305248984a9b8b7237120a2c18b02892a461a690e0928f0b7c872435782fe0d5a3cdc79b128d29be3429072947b171c7e44a0398d210da14ac4e9052927d60be916e936f0d3c87d496183923bd21c0cdaf05a636621bcc379070219d2427c3fb109d0fc6312862d07e1254e1aa88f69293) (ReplayFast.packedGroup 6 0x35e44f784f717f535e62c089f309ea13cc4e94d3f971613cc5b84d1f97de13c44e8445988b2313a59cc195166f0d9c0534aed8ce634fa559c07d014d2a6627784f316710ad60128691056927ce3f4810089a31a4426842f38d223c8a095cfdb1e45044e0958aa68203040427f811305e627862c0858b1dbd0bce08084ff05e6044c1f4c58b07d227265ff84f513ad1f0e27b899a87d3162c19ec4f309ee27ca179c1130b16163c1798bcd1d0e044a179c101067a044c2c583e9093e0bcc6ab43e99d7a18ac10683e91c862acc0128d791fa23aca179c1130b1604041798bff0a0e411a179c11302020bcc27784f30a0e0d6a179c58b1b6e13cc4b94101822616042c5810105e627f42a0c4f718190bce08081130a82432419482d70b161604617897f1d7e1ef43be84b1004a0d3468f87431aea0bcc06f80f3181a07942778465188e120c6b387c28a83044c2c581010b0230bc4bf84b1139230320a8c465094a36bc2a087bc820304044f0820d0cae044c2c58ec10c6e0b5c19483f5063a0c8487b8191023235f401380cb0a663bd40a884f7165d05460a884f7147208ac60841018226162c08088c305c62cdc4f081130b1604044618a9901c612c42c589c91e722cba54cc1130b16278427b895493c30404089858b15da27844af8a99097a2fa254cc58b12be0cf454c88c317d236de074865d0af63cdc3de85430c3236da576c1130b1600947818aed1e0e3b3c4cd4f078b1623c425889c913ad3c0e0808f0302260cf42c58a9309f6429a781c1010226162c5dc8f028a831c8c1698f950a821eca4e4c46501d218f46d787bd0efa2722781c63d0b1636bc3de87bb0e463c1c27d8b2f17ea11a47814f079b5e1ef43be87230f7618f42c584651e0627240748928939327242bd4f039f2a15048934ed79dae3162080c1130b02162c0808edf9dbe3162773c4551db13b7e2c585811daf13cc6064ecd89da311a080c1130b16163c0808bcd1d0f162c2c78e869d8313dc54941018202044c2c584f509ee2ffa59bcbe91532257c6ff8b369aaf345c54949c98a86120a080c1130202162c4f984f313ad04060128b1b0cb6044c2c58d57067a27244aa8bff17d22dd475f87c50e9e3cb41a981009393272468bc4f3155927262798c25168e25cc31e8dfe861f2dd42798b8e82270c3c27f8112861f27241878b6793f213dc60349c98b0a272418789f70b0a13dc60149df83620cac163838e9393044c18784fb13922d9c4ef49c982260c3c2c8826309f63b340128ec11392345c767c3290be5272631e89c9221e13c459d4ecd93ca13bc4e84ec1896227226ebc4b1094a253a5b3c4f1183127262788964932f13dc27789e48d5313dc4cb430f82260c3c27d908e861f0c3c2c2811309f631042c286a88f870edc210902509d51aa62778c02861f044c012820d067a272427d830f052e127c4a78a8d17ca2fbc594863d1d7e11a416987bb0d3e3c6c2908b6707a61222187c6a90f8613bc18747c38f86351e2778a9c8f8737fc38ec4ef16751aa6277866589f62592089c1130cca2fe42778507186d19960898bf902263ad46298585189e0cf45538c210c7a25b46ff8b408a6f04f46a3433d8cae0d3416b80251a3e35d41949187041a0cf418e832107d63ec2089c11309e6301a089c1131d6a0d2401289488227044c2c2845989e6300a089d13d0b22098c22c802502260da41b386648227375c089412b89e62a32089c59104c60834012812b1d7a0fa43168971022614dc2478fd082573b0476681018e3a1f0c35490a5041a00940ce80570256436408089709d9b13cc4a74ec189e62f926ebc4b5215117ce22c90a5041a195c02b805921b20c7419083671bad11661f385f308b1251e4a390549d7b08348374e919d22300a75acf4b13db27b427b8bf89d433d2c27b89ec9d2313dc4fb4e8f979a3a1e2798bac9cef29fc2778a809ce306c43854bbf93862efa6b2cd651d49399e09090409cc30b247914e5d933e13dc5654e45959613cc5674427884e16b26ffc4bd1bfd1a662e08e8a8bdb1a540d7817486fb0df434c45eb959613bc566444b89ee2eba199c33313790bc62f585ed014d04ce2f5813308960bc271bce7904852c761aa8b1c9ae3176c3034d5f845627c268cd1770d01320e6be831a979f246c1354bcb85620af40534bc7812e016a5e1c0971dbd2f060c2811c977b026405181b2974f14340534ba58d120dfc3514b5f86c246ac822487f871601f42808503014e411415b887e96370d244a44b179e5645b24dfc9bf179927261b38d7085cf191417348f786aa067464188f6937f13b45e14919884a39c2442c7c50e9e1ef439b8b1b179a2d7c4428ace91c734ac8028dbe91130d3c73347f58dd2089a3e4c22700821ba605f805a8c8343cc05c45698c5618bc68c40e581ca238a2b0c2c71fb90cce4e484a5137d0ad62e08d5e81cb03ac0728906852f1a1c863426384c6141c131829709f638da14bc297174e0ccc5d785c10fe90a5e131829709f6270a14bc263056a0ccc34285c106323a2c27d81d30c82141c58b8f5309e62ecc5e58a83052e119431e8ec0852f36bc5d941d38b82176c21285690b36074c31282970ac10cce15a82630f922ef45d386e909f62e9448c869d14462eb47418bab04560ccc53f82d303b6212c3ce904b1c890cce1998d228dd3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13205cc101017207c432d83eb01ca13ec362832905ae07c417b8d990ce63b54025866d07ea136c28f8ec32165039605c810103e21b1408080b903e20ca416b874307d6196c14484d91b3219cc336865305ee3b5402580f701960c7c1b480e5064203341fa867b0486111c3158d8706ae246c02d809907a90d5e275867f085a086c51083171aca294a18bc5890b0a28aa072c0252032179c63840b9820202e407284fb004a171419184dd00523bca072c0b907d613ec6c381011e5a2ed407281d7050b2a1432d879b0af619743de87231f2a31cc68e80e90b22250a072c1010d8a0392088c34f1171039608080b91e5a1a1c2818d8707d618d432d802509b60394195811106ce171439f82851a06147a189c025052d044634386531a322f1c00d80411a723c7a072c3eb0cb6136c3cd810101723cb46c3863501ca171c0888311869e1cfa088c0f91a9103966c380b902023cb4088836707d6196c26d80e5004a0a1631a85c50e7e0a5c1a841118d0e194c3408d190a0223bc79940e59e5a1a1c32980251dce0d846948d190aa601045e340b98172088c0808d870cb60fac26c80e5004a17141e484dd082600a46f340e58222040405c81ed1e92361c07283eb0cb60a2426c8e6b06d207cc32986350a7e0bf4542828506220c4c18b81191afa3954065854707e23e3c6d28e971d361bec07480e7073a1d541df4313842e0c82188c65b12de162418541118172088c088430b92862512142c0250c5a0a12088c1010172079c0f983eb0ca600942e2830b21ee04445ec82170639044608086350ca602e408880e51b0e07b41f5865b0512136417e8d49028e3a4c6d28df721ea0d5c735430b804a0c7c29882859e4a4362072c10101ca02e2088c70d01a2032c29840e58b7e31c42f2868503ce07cc3298f4318360da416f81110bc502e605c828506ce04042e286c51eea03941128bce81cb361c08086c507d646248628831150a2f9c05c828506220c2c32d828909b226fc189853701ca369c6d683ff177d0c4e6c388310cb602e408086c5231226fc2e2854d0c560d9c7ba8be707d60a2426c8025019a14242758b39085a02fc5108f3109e6289c2c88a4a850b3acc08085530a9a18b405c865b10620fac14484d91b0e1b145f38f09050a3d146a44285820202e41b38f7507d6196c14484d91b0e20c43628e6b00c6154c8628e9b00a63c246e68be7004a03346fb89bf02fa142433f8b391d5202a4752828508860ffc2fd8fc4817304042e280b883fb18f431d89f281733c1c33681fd065604042a9866b10620fac32d828909b2361c3628a85218a3d2c18990f7017206dc0728da71b02363c2af819b156e2e627a5c10103fa1534316865317a53d1629b89be9e0f20c408085531b0e194c68c809700821b1402d41fd82021534335883107d6196c14484d91b0e194c29881fd21ee082468c866d0d1202e43628d49950a03946d2466b820217140808d87106219ac012854d0aa6012c10e8d488cd7194c783866b1a321a041048f338526089a783c54d0aa6040c2984831820200942df868518e2179441883691e0d20c634281010b7e31c42f28dd10c5a18ac81990ff18363ccc4188f43804a3c1a799c10121fe16fc8198c1b1ba21a14329862d004a3524065831f04323702798ca230b1228d251fd091147d2ed61f588c30c7a18ec2c88bb49e5b1a1c28180250a023c1a795c501014d3c961e38e269b0f0404329820d07d6361c7bf8d269b0f04042958e269a4f14ac69383a31f2131c63428606982f31c460b43eb87d604041e48d869e43073c2c284c29b0f04041d385c51c4e14bc2838d869e3f153c2a9862d0cd6194c19282091a310fae27f83ea9e130c4418b87c89e0f3f6c6e043eb87d6390c28389be97cf17145f34eb38b8a0402072c2e30b5616242c280e517592ade2c2859116c50fae08086350a56416c10683eb0b8a3aca542cab70b0a2a1255bca870b122ada781c12f12b13b7e25e857a9d931a547644d9983e2461a4b7c95109e625ba4b9c97309e6255268ecb2f09de2cf2261d1b917fe130c4aa43a78cb218d4012852d0b72376454d8d1d233640cc026cecf009a0e9c6cc49bf937e16142c887ec937f26fc2c48ed69d9f07cc0f3802c9d67009470ccd89206607cc0164dd787920c8c54d8e190825352631686250e0e032c1924d1d8c6a14b482d49bb804a0f34383854a833726ec0cc819b12dd308e25c9064983700940168707078e35225f3c0250aa60f1c69b4b619b9e42ac16582bf1a39054616486928203009408081510d2204ae280850302552aa65f284ef18311aa63548a8c93e72f9c2778c1a93db1a442b1495b9bae256c5f2495d89de2e02258c95d17ce12c44a8495d897a12944ae482f893e0ad21c0cb930b122d820a8c9f3105e27b40808d7102a2313c6288bf90c76149c7678c211d663f942328b4107022a9a0a8c9f3105e27b42c08bfb1d9e308c759863d168605445544ecf9c86040275ec58f1ec120be0808025105e1a1484485091e46142c7ed4eb3804a0ca416b834d1aea461c10b87c0905f04044f985810d0a00944178f230bca3f6c743c50b17e313b45f84d798b9644926b8c6850b6e35c24f6cd7913da35e47a54e438b821a14012850f0a1a3f6c30844b592da12d44a749d389ea274a6dbcaa909e62a3a6bcc58113e6) (ReplayFast.packedGroup 6 0x3dfc23e44bf809a2c142c08b08896b0cf4259c58505ef0bdc27984f713dd0c7e02689d713560c7c478447d8b163ad219ec33d139111e631e863f15d5111e0268ae30b162b721f5c54322a90c5e18b86850ac50f562f2860a8703149c74c4317862e02ec3428fe0862f04ac18b410182022b7218bc7e90ffa073c721804d0fd20da434280250b823c8c53782a11fb619743de87c50e6e1d3c1c0913f06e20c5c27983d4870301341b4865d0f8a1d3c2c08d3f06e23a1c18bc31706aa0e021eacb2915ba30145198db516dd0e065a0858116850da631d81b686af00940f88a90862f013418b41cf839e1604188431795f6160457c431190e612d2175c2eb03de079415c430b95fa13cc57042eb869a1d0c17d80f321b50ae61a68e0d21b60bd20f9c3d5088d066e05a85d481cb1ccc0ca82b8817707cc05d80e50cb6023c0f882b50176066c0f9830a833707cc05d80e50cb6023c0f8819b056b00942e29189079e2a420cdc591017616240f989fd0b2216242a040bb81ca066c05d834d06d102ee15a85bf01ca0bac18884d10bca3b5427d80ba8623066c5df42b584c6066e07281f305d6066c1a685890b1e01342e08d69160638841c0849f097e0ad475e42eb8696170c0f582bf123609d20dbc63d0c7e2ba20cdc5890b1e03940f9865b0b8204ac71089b905d63b541e38b6109be06dc0cd8e1085d73a8460140e583e60394188831704c6221431a85c709ee0bac1a783570b0a1cfc50c435783e6098c2e384f705d60d3c31a873f06ad0c5e18880e5062e0d3c1b4cd6904c50d5e2798bc8862f03944f68bbf062303940f9858f0b22162418b8c65181a18d42e38ed709ee0c444fe431781ca27b407281f3062e0d5c2c4858f06d2300a1bec1ed1b7d0d5e1ab83698c6a1a1446c435783e614da18bc0e503e6013432d837d1a2a0afc0f68a3d1d6e089c3498338861711f444242f793a62fea072c2f707d603940f9865b105e221425e830a85d727142c289c681cb0fac02682f703e603944488a85140a296453283570d22398453940e587d60bdc0f982eb09ba22140f984b30c7e039418b84c1206a11e42c2847b0a4e2f7218bc1f3096618fc0d783490a8e161418b836917b9151e5eb83691451137609582f685d70fac0f982eb110a07cc23ec47d0b0a39f2072c0e50b0a2c7a259c04d15a2161456a42eb87d60bdc34884b305d6288c58a8bab06ae39845ac42eb87d612cc31f826305d640d432e87bd08f235fa260cbd714522c7c1ab8b6287d70bdc0f985910b120fac24f84b9056a30321f5c3eb0b120bdc0f9804d11222a145068a6d14c21a441ab8e6114f50fae2c4859105ee07cc1f584c10c7e13740728a5318de0d5c5cc81af06920da226ec4c10ffa3cb41c0412b8d22009409543818b12163c0f98a4f18c62d2c1ab8380898316240f9804d15be13bc27d8af085ef196c26082f709ba29fc2798a8289bb0bdc26e854704c607cc6cd8f9903ae20042e2854d0a4211ec23c8885975216145d648019f32075c1318dd10d0a148423d8801110a288c58a8bab06ae2d62442c4791b35151e0268e4489bb0bdc5df44b3809a397217bc1f30b12308c2c481f30966151c6db85890b2207cc76b804d03e61a142c485eb1b363e640eb8dd10a42200417b84dc900337442df8f128bd72b7c2798afa8a8f16242c78c030a6f13cc75e44b38b1207cc5ed83eb83e6162402684b307d513760f98c0b16e23cc41ab8b2a896716ac6cd43eb95be13dc4d4437d8b12163c74843699e72197406f87bd02da1cdc78141f386d207141b487dd07d607cc1be8bad14462eac0268acb14fe14dc0eb8ff50e4e1c4c2598b590546094458a44b386fa07cc53f804d159614dc0eb8f9906d212cc33d90ca896726f45df84f109650df61b487dd03e60fac2c8804d15c60da4549837d0a6e075c7cc84ad09fe2fa21becbff097e151a199c63511bd07ce0f9836903e214da0f9c1f307d61374400804d09de0ccc1be84b389fe13ec866437d8cb62b5c5fe84b321ba0a8c4378892866712f44a241f387d620040f984f31cee13ec82441f386d20fac26e880103e6013427983330a8e013427d85ea86672b3c4428eba83e7196c02681f3138613dc1be84f9066507ce0f984f70a8e267a400c4dd10020fac2c8883189e613bc55684fb1545200625c859107d60da402684f309de19ac2a3870b89f62bd2335cc5d171e2bfc5258357168d151e3858f9889bb0da434484dd0a8e0d2445445478972200226ec83107d60da431a84dd0a8e19aa26ec83109ba0da431a804d0a8e1e0c0eb8f991c8920c626e8801938613ec1be44dd89ba0d2434488a906d11f0e2798afe89bb16441f58369009a1372386c0f9001513763e184dd0e17075c3c1467b8c6a151a335c4f32091151e2e28ec88a6f1e0c1b444dd9f3213dc4d5444795b613d44d043f18542172c57643eba22e0da21eac4f7134902ee2df83c7085202ea1b4c2630b22163c3f48c070b22163c279836918a50efe3608da922221c2a1b4c4ef09f6310a1abc22b10490c8631f831f85a2200217bc47908f50a1660384f318a507f62c7826283e713dc4c7410189de2bba072cb510b122c8205cc52f1e4901361f58653020218d401280b90a5a16e48d38d711bb22a6c8cd903303ae07c40f9804d05be35b41e481fd050901362dc852d0c6a)) (q (ReplayFast.packedGroup 6 0x22c427b8d04916326744ec48af98ba13cc60843358c920cd433048a397ea13c44eb489f932213dc817489b998e26d2449c9971a3d20f66df8889051a3d62417ca1309e6285a40acf951581200652484f3146d1d0e27b898c8e170edc08746fba0a63eca16dc52b05b51b9e81590891eed12b65f484ad17591aa627a8be28d3f281c2798a0a8d37299c2798a6a82d342e40b4469989e629d2349cd851fe91a466b78d4f04010c5e18b8ae28cd72b242798ac48ccb2cb42798b44861334cc18489548c831a1434c450f8a1e2e9a09cc0b31ccd046e08d811d01aa04e231ec68b1fc118ee026889a8baf0d346ba445f816a117a29ac0230a69175605989788b8702e469b411f862a047a2a3c43f10791506252914a8a6f09fc6964535803a175a297c0b10dcd14a6336881489f312c48c14205804a081223ed14f0c8111be5c684f316e501fe2e4807f1e8d09ce13a846f04e511ee4448dbf08df0ac412243e389b6147a1dfcaf509da2bfa1bac9cb09e22f821abc35709ee13bc4d1435795b213c44d0431f893e147c144431795b62454562837514250c1e51f8307187608ac54c430797e608ac143cb2509da2c9a0dbd02d17d905a66ae8b6881cf06bc7d280cd22d903865a88581169902ee05d80e70b0a05a4070804d060e0c5c1438adf14c2247407484bd09de2bc436281d70af613e40db43178176170c0b4430781ce1614070804d0bd60a1e2a0816883832be42798adc82d30134073858b01c205a427d810082d30134073858b01c20c5c57c84f3088d03860b480e70b160384188816901ce162c18f80e1850e0d5c0b4863f01ce16142c5865d0f760c1c4528a8d17f2253c4518c0505a23e646cd9089006a03840e0850717c90c1e2798aa7064225b2143c35702d218fc07385850b1619743dd83bf114a2a344a788a3180a0b447cc8d9b006a03840e084ff17c9070639281051d560c1c0e082871fd61bec34d852908d61a7a1dfc0e70b1605a427786650c7e039c32e87bb1e3605a42c5846e86af05a4073858b077e0c441df835702d2039c2c580bb004a11f41f18bf9129e42241e682eb06622dbc0ce8fbd16510f8e2c580bb004a13bc2798c3712da3aec3dd8725079a0bac1988b8907c6141c61043e392a62d021e6c53507c60f0c23a917e877f0efc0b480e70b160c7a1dfc35701ce05a41df863f0b16009405d83cd0cba1eec392847b16de253c27f8be512a62ca223dc58b09de19942c5863f0cba1eec78d846f89fe13ec85d8aa8879b0cc4175827b1c020f8c33f8ff8877f05a4073858b077e274427884fb17dd0efe2c584fb132d0d5e0b480e70b0a162c601835709e6313a1abc0e702d216142c58357097a25da1abc0e702d216142c584ff185225dc31f83570cb90b6e3278d6c82d302ec7bf85d501760c5c073858502d23c8436281d71f3236da134c64f0a6d05a605d83c90646389c297816909f23bca0b4c5d504d202ec026816883ef2bfc2798ae281cf151c18b81f701ce130c16d8447180e2ffc82383bf1526366c7cc900b01be075c51c8dbf069e02144448d2b05760a3415e83c582e2435440d43bf8a0e130c32d89551d761eec39284d917d20f1419883be878b013401282eb113e00a408d42db81ce0b6c18b84f309de141c61e42db81ce0c5c02682db0f8625cc1908d1685b7039c026831712e61f0c18b80e70cb613642a384c3009a009416d8ebb0f761c9418b84f3184a2e3c4a98b4685b70cc41758029023613cc44f8c2481cf13fc16d831703ee301c2c08c110a4a255422388af1162230c26e8be9020a0f1454982d11d7e366c23d8f990d561eec07380e108d60764392869b060e1bec1438fea878b0c5c16d8be903ee301c2c08c0d12aa111c2a380251d7e1eec392834d06660efe5ba8953165d0b6e27f82da86af36ac3dd42db862e137402688c303ee0b6c48f898312f6257c29284651d761ef43b8892885b70c5c02682db09de1c2a199c3310d2a0efa16dc31709ba13bc75d87bb1e36230c27d90bf1e2a30720fbc2db062e0ccc2618547017601340fb86c503ae0d5c48f8f9912210d5e18b804d09e62bfc1908aac85b70c5c19984c30176013457185d5152636147cc41f7862e02ec0268025078a0b6c0fb83570b8e13cc335433381760ccc26684f91bad0cce0268547017605a601283c91c4e0ccc7b188cb0c5618b4383816102d223d406e42db8c5a0b6416d83cd20f10f166cb8f3d08de03cc1e245f5819a03ea2eac0bb0b8707c436245bf972a16045cc45ab985616046174563955e25ea1dfc64f0a020efa2a3c317067a151c4eb84f109f62fd22a3c317067a13dc27784fb13d10f161e290da84d309a42b185470b0a266427b8a8e8ac702ec7bf82690a8e162c354454784d20c5c760899a896b12d42c2918e84d302ec02682690a8e16142c585ab0ac6300a2d5c4f7135227dc31f86c503ae16ac76f88ec8a8f0c5c05d8547181a16045b385638792239c7c98e248a8f0c5c23e88c3017613dc25a86c503ae34cc76f88f084d309a42a0cf7f017514de2fa857484d30c5c02682690b16228429b8d9b134e13dc223453784d2162c23e831f89fe256a134c47d062e0134461831f09ee13c41348bf509f21372134c4f715c609a44aa44dd97722fa425e895e8983314c2c08c58896b27f42c089f888fb0c5c05d84b5067a) (ReplayFast.packedGroup 6 0xea411c80f103ea13ec2798c5b184e2d245c88b010a46190c15ac95308ca0b546c641f581e240a407882fb21ae13bc57b8a4303ea312a078cb3115ca2ddc51d8c1507be03c20f8c49903e20ad21d4cb9707523a541e2431189320d3431b88e501e60c44194853a81e703dc1a68e8903d601fc079453b81ee12641a6863711ca190409f82351b8a0d2a1b4cb7706d2255a25bc13f0405126609f820309f622c21f7c01d010d0f166358c6d18ce412c1f78c6a87532c1c6358b4f1b6a29421bdc5b30b5a17c4734436995ca2fac59888f718010d2e0a6857f16a62e6c62d8c31161623dc4c042f9981212dc62a42cf8a060daa158cec71e921a02136c36b1a3108e64958987120a248449c81f5130905360a68b96846b2d5c4c38b9f161e30d447b8c60814308f477a80a1014a17c4288414d907e315209fc637029a02ec2de8807027e17a432785330a7608d41bd8e9f1a6908d60a680bb027e17a429d85330c9e16f4403834b03d618dc74f91a5043209d404191a9093104fe0a68239069604fc1bd8637017616f439f87b0827f08d411c813e846b08d40a642398c6e053407b80bb0b7a0d2c39f81eb00fe201c079c0851b7e2224158823904da03cc706842307520992136c3c502e504fe31b814d017616f41a5873f1262089431b814d01ee0fd405d85bd06961cfc1b487a50f7a1cdc0f585b1100e09b411485b5069602ec2de827501060be424c82cf027e12d4070856f068604c475c8fee8b6b1ec405d414d829a16c60f885af9bb202ea2bec8e11b0514f605d85b7213912b628185e6884f194c3e0853d128d01ae2d8806b0c36109c016414d829a0f0e6b880ba86cf12b425284b9176d0d96329836704120c72188c34d0c6e23941e1414d809a0532177c8a309ee13bc4f4419d862213dc2788a2e829b067405d8637029a0d34472414d833a0d9407b80bb033a0eac177814c8757193c2f485330b5e15d20a6c0f7033a13ec44989b106ae0ccc1aa8ebb1f7a1ef43e287370e9e0d041b8814d06220a8c2c089fc833b067405d83c311f108be07b864f0bd214cc11785af05d615f401583ab0b6a3bd471c43c3869a03dc74483c28b5f14cc2f4864f1b7a16bc14d90428d572c142c28b028b7f0d043f38eb88adf16fc2c585851725038669880e085db193c2f4856e833b0bb405d819d0c82074c4e742ed81760c9c0cec32901ee0bb40ce43658d0e02ec2dd8e8b09f6224a177c65b09fe162c29c42ed8c6e1a1c05d85bb1d16239417682ef06ca13fc26e436589f626c41ab833310ae20947de83551d760b540cc86ab0f8a04843a7837105420c447c988e086232624277898a833b03dc19480bb0b7623e4745819d06221b9c89f81c1110208a41b28825062f13cc5a0419d833a162c261419d81ee0ca405d85bb11f23a2c2c581f712e618fc75d87bd0f8a1d3c3d98317104a3ef4114819d110242623d9cb4709e62cba18bc7370b7624f45b6831709da0b545b584251102343c1148b710686148c097889b0f6524f62dd84f309de2b245bf8507084a2dec68784651716148c3b848ff962613cc58848f987d23ad2472c5bb0e7d0e1e5f883869187411c84c489b88c6356a41fc97d160e2d3c47b8c2c8fcf08a409787468f4b3c8432e4691949613cc51c456f8a66385c6de857489bb256c2c584dc8a731374868426d8b7a09b21f9c3f30c0d1436020901900b511ee6a78436883b13bc27b89da87df2d3c1158a5087bf304c4618b3087ab07ac23d43a9805600a41d4869105e90f0e17583b58a7215bc4ce436596522dbc4128adc868b1764705433387de226a198d1af18290bd62dd8d73125216b216cc5bb08750ae647c84f311fd084e2bf898683df162c2b141e589e6239207bc68904260d14198883f01ee23b40f2827b0a0241120f2c0f706620d1441f833311da0bd40f281f109f6420c0f7897b076a15fc20e41ef81761e9407b41e586620d1441f80f711da384c31485011b5103de41f86e9068a0cc416c81e503de0ae41a2833107861944327868905b220fc374908301ee13644a5836306ca267a17ac2c90fce0f5482240f780520cc41e183450c520bd416c81ef01ed0f0e19882d903ca07bc41f86e9068a0f0c15cc2b913050f0e2868331068a20fc34486e92106268449e84d91b520f7c1e1841293430cc41a2883f05b2260c374450d86620d1441f86890a1a141c49e89ce93071a2402c8221130641141c8494b84420e4242bc94b09ee215a4cfc3c30826455c1ef8ab3086926762118d728b6b14e42da499989e6316a4cbcc4509de30224c8c4ef15ed20a65ea8986883b27fc2788c48876b28042788c4c85f7396c60a42d98c6e0cc41a282fb105218a431682d9228220fc69a86e900b218bc6d483df078610741da49798176080a3d8c7b1139d14362868da88dd30cc43748221007e0d1477e89788dd30d1417d8f7b12f20d1417d803d0dd1263e528858d14ad26362e48fd493073bfc4bc497b93f613c462244e79b9e139c6a649798d120e624bac4ef15c925be57284f31601257e634843492ab0f441d284369287250c2ae855f1d39250e727855b1cad24a614c823c8b6316bc2d8806d0c3502ae0558f40923f38746a1824d1c81247604b80a1036924564ab84f312e923c627d8ef291df08547c848ed8d2a39c246fc5c91da5230e1158a3a9163))) (q (q (ReplayFast.packedGroup 6 0xd9e2ef8bdf1d1e175c27f83668baf177c5ef804d04c602ec6ec81d715aa18fc32e87bd0e463fd42eb45f18a56192447745df8bbe175a2f7c8691dee24022efcbad1ac22b546a0849f128a13cc0748bcd1c1216c42ecc46505cd12ae19684aa8baf00ac54345b5845638a478245b1974213cc2778bb309f62ec220dc41b1bb1167e29f82628adf297c2798a5a8397072c3db425984b218222b4c17302de03348ae4567809a064220dc1c9047a096487a85df0b6e18220fcc1c9005607e2140c41b050112d64ba8af70ace13ec5804265884a099425a456789e62b922b2c5c51ed1151e1fc876e8a770a6c787452985223c3a136c6830c8e140c136437d85760df211bc32b046e1f54195831109560a2426c85291b4a013447945339b4636741fc8d9e85bf196416f44ed8c661a0c46c44dd86460f2405c8a9b11e113063469002896f16e476444b58b8a14b406d842506f512b62cf83531af112ae1a48310895314ac05c90f0893314b42cd44978df60a8c51f447d83ae073223cc3c7079e4362238c5b70956181a20fd00d182507f60fe87431461079627a81e4878b002c470824f1b210b7e16f9102875f16ec2128081086d0e66212843686bf2aec2bf8ab8846f0c4433882098d2a13fc76c83611dce140c4ef84ad0412029a100c4f3121507f6279878483df170403e90b2835b0aec1a385c911da1a5426685d3073215441af84fd05fe0ebc21b4191817635c40c841a9810a0d3c695846902dd06460c8853f03f906460c880bb1022080407b853f046e06a40d684dd03de14cc178907083df162c32d853f03de12f419842378322080424f8dec840303dc05d8191078a2044100802b08e108060d48201083e34bc5e5823704e111c6042834f1a5605bc0668e231add111e14585d08323162c26180f7088e02ec0c884250401064605d84710a6614fc2c782631282196c07b84270056162c2238339069e136423c847d1b9a355c3d989731bfe0642238c5810b1614fc76684c0888f162c26183c5817600ac29f82ed0789109e015832688371a5420d432781ee109c1408327084f02ec01280f7088e02142dd8f6b0692109c71744478ffa162c261858b1aae162c29f84710f86111a238c58b2016366c51c80e91205119e2e480851a5645b40668466845f09c41178dbe88d303347114467831e3772213c1ab034e0aec1388237014e107c10043e9884a16ec03e8436877f28742798a1a864f03dc27d85010a060ea42f68b5f00fa039a175c1af010a45b42e48dda850302142e481af069238bc7b5422f8392198a07bc02b045e0a0431f858f0a7e098c2c58327017616ec1e183bf0916343c29983ab234a249c4a08229084a03dc0fd83d307d20bac75c8e8d22450fa65be8b85171e11a425486ac877f16042c5865b0a7e15bc25a8b51077e311c0988d1101d60cc21dfc4fb13c10a0629f858b064e02ec6b884bf0bd214cc1d5859b01ee0efa117c5810b160c9c05d83e9045e18fc6b890c914fa29c414091a50e7207ec6ca422f8176298c53085d90a6608bc2cd899487d302ec6b8899a850329f453885bf05020d02193c02b0b16163c05d832705860fa41a382470b760db428986950cea03e41848c8f0576321405a82af226a1182193c3270b1602ec6b8833c864f02ec2c0858b09f60c9c1768c4709e227f21fac7511f990046343801087ab342c1a840118a0607ac0088501166d0f162c0858b108e12fc8058a5286530134355420986c2194c1068ed9065617c4104832919050836195820d11b6434c69c43a9858e0adc8d680a686d300ac8cb436587f6159a1a6c39f0a8d0d2e0bb8564868b17a46dc4335a2b20f5a107c9b30c1d074634486531a31029632b8f491d5e090c1208ec71c6e0744052820f12e2125c2b440e7835e039c58b432986561894316836106ca3462188c3610ca61b02175cb3d09da2d1a16bcb2501d22492167c5db225d0ad61a986ba850304c45514233850208ca12ecf2906ad08be2db83448143028412141f58bd244ba0f8cea303d717c42f780a683232fa40828ae2829b39e4331413f8d120d8c88d40f181e2272c23489cc81ef08e405d40f38c5a3292078c46708ca276a072c42504b901ae54d80ba805703c403581f101e200ac035c683066900ae079802b05ae03c410690130c9e0c740c8813f01ca046401085d7040500ae078864f03ea039407980f70c6e0b3c1a68e8905d600ac014801f08ea05340f5806b1079053609f80f701e203cc16780e5045e0da41a58311029a149427982b508e10b3e07284b680d717a42de806a83eb04fc81180e589f603c4072865705ae03cc106813f20aa00842eb88b081cb13ec078868708360bb407b80e5027e07d211cc5e9126a36e411b82ce81e703c431b864f09320ea411c81eb1b7e2364079883d043218ac33b8574847303dc09f83a9065212641b4864101e21f740a682ed069608e429284f3056b2c046138b491722191415a43a989320ca4320834d027e03dc31b873f11ca172427d81f486972d544c28b9d18662c3447b8c5e86231f74078423585ee17344ea40f1a10603c40f8c4ff027e141c81140f189320d3409f80f70c6e190418880f107ea07ac1ea85c9100e007439f823515220d2a078c637093203c416b834d230e0c446cc8329042e109a078c13f0622126432080f703e2) (ReplayFast.packedGroup 6 0x15c02480d881c300ac34d404981c2403c09e802b002e02148118025069e2d6c3818049111205b411480df11c605c47dd874a80930b4c042834f03ae3e54390850b0a123e0c5e5827104520d0c09781710092037c32985df06a60d3c37f8507032e447c16082a104e207246b385e309d6108486c416d9e0a1c847c182d3069e22246df822905420d0c160812f032e1bfa09ec0e112de005c807870301e603ee0158b5a81e70d542ef40e1802e02ec2de80e10df602141cc40e1809a005c07081e903221b9a070c0bb002e07a402683190056246407088470322177c1aa81c081b3015c040ca3f0102036452285c50b5e02ec212852d06f503966b485091ba218ac88286aa81b3159c040cd551475015e0ee81f30efe015c0728d61105e0204321802b0d3e0efc1aa82d30b7e1ce439b8f190e5e1d2c794830506e6048415c408183e600ac34f80f303ba015c6b0882f01ca1a4400b8801010229140ef85c3027a11dc275841510ca1e7404e8f190d2502060f9805701ca03cc2bf869080af35842aa81f3002e07741df802b0d3e0b4c07986910efe138441783550406291410580d903b2015c0408415084a2004292809d01f6172c86185710f3a1e841168f190e5e1d3c39e8f2906e60d0455081770dca1b4c7c58feb22460c043228f9b21dd03ee6a0853b081e15da02bc16d00ae03ea0b6c09d03b903ee034801703ba04f432483cd005a081c2078d40810307740f9877f01e61a4400b802b0d3e0efc16983550406082c324850709d618bc23a847701021a0c1768d410562135c0f29031012601f41e5802c810313ac23b8475002e00ac34f83bf05a60d54101808122120f4407d91090c9205ac0b680670cda00b478e840b040d0206348801700561a7c1df82d306aa080c10580810e423ca406f839702d9020627584770c5e005c1df802b1f063ae41149031210219cc21c91070102359a06cc02b0d3e005c1df835505a63fd438286a51f0a1c9c3908197025e1e3c3cf8f830b7e3ae440082291c7a14941db80250bfa167406c84150c5e11dc81890811ace19cc040843884172914015869f002e0efc1aa82d303ae3fd438286a51f0a1c9c3908197025e1e3c3cf8f830b7e200487a8e3d0a4a0edc2fe859d01b2105423b83972101080e32486330b8a077c6c485c30a5621a40eb813d08ee034435284eb032e35da0fec13d08ee356a0f9c4ed002d07960c481ba83bb005c2768a3e81e718cc34580f31a79055e54c828681e7005c1a78a3f0ce61a2c28484e31e460b2c7ea881681cb291c2798a3481b328fc3a384eb1cde200204ecd410a0e135a041c1d70b5d005e34c833d139e005c0418eb50c6a171433a8683040602ec24c85e90965020e00b866303e600ac60b82d10d320cf407b82030c661a0c72c867513aa17240fe81db010626e4429884b05ee1e742d289ae810700ac60b866301ee080c31980170d0619d42e481fd03b607cc34c833d054639cc4d740178cc600ac60b89cf01b23ad407b82030c8e21ec4dc83d50bba142c0418f0f0b9603cc07289b90ce2198c0f98c1705a20d4404e801681cb198c0f989af06aa0392079c66301ee080c292852313aa082c17b40178cc607cc32289cf08c61854235846d1ab613ac4ea84150b3a1e743d08f190e5e1d3c39e8016813b26bc33181f30c8a04bc0028091068218c439c85210e5e1e9c4a9846503ca2532041c9cf0056305c33180f70406191c43d81f307aa142c6a084d70dba26e433680f90d320cf41a9867f207207f414d836b013a1b64041840b09d20e5a04ec699067a15fc17b4083813a350413486d901e6102c041810e81cb198c0f98645224e1dc439087490e5a3ca41b9895302ae23a200bc66303e60b444e784e1068e26e44d783551fea0d047948f0b1c560dcc0ee81d9002e2a8206cc1df139e170c23b866303e600ac60b82d10cda19640fe86732066077c2e186d500361a640ef8671067a273c09780d9135e0b6c11a80e51bb108d617b89d5046a0e0236ac9cf0d3219cc05c802b182e0cf42838d5b09d6275420a86d503ae1d0c393879f10ca0bdc327852b1efe085c7c847438cc63fd40f946d5867a1b146c48bbf0b0e0bda2e1c0b91d9e170a34cc9cf0ffe1a1434c8eb5101a1ab628486ab8a161aa67ed8d068d33198c07b82030cef191c3428661044a3c8a331cd61009a080a2eec5dd09e613dc4ee45dd8d52272a225c02b06a103765de85dd10363fcc06e426d8b8e18d40e28d0903da239c6ec9189079e3c0445c86590896400c5e3826c8897376422544b9894a12e42d8444b8176174c68d844b0b0e354232cc1ed11ce22e4685919b0c4a07a46ec84d71e3a25e2307c6351645181e23184eb204d144670f8d450a21112e2258d1a84e7436436a41e99eb602141a785c703da07a413945df8bbe037c78287210e463e0c3a589ad0d75177e042834f1a5605c40cb8d0c8ba7303c4cc84ef09f6312225bc635096d15f6450819111e50bc643182f08a6300ac448435f86be2ad2223c69914f10f161e2857c860714fc02685810176109c86484bf17321664168863f088e0c0a287c5fb1c0e156c5268765084e1e5c2ca43a78b3210621b0c5fb08b90bd6751802b074e08da04dc2c70a1d008e1b086950656174c27f832b005608dc011802100da026c08c853105e9175e1a486351009)) (q (ReplayFast.packedGroup 6 0x45cc1508db50e761e7c0168113206e27c2070c02d013a01e405d8017115e224420f85c10d163a2a016c0d9013a029403c80bb0092038401680e5115e107c0d381db1ce60a8489040e5805a038406c809d009201e405280bb1b6a1ce478c8ff7050a42843f48de1025e1162016c0e1014a036404e802d00f202ec024830f01ca403c89f822b1bc2076c7fb87270e261e7c12883f113e1038606c809d014a00b403c80bb00920384461830f0dea22bc6a08db50a0e1ce478c8f951b0a135a070c02d00f202ec09d86fb01c2403a09dcd690b8a03640248079014a427409d80e1207604bc1c3413b81b2029403c80bb0092107c2e9812f85aa08ac293917307e22c72070c5071a8218f426b40d9813a1ecc012807902ae170405d87030d5a372a04ec0d901c201e406c80a501761c0c0ab82d1025e04ec17281d70d8a027209dc12f0b8a02941688049005a01e406c88ff054602ec38181570e4e1c8439186a71e361d2c6f4837106a63c3c28385cb0c0614546918d41164e2cd42f7849f0c8a1194244855703b904be05282d1009200b403c80d911fe0a8c05d87030cca072481c8ff703b60d4c39387910e261e7c1db8f0f04ae172c037909321850366052802d00f202ec02482d501b204bc072900f045606dc19f83531e1e172c09d913f1cda3fda09dc02d014a01e405d812f201e012407280d90d06191c37d85c51e3a198404e85ef0d8a04ec0eb85a5115a3fd20dbc04900f204bc072822b005a029406c87390e763c643cf8ff71f2a412c89f81d70f0604ea097c0d90092091c03c80a501760a8c1aa8e7322e640e40eb822b060e069c362809d083d036606c80818056020206cc0a500f201241519173045614c203cc049048e16ec00b812f084a0364296837b04ca0f2403c84990a6a24a206cc12f123202940168049036e070406c813b0afe44fa0e0c1b7025e24640ee857f039106de0248247002e04bc0e985bb014a0bf401687b3061e0a142df81910e721bd478c86831fee3a2c6ab412f8b76029417e802d0092005c37d815706aa04bc373819120461a0c7458a8b03b640e473988c305423482097c0a5005a1bec0ab83550092091c09782cf1186125c1b8874b00561c8c5458df31f2904be0ab802d0df602940248247045245cc15188c30d0a106a06cc2a306aa3cbc2df40a5814a04bc05281b7002e03644b780bb032207f40e081df0b85036602481d5014a07640fb82a3036e036428381e5039a24646a0830b09ae3dfc0e081db035507960528017036e141c02480d903aa07640fb82a30afe07040ef8d410b86135c0fe86c508fa0c2a0ecc0a50092091c0db81d3017619dc4b741d5814a00b433541cd814a17aa09dc02d1a7d0396016846e814b0134052868501ca400c81140e5814a170484e8685009a400c00b864100922d6c38185d302763e540eb81db01ca4282052c04d004a00b40248247002e02940ea8d61201e1bd438185d3054615fc85085c50b8640cc00d81fd0486141c20f8509045607342e684d90512075c73d86c5178e17da0eac04d03a9029602680a503ab358481140a5804a0124123891903b218d42e28f7f0a5602942a583cf08f2075416d41d9809a07cc0f281d883e7358437a41e583ca01240ed804d005a35848078703083e0a8c0d541e5809a079209dc7211f061c9c3cf90230e06012412381d3083e149c115813a83cb358407d41d99ac2428209dc4ad0d750206223802d802e020409d80bb005904ee34485bb084a0fa47898ecb0b5a16cc09d8d44825f00ac2b7402d805a03ec19b87d5025e01241238377002e09bc741802d005622446ab856f05aa0764097804904560cfc39d879f005a412c4298db683b31a3c00b834906a60e4c1c88647174904be070802d802e175c1718017069200b48508a2d066e005c02481c91d06069c11583490c8e04bc15a86c0834f425c628412f802e01241a481c904de0a141718a2d0956070474187390e763c643cf812f09e63014115904b10a6300a097cbf9212a25b2016c017069204bc3448675002e0d24040812f1bde01241238703005a107c115861d0cd20ac4283828909b2335a016c0170102012412383b503fa0fa41d780250c3600b4108823b10ed04f61a48384825f04bc02481db0b7617040f282d3034e08ac09e83530f9904f6024822b03b20a84154813d0e4e1e7c4f885cb1e1d069e457857f034d07963d9857f10a6077659584f316850766169804903b6099c128412f8092076c2dd8703083e04bc0d5c2510fa21c42097c0490b82020438185bb083e06ac1a9822b03b60a84154832b122a3e547b784b50e4e1c84097879f1e3616844f88507082a17f461a86071e2e31820d5c52504560b4c0ed86bb0ae21ce439d8f190f1a1c4c1748e3d04a212042fe8c14834f069c2798c56834f214c605413d8092076c1968f951fee036655f84f31585020604085bb0b82171446186e70176408c429857f070d020600b8349010237bc811408180560204373804d064d02062eb8016809304f40408017009203640ec85c908ce2c8c73f81ab034e187c0f5859a81b3012400b808106fa036481184270dcd076604085c90092005c59186891cfe1874284850b056608ba0e4c3171651020606c8080827b01241958049002e0d240158a2d0621036640c804880af05c41148cc88093) (ReplayFast.packedGroup 6 0xfc01e8e1d1b16150c03a80bf1c8e3cd471a86b3002a44b205fc0330126380c05b80bf019e393c7da840f078211fc72a40758a8600cc0498e03000e430405b80cf0dee3ed475680750781033e05780931c061acc3ba8f2708b6051c0a78513053e379205fc0931c060f4c0c6910b1285000e003805b1a8600cc0578003044238742a180bf1cae17ec09d87750ec23ed43ca884f0782165c72784bd081e395205fc0931c0600948858002816f110c055d10b1cad01d600a80e903c5000e0158d4300660edc05780931c06001c72382270c02000c6f28183015611743b986b11e4e01d40a38247049606d40d98e410d2a07e47aa8dc10612362a055c443088210fc72b8e4f1ca223142d1843a8007180401280af0126380c00380ab03c2462c230845d1ca2395c289843d034a392c17f891d0532051c0018e4081571dcc3588f27028e053c054c0f91b15024e00380931b7604940908e551b16054c04c803d1c9e3934729839d07f200ac05985f51bca03240548d4302961d9c277834a8153024c6dd81211b1600f400381251caa02647268e5302a6393c1fc802b0bea37942208179009e02940498dbb0242362c00381251caa02647268e5302a6393c1ce83f9016611041108e1d1d5a3ed43ba851508b502960308e47044e18047bc827d04f2392c0898e408127029438c80a501a6395409380931b1502960038de5012a362c0a480c7024e395404c8e4d1f6e008400d805b07ee103c7298e4f01660e7472780530882001c0c986dd009a029466a8d451c9632bc72040a59c9e395c4a18e070bf6375204cc41100821fd411090c0812b032c049c02b22b9024601580f880a3017c11e8137048e395c038828b1ed900c684f8f26800f014405e8e03000e025405b8d43012200c2028c147006300c4726800700a202f470180930c5a18a407d8e530152025466280bf016e391c6a180331e4e029435a86b70d721bc4350877b2316395c33f8e4b06de09f40d182ab08ae35f407287c68063001c02880bd1c06024c07d8e53015202fc05b8e471a86017c0188e551dee10447278053088202ac04c8d8b005e029403886af02ae1e8c0cd8e4a8157001c04a80aa806302dc6a18007017a380c04a80310157051c048c14b01223792018c0ab000e014405e8e030126394c24a86f30ef6033c01883a30baa393a067ce53015602f4701800700a2024c24a86ed0d6202dc6a180a900e5024e0bd81791c96047c6dd4031816e350c00386290c5e024c6628031005e38746c580cf0e9902ae05e8e0300a2001c3168629012a33140928d7d1b75029600386290c5e025c662812e80a303840288e4d090a001c72980a9012a02dc05e80ab1a86380c727848d093639546dd851702f202946c580ff0d661ad436986f113ea1bbc6f28147012103fe7298f27028e052c07f8de481c302f470180ab1c9e123424d8e55024a36ea055c0511c9a02dc6a180331ca61214086875f0ed61ac407040519ca601442208e4f0156392c1d180fb1ca602fc05e840d1c8e0e3c70190eb06de18043998b64825f091c125916b1c8102ae729805108860502028c48500a204bc72a848d091e36ec0558e4f01f602a405f80bd1c8e380c0bc800f033709fc0a0c67f1cad02ae00380bd0156380a097c051093e001c314862f01f6394c05f80bd1c8e380c28b812f093a0e8c20690eb0aaa19fc0cd8e56825f001c314862f062a035424d8fde80a3014405e8e0280a3392c242800701f602a40cb817b017e0104723838f04fa014472a848d091e393c6dd800f015704846c580998056033c7114051817e391c1b7827d02f602dc6a1805f090a001c07d8e53012a024c28b8051024e04946c58dbb09363d4472790d900a60e6c19a405180be1f7c0554049887e3942003c0511caa03ec72980a9012a02dc05e8d431c06145c0038e4d0132051c0aa814b1b16379402481411ca2138421f83f51d61026605b8d431ca6001c72680511caa02f47018517017e391c07d80a91e4e1ae43bd86fc800f001c72780bf1c8e03ec7298099198a0e8c20690eb07da124c30286010381001e7298441017a380c05b8d4300a2395407d80950baa1dd43b987610ed61ac46e98d8b01c2001c1eb8485090e38146dd40e1816e350c05e8e031ba6362c054809500e603840a3814b09c205046f240519ca602a40978e4f00a6110405b8d43017e391c0288e4d036e392c30085470eea1d84083867f128507063058366836f02f470180bf1c8e017c07d8e53015209f40bd86011f89014605f8e47016e350c729812f1c9e110407d80a9036e387479a80510d7106de20880bf1c8e03ec72982630a92180444b8366834f121408640e1815202546e9807315ce03820abc35306de14bc1c7888a825f04bc05f8e468277110c1b0412f9ca6331404c848d01f60a84300840f1bfa0eb41b3856b0c15044e12f896081f7394c06c84091ca903960278dba81c3362c0248e5081b3394c04084051dee3932052c1551a4a278a040ce5307fe393a03ccde50e3236ea024c147029637940668df4805b19fc7254017813a00b407d80a501b2020402480e1005a08ac8b9807901ca171415082d5002e1a2c30485cb163a149c74585e11b6d0206016808081cb00b404e807901ca03ee0158d5680f301e405d80fa81cb00ac34585c101b2029402480e10456)))) (q (q (q (ReplayFast.packedGroup 6 0x3240008d8b005e394c72a8e51008202bc03986b90ef610fc037845b0942071c72783a3081a1eb2066c0910193394c0008d8b005e000c7268f270d661d8436480c908063954069848101dd03267298e4d000600046c5802f00de032472a80cd1c9e103c246895e819b3c9c3598fb50ec203341ce81070afe0ef2069c0011b1603140638dbb1bca124487b81a71c9d032679386b30d9202bc23f82a500261d9a01ece53015e00046c5802f000600f472a80c91c9a100c23f8f270ece1acc00982308193032400380cf8082229a064c03d1caa17e472980011b1600bc72783fd0882006201ec5f91ca600046c5802f000e03242468e4f007a033622080cc819301bc0648e4f1dee103c4af40cd87f20062064ce53088217e40008d8b005e0ffc00c40918822010a025c3f709ca39542048e5280931a2c40940438082001c02d4035806a0e8c206850107d900d628180350a3639340008d8b090200d42898451008636ec20786788087394c70180b30002362c72680371cce051c0aa81491a8637943619157234a231201acded0312393472a80011b1611fc00180070fca199c4ab851d01762a6c238878b129d00ce2038e54806317141314001812200046a18163002e37b400180311c9a394c0008d4302c6380c0af8de502ee005c289814701660684379877b000e054c01a85051c9d00c672980311c9e11040008d4302c6380c00b85130006051c0598007013239541fe80cc806300046a18043000e229a013c42d0092116a000c0311c9a051c00b8003000e026472a80331ca6012c701815b1ef637941fb840d1c9e009422080951b76121c0be80c9001e00044598277038e250c0138d2e8097394c00b80311c9a00cc00380991caa01bc0a385130006065c28f866d02de012c72783fd0882033606680bf82f21bbc24380bf0dd5012e206804a806300c4019c0af1ca500c60a380170a26001c0198e5502a644747298e4f07ee110401840338066033604a8dba806700cc0a380170a26000c06784871c9e034c0ad80cc81a700cc1db806f028e005c2898003198a37940be80c900e61abc35a86e10de204d437784e11c060594472908c819f00cc0a38e33028e005c28980031df21bc44fa86ef1bca056c70140cd9c0607fc37740bf8eba1b3c1eb80130211012e0258ff100d2033438383a30b8a02fc0af8e191fad02fe0258ff10b8a00ac07e40b78a2e380c2288ee881531b0c21a4093873a1d7c3b087550eea3ab470e82211c8e02d43008546811301d4398897c80eb16041094035800e0fe40a98e4e802b00ac11b811c8007394c00a80030126380c0038cc5006a014400a80030126380c0c381850636246c7c987a911ce00ac2be80a880a3237c7c94035802a024c7018007031206d2013c44f1ca1005600180931c06058c6c58015004e36ec0918e550a36000c0498e0302c600540ae816720a10056001891b07ee024c70181631b1605746f280c702ce051c00a8e4f00a63314014819f06fe0e3411082bb056e392c70e84311cb200d41208e4d03863902014ce0306da00ac727844100a6391c05a86010052395c4a1860b0aee0ab438b871f0f321da42c983030b2900a6723815d1bca01840b3860100520e0c725817f04fa3de2014c6f90721009e0498e0322be146c0498e0322be000c0498e031236005466284130a3a464a00ac00300ce024c701891b081e00ac72a8e1b1b16048c6dd8185002a457c27f811d023200a42f98de6802b000c0498e03000e246c207802b1c36362c72a81231b7600540d78ec509360a2200ac185005600ec48d8067010e3bc4772808b11ce15f40d682368007024c7018189004e36ec00a80031c9a350c0498e03000e014472a81231b163dec1fb840d00ea392c148837f03660c4c39540759c9e121c012804f015e017c0c0910b1cae250c70a8761089101460038003007b026472640278006393400a803d0126380c0c281190042009c08e90f7223e001c0de82211caa00ac3268237036605c468189b7123e23ea01ec0931c0606140018e4d000e00f408b801b114e350c0498e03030a00f47a88d8b005e43cc6f2814f002a045c01080b70036121405780071c9e014c0288e510ada071a028c0931c0606147a88d8b005e43cc6f2814f022e030c013800700ea392c0bf8caf1c820a34028407585220bfa01ec0150126380c012803d1cea13f4044403d804a350c0018e4d002a00f403a81471b1600bc16f84850126380c0c287cb05ba02fc1d1804104e502fe72783ff038e39440208d4e80eb362c16f82fd0126380c0c28007198a06cc1b6837f1c961f2c89c82dd1bca053c7d78e41051a091487d85bd0d8d00f60018e4d0056040a00ace47000639340498e03000e00ac00a81bd1caa430401e8dbb0246362c07c80931c06000c72681bd1caa10347278487088218046a181470f5e006201ec0031c9a001c860840d1c9e11047238601044e010400a802b1a86040c6c5802f007a15240f389bb01a637940a78018807f130c414403d8126380c0c280031c9a001c860840d1c9e11047238601044e010400a8d43015e00f40da81b30a260db469d87790d42458c1578e41048e07e201ecd430006393401580072182040c6c5802f081a393c2208e470c0200540a38019815e0f840394015800e0fdc8604003880a350c01980030032) (ReplayFast.packedGroup 6 0x380c0008d8b00d205748858d431c8e00bc056402d8012380c0c480071a8a39040008d8b018a354c016403b9c9e003c72883a1088a36ec013894307b900d60048e030312001c0dc851b1ca60ff472a4033801e39447278dbb004e0e8422283dd0002362c001800713ea04546f28e4b00d233544a140278002362c0078e51074211140048e030006001c662875f0ec61dac77c8419021627d408a859905fa3794725806919aa21740028df9070619f40a64009801e3944004843f1ca5002600483f7006600d472a8407001300046c580271cae001c0368e4b00f2002401d8bd11a8a063c6f28149018e064c6dd817b006a39540018e530096145c2d38d43017e393403a8e4e801300d472a80011b16013c00480531b76393c0258d4300ea393423f808a8077009c72b845500da392c0bd80351caa003c72880650002362c0038f9d0d42012c6a180670076010c0a38149010e3794123818f014e0a4c7d18e46808705ec0078e5100ca1e8c3758003092a394a013c0270096350a019c0431c99009e03880331c9a01b4725828b006a395403a8e4f00a6394c0078e5100ca02cc28b802722f101d6206891a806700d472a80011b1611fc03a804f001236ec019808b801e39441cf80011b1600dc00183bb0ea61d643a886cb082e03bc270814702923e346f24033806a00ca03ac0351caa101c01a8e5500da392c03a80798166394a03ac00f1ca201940bd828b073e00046c5847f006e1afc7da83ba804f1dec013406d806a395472980070096350c0338cd51cae01c4059851700da393c0078e51074217ec70387610eea210a036c00700ce335472b8195001e3944228806d014e387c13b82911c82391c22f85ff0ef20d343c48e4d0ba20e8c206871a80e30fdc48d406d801e001c37c81951c3e217201ac0d90069012e000809b1b1500d60038099001e394400c8e4f088a0e8401a8e4d00961dcc03683d900a6019472980b3229201c435e817702f201e2038c5f90aaa00046c58037001e394413b85cf1cae11542fb859904c614fc3b6406d806a003c72880191c9e0e843af804b8eaa00046c580370b3e0ef201ac0191c9e003c72880011b160fdc208804b006a12142479133011636ea025c0011b161044726803707ee003c72880191c9e0e8422280030a26134c72980b308b61dd43b08fb5020e0ef45558074806b0064726800f1ca2394c05983f71c9e00d46f2818f007a151c3ba87730ec21dac0838eb11286138483f403d804a001c30085fb1c8e3bb472b4035804a003c7288e53016600046c580370742111402980650006001c06381490026350c01e81e1027600d47238e571c3a0a4c66a8dc90a86392c3a9876d195e1a5c2cc8e41037e096c11f403d829205dc05987770de214540d04035801e39440f082211c8d0066207848d006a348c24684d4801f00046c580711c06003c04d8d42801f003c72789370031003e0388e031ca600046c58003001e37940308177029200f4025844d00da001c13b80a7032a392c1458bd104fa395c72385a904b60fbc11f404b8002362c0388e03001e37940a4817700c21134729804b00da000c0038d6f007a09dc05381951c960a2c5e88e570b523b1a01ec44100a602cc28a8558801f1134729804b1c9a0fe422080711c0602cc217801900da000c0038cc5031e029c13b803d02c219d428c8295090a123c6dd8179001d022e77d89e280e3394c0388d430096393400c806d000e00ec02d83f7081e393c029839d0882024c1ec8943089e0694725808b1c8e180413e9137048e233c6f2817f0149022e036910a80e73934049810c80e3012c72680011b1601c424280731c9e394c00980af021a11041fc8147029e1d846f287751f9e0a7a039c019091a01c60008d8b00e2023400c404b8122006600c8d43018602140008d8b1caa10b4726847f006e394c201842f00963794063800300e6387404582a50d9a1d6c2a183c0811700046c581491c0606240008d8b0292380c70e8e551c9a11fc00385530116150c6048b29017604c47868bee80e700646a180c3010a00046c5842f009637940038cc504c201cc0a490011c0501ce72380191a86394c30080c3010a00046c58e55085a393423f800700e6275c70182a705862f0c17f40c38032350c2168e4d085e001c662803b010e051c0398e031bc6147400b40738002362c72a804b1bca031c0bb85a71ca5012e274818f0096394c72a80191a8613a42168e4d0002362c23f803700e636ec689815d1c06145c09c409b82aa004a039c4e9028901c66f2814f0025012e0a38142807b13a468940198002362c0ac8013802600046c58019018a36ec0638de5018600f47298003000e088472386011cc6062c87b81170c9601344c340138002362c00c80c51b76031c6f28069007a01bc0038e1d0026091c48f824f1c8e0a34166809b21ed004e0008d8b0032031c6f280c51b76004c0648e53015e00bc03886b30ec21f241fb840d1c9e43dc2428dea8033394c06480cd1caa034c025803d008200642068dcf06ce10ac7f88d890442180472340199ca6393c22080cd1caa034c02580af0002362c0178003000e01cc00c86b30d721d84364877b01de116c2ea84a11c060f6c17f860112860a4c723404b87fa012c72740d3819a395472980af0002362c017800300e61acc36480ef0812)) (q (ReplayFast.packedGroup 6 0x9341278cce819f32dc1258cb8819b01ec64340c98cd219c41ca8700807f022401f81cf010e031e2bf85d28137026c74286011d4d026e2fd85fd1d01018e6a0806680c3256c616405f8036413202ec6730862464423481728067031c02680c700ba018404d874b00be018c1b883530192220c34285db0e6600cc162858110f90326063805d00c2017c1b6858b0b0a21f416281c50755018e02f805d018e0a8469088830546162c4138f5b10f9018604d872d00be031c02e8063019218fc891917303f60a84030802b1a42469442a85850589018603180c700ba03240308f6f03ae026c31f917305421cb489181fb06da196c1b440c980be031c0308063005620ec7b781d703223764433409b8036033202ec05d00bf02ec063405d9ae2017c0eb805c80bf032401580d280bb0324063809b00be2344213802b10aa006c02e80610656195458d88331a26076c6ef405f8192033c02f40d390aa01840318f6f1105017e0158855018e01342d7886b03ae07b402f8832819f054404d40c9818e026c0268427003602ec06980c91179017e02f8063019d034e0638585058a071404d80c70176161400782c4819b00ac39b8edd01a63c2c06640d38e6e21d47858edc819b13bc43c40c989de13c42dd88a50c6a04f4404409b818e013406682e310be031c069888f01361ce406440d38322031a067cc8d1fe9031e00d80c7019e203c2778808819f13c427b889c819321047858870818f031c00b80c909f6231a064c0c9018f031c00b40cd80562102063c6330d1a2364066802b1dc2031c704868d019d031e06384ef09f62122063c0d301d213bc06384fb10f1034e02f80630fc21f4c3ed8f0b0e761c4c7718ce90fd63cb43f940cf911a1f8c44c88751e161ce4397895320062182066c0170d2a03346f884d30dd2033c06980d5105620843e980e9018e209a06ac63311b1034e00b80cd01a6033c34e84f70ff5034e00b80cd1be2134c374884501aa1f8a067cdf109a61ba406988450fc6033c06ac80901c6031c43a40cf9be2134c37480d3108a1a541a48fab0b7622a445580cf1149034e6f884d30dd2213427b869501a61f3c1a48fab0b7622a43f780cf0fd5034e27b805f00c603a412a80e9018e200c33d887c819b033440e84f7116903360668017116a13bc17588c6819b20dc06688dd002e017c031802b10b2034c387872104a60a84700832b0fee21b484a88b481a701847c18959110d033e02f80630e11033641b801700be018c25b88d30056008c42c906310d9032627788b4818f356478540c5991e32142ff8c92818703e42be80bf990e19d205bc1891dd502ce73a86a2815f10741ba40ad815e162c05684be815f02bc1948105185102be2c08585065202b608285aa800f0224015800701d201b60368331236e06442c28c02811302244bf89770b16174a055c5e7014e1a04148860c814b0a4c294409d869e38c204dcf1901063fd2049c92309de006c4924091812624ec04e84ef01210206295808081331a0c136826281270d9c0288262812313ec49f408d820a35aa045cf7f0951021e43982f8806700cc6ec40138c9216e4099801281031924693854e80f307ac89740759abe20b487c4073878a22842c6830880e3241450780e9147501b602691b680d336c4241406780560ce2025c5850b120d9a01ecd5f1895005600a803d009601966a084d3002d012e4838065121a00542c3804b121d01962c680148097012c02bce09002d00f601e891280a7134c6f840519e5a005a025c909040202e42e28d890d1a17c440940438046005a01ec5910b0a162c483890f1efe243201dc4f717ed00de4b58bf709762f1201ac2151a4d00ce2db8259225d00be28183a8805b453c83e811a805323cc3864027923615a2007c13f001d00864188a92803713ec00b4015802a244200cc5c10c1900561e18913002e170426886330fae1cfc2f285030d51004e295854b06ba2402007c52b0b7207d4734854c80130d3c04280571111001e423835e8007254c7468db48003001c00480cf002639547298009001e39440008d8b0006393401b839f080611fc1dd88eb0ea61d6427087510f0e1d042cc80bb0996131c2898485016d004e00c8009801e394400d8e4f010244cc3b187870ebe1dac00985130742111400180091caa13241d380ba80130024701801b1c9e394c0de8072802700840048e03028e004c6a180671ca6009c0c28003198a00a405a8e471236457c885819f071a0b247fc80151cae197c2e28d4a805300247018027001e394400d8e4f22661d843ba8e53030a111401e845c8043009c0048e031dca394c00d80091c06009c0c28e4f001e39440038cc50a2601446a180af07fe0c3200dc01b090a00247018027030a00040038f110042035c06a801501b9006e0a384850012380c01381850002001c662811d023237ec010801b00b608dc8af80290a3a104c00991931a8500a6004851b1c05009e0078e511c9e0e8422280091c06001c6dd8027090a121c72a81890a363ffc0dd8147005a019c48d83f7005608dc72980290a1e02aa016c0131a85009e727800f1ca236ec01380330da21dac57384e10dae1d1435886e3226600247018007031200ec6a28e41005a00d433f8e4b005e344c6f2402f85060db40be833b06b100b60a3802f005a3792017c1470012) (ReplayFast.packedGroup 6 0x12c1d58c46808b013405d8019001e13bc022852d075601da022c04d01760064007802b0092159c56e8a33180e2a34151865b003201b48d2834503f60d4c06e40119d46004404b807d09fe0a5c46584da8033010c28080bb1046006201ec04d01ee13ec01e8892803316ec34385db0032140c16580aa807b1a1c454800f0896013407b84fb007a224a021c0450086005c03484fb0056191c85b4069802e011402184fb0ca600ac03481911a8d01a6015864f002e010c0228f2d004213ec2778585153d01160508043002e1a1c27d86530c9e1944312861d00d2239406d8f2d008a0204041804b00d6230439184ef00fd011624f84b90a3e0f242b2804505b1036e00b806909f6194c3288191155201a4329801709f606440808069008612943298017014218e427d819101b636bc3e2874f0f761c943de87370b323e64076871d104a370c119912281b7003c27d895c80d303cc3128d93002e03cc05086470ca213ec81380430ca6017c3cd80e900d2036c1db84830f021ca484a899080d3075c03483b7153503ce0508d710c8e193c079808e8143191c3278017008613ec05d80a10ba603cc13185831c9103ce00b84fb00860fdc073c4ef0011028600b8f2d09f6191c17d86470c9e174c00b84fb0142161c00440a189de010e00b86470c9e010c79680a10ba630542c384dd175d028600b80431e5a193c31280779b26221402585911819010e00b868709f6191c30e804300ee236445840778c8e193c02185d3002e13ec5fb865315ca19445f5802b152a302429187d90e423fea021c6530ca206444ad8653001e06440158a8d15ba012431c865d1f32366c3de87c50e6e1d3c59487bf06aa370c4e885df1465003e021868904da02ec02182f50086376402181e70142010c00783b51d4611cc767400f876a010c007852d0b8a01dc31a865b005618c417081cb20c2139c05084ff09be450a050c043003601dc050912f0a5a1714830865b0d12005c28181f103620f8a03bc0430b8a18942a580430ca61a244548839078e01dc2eb8651003600ac76780f911ea344c88040778086189446a4043802e140c02181af00361a24073850100ed039e1c5836301ce01f4795404381e6010c05d40f38036109c44940ef8056083c2144077869205d41c980770ac103b60768d9a81d743547f9406b802e13ec4f940658092018c0268b7680c73584024c04900ca2d645ba80630b0e2dc2031c06316ee01245ba80650b222d62031c063009203ac5ba4063838a350402b8065158a01245ba806309ad01960358b7700ca005c85780818c4a364a035c06b00cb01945bb819116dd012600b89ed1e5a2dbc50f802b14ea02045bb804916e2148c8038ac51c123fdc5b487210fb213ec5b5408196de01242c08b708093012429e8b768093005c024822505e5018e17e80810f52134c0314081925e2da40158a75143e13ec0b4892d01de1c847fb8ff516de075c6918b590b0e2dc410e808081df191440540eb96de005c856858d16b1039627f8016806700cc7bc40e180660d9206cc0330a6d03360668cec81ab1404288403b8076034e0958016818f06644ed408597ea00ec621802b15460bbc00b8e090bae30745c28b3d05a625a48a6872d12a6130457a403b801200ac01d8aa317ea0bbc00b8e0909da307452084a303b6185c4b4403b8b1a0026004803b010a31341b390ad187a13cc5fa40859ae21704004803b00a2098c03288c90d0a005c45881ef0a063bba01dc085078600ea042c08500d60d9a042c5c5010a1ed41918a6f1ae20eca042cf2d0c4d00ee2b38c42801300ec00488e703d200f45dd84f5138101fe7fa8814807b1a1c13640098076002401e80d50b162cec5c08bef09ee2794079804d15dd00f606a860f0caa109c06c4009807600240698017050222c2004c0d3178a00ec06a803d170e01fc0eb8b3f001205b4458400981ca2e1c03f81d7167e037c0638229001216f413a808501c227aa004c8c905420af48b98af7002230fc27a89eb00121cd447140e581c2346a063cf5b188a16f424580c680ff03ac7ad8c450b322e1c12387210e4a3e0c2bf85d3234e258c57b8c1f167e19143d5403d81a600ec06a8c4b007a311403f852517ee13dc4f5808501ca03ae7ca8b3e81cb1c9c3c7870b0a8901fe06981d701ca22c42e4802b069e36fc042807f051a043c21b82ff0351039606981d7111222c201ec1e9116100ee01d803c81bb1ee482c403d81a6035401e80e501ba290c6228b3f170e076c1518e73035615fc57b8c4b234e174a072c0d301aa00f406e858b009a02ec2c283ab1881037636281d700d6290c59f8b87054606ac8948c4a807b034c06a8bc5144a2d7458c82a3007a075c739804d159900f60698bc50b5e098a01dc0d501a600ec1d885d704c500ee01e85d701ba00ec4f540e181d62fda06ec06b007b00f462288bf01b22c6c4a489e50ce2082427a8c3681b32594577832117dd00f601e842715ee0b4452186891fee15fc39387210ba61e7c7c1864f05da312c03a8b3e807b3b642e5858b14862cfc0ed8f950afe1c9c2e9879f233a00f206bc99309ee2a2206ac02b01a62a94540802b0b16161454e8f7f153d034e032868300562a045d180d320062b3449f909509e61c845dd87251c1216c44a98b1881a7191c43d8b5c80d70f2403540cf819e))) (q (q (ReplayFast.packedGroup 6 0x31463f8fed191100763198e2d000218d430f861d0c660082005c0010c6a187c30e8633001600740268021811e15d410e8cec803b000401686690cde18240058ca1005a337c0008d010c6a187431986210bfa007467c849d203e156c2e980ad0ac50076005801d1966062405e86330c6e0004680802d19be17f401080250c6a103422880a7007a001c0448ced025a088c36d86df0052184c3f8403d8002187c30e9118803b00040058d01005a337c1fb8ca1009e05e406c8cfc801b00642e9400b800200b431a86690c6619bc0058609203e00741fb8411002e144c266851b0112010402285fd001a00f46554045805a18d43198c9719ba02b4019c55b0ba5003602080331932327464f821d001a3252019c6330c6a022405680330ba6156c6784041800200b46708cff194633bc65a8cfb016a11040bc821d22fa333201eccb1195a32a4220839d0ab6088c0238a4c8067013c2fe827f016205e40708cf7088600ca00ec001203e00b433786690c1218d4319808e801719bc2078ef709ca10ca000c0010446007401e802d0cd219bc308840f0002002c31a861f0c3a18cc020403d801600f4000802d0c6a187c30e86690c6619bc3088041843a15e4003403d8016007400c840d0052010401686690cde1844319847f007a305465c86011981010601686690cde184400c8cdb19e618046d0403d8c6a18cc23f8543181100a601686690cde184431a863319be0104661400b803a0064000802d0c6a19a4319866f001608740148cdf198600f42068611008333f467a86010a8631b201ecccb0c3e18743198cf90af200f2014c00b003a104433780290c6e025407c806b0073058c21d40298002087400e80190c3e18743198c91081e1fe401c85d2801700a4005801d0ce218dc02c8001043a457406580f9145a15a4337802d04ea18743118633031233546a28325008a1c042f68850801719bc0168671005209d400e8019000218d430f86330016214447d821d0eae41ac52a40298c66006402f8635005201040248c7f0a86302404384a709fe0182024c6371c36025403540418c6e322470d80951956049464d40298002087424f801d003200b431a861f0c3a19a4319866f0c6e10343088579007e174c28f8e1b0071002e0168c7f190a093c005401d803a00c400c8001005a18d433886690c6619bc31b82231236009c13a88f3009200a463f8c85049e01b4286898e803b0064000802d0ce218cc3378637017a088c7bd805b12360074020827500da01c40228299047e16a421c406d8cde00b433882750c6a18cc63f8c851912002c2a1824f14a101ae000802d0c3a188c33f8bd301910006000801680d318d41f240018c6a33ac0008031080a0ffc67283e519cd00060168cd919d6013428986350c661804034840f0822339c672800d0002085c65d8543003231b2034c02d19b233ac3008025009a187431186710cd218cc337851f0aa233b405e8cd5016e0e44671829d063a358c05d82f1040901360168ab0809318dc07c40478a86329a022c02d019e31e463a824918ed00f62af85d28073322c2af8c80805b0894675802d01ca00f4022822508a600e40248030808b00b40268cf70442011c022404d805a00c41ff804c807b086c034802d01ca18d433486330cde00f41f9808e807b01a401e802d006218d4319808f106a0afc2e9858f149d01a630f861d043615d201ec221007a01361128cea807b00f40268047805a0394337806918d2011c2194069844a339c016806787fe00c2026c02d0c6a19bc63e804d18f610dc1d2804107a10136016804b880a00c201ec03d00de091c0254045806218d43378cf7080a0114678404b805a18d430f861d0c660134025821b0af2428c047404d805a03943378a02809700b429a90fa807b01bc01686350cde00f4022ced10a6a010423d403d80de00b401880e50cde00f450183fb197e0934669403d997a0934668402d804a089401e86330c6e039431a861f0c3a086c11080011976012c673855f0af2174c035802d0c7600544bb854112a100b631a86710c66174c03584b1009a33b4022802d0822326467281050a862c0a025c6690c66103c18f8cec807b187c30e80c100d200f402583e7043615e2025c0c100ce18cc034804b017600f42e9806d04360002036c55f0aba339c2298cee807b00f405340698c3a19a405180b28097187c33790fd0182012c05340678c6608641c4806700d2030430e86230e56397c0758187064901a630e86690a0202ca025c61f0cde15ca024c40519c9011631a86710cd218cc3378637018500f630e866905220a4c34040358032017a018c04504c600f432480170d1a198470480311b1200d44344045802e011427d87ec808b00f440c8045013200f2022c03d1ac2011400b84fb1e7e0022022c02b009200f4131806d0062348c0288367009629cc151886f008a2242025c03d00da012c00b806900c501b600b8b1500d313ec073404b807a098c0288367054600c4691809106aa21bc02283710e961c8c84a8baa809300c401e8a1114b2098c028809106ce348c55e804515a6149c2e685b501d22b2a022c52d10b500f600c8017175e13bc27d8bc48033005c026803d008a006434380bb013a003c11c81110cb613fc033808911ea02b464c40458032013402284fb00120fdc05d800f0b22) (ReplayFast.packedGroup 6 0x462e280111195005600b8019000d002e00a800b0bda06541408349035e006c2808b5e802b005416382bb0a022d7c27f803b005d005600a85030a02158200ac2b7058e0aec164809f235a2d7c01181d0801700dc029833700560074700827b0016005200ecdf1099e014c42983370056007407c803d1b3a43146cf80671b4500f60258da2803b000401b80df003a21fc7d2402d89fe00b201dc657041900de00b84fb006d00a60ed8f950e4e1c843cf8f8305a601d200cc4ef0051001600c8004807300641ef4037803222c2019c019116d00c600c8bea8053006454a402780322b92012c0191475008600c8b30803f006460a401b89f601f4466400f802e006427d8e3a801719cc0d78026800b006c4cb40019a82146c3468001012e458400280011a82134c280802509f6002c7c9843a8017025c2dd80a90852007c02d40059a82134c28d802b000a19cc0134005800a3504269891b0875001600080970d1a350428d916080033504269881f0a36140428184fb0c8e00ac053800100fa00a402e843721660e94007816b0042383c002852d0015003e3c98e230a5a003a014c07d086a30e479d8fb90b763bca000cd231a8200ac01980f909a6207c2818501014e00c401284fb025600dc2dd891b044a088c0008535047e00a2000c64709f63504269850100661a34801881f0a06029c01b85bb000202a201bc91b00aa255421d40339a82134c27d85c51a46246c1118dd9216500a6039819c804b00941118d22804b009415e80250a0226340528503014d0096323802504d63824014802d89f6140c06a4029804a13ec856810f00aa1a342e4826d086e42cc21183d0804b3504269891a804305ac768828e801313ec004400789f6001a000c00101dd00760008ec8802b00041bc401380022362008c0011bc5003e00080d080170004318400989de001e00b80090062002c003800f00a22e14008858717050046008868d000e002c499801d158e22ec0158e09093e29dc031803716f1003e0058007001e2e02005c819002100261fb8008800f00ac00380150022003c54e80511546007452e80170d1a00940058813038a004c5048891054621bc534400b800e002c018800f153a01440108aa2804b0044003800f153a014455180170d1a002c01888bb0043161c54f4015802238240038a89000e4082005c01100ae001c0078a9d0d8a001c54b801d14ba003c54e8011151201445518015020a129c00b800b0f52134c504821f11ea371a007c03b0021001e00880070d060074014800f004a044450a400f804200440148051010a003c00e8d41093e1a0c00482a3002e13fc016886f006500de07485d880672ccc59282d70bb100b61fb80110b8a02e446b802c8053004401d801d00522bba010c01100760074004802515de00845798715005b161c5784025804a00a6008803b001e002400b8bef1c1203a425d8c191f8e0b9a007c011005223f401d801d12ca245c0288085054600b400781d71ce6024a016c8fd10de024a014c011000e00ec341811112c9009600b801105c6001c0128d411a46088c28d8dd91236009c33990b2804b00442698dd6803b3584008c019000200ac552800907ee001c5fb805f006e005c34388d9148600446268f2d210a3112008c001000e005c34388d9148600ac552805f17ee03a459f8f050e4e1e7c004858d188a175c5c3801d15ee004462584ff0b4a022c2e9401d85460d544378e732072075c00e8c44800f001c42b402195de014457a4007800e0022005c4d30d1a171c0f68db2800f00ac44f80071162002c00b851306b613148878eda8017001c01580170a26264c4f5835b098a19743de877d0042002c4e6857b1e6e075c30c848307721e0c4f2402193ce001c2c489ea800f001c01089e7004a2794028858713d1009600380210b06279a010c025002e1a3445d400789ee00ac07c802101c6009400b800700ca06647048be1095e36946c0832f1782023456c4025802e133c01280290042002c24f802d033203c46b082e7134500b600383328053001c0638b78804b005c26780af000e00ac00b84cf01f200840058025093e0cbc01486db025204141ab402980161c8c12e402587ee35ec5de81bd1dfa38fc29940218056035a00ec5af1bb2312a007c9651bb2259a005c0e301d22732003c00f103222c2000c01d0042002c24f80010c3e19c433486330c6e001c07c8a2d0826009483883e7007a0c7c6978288804b000401686690cde183400586350c6600fc005849f000e008431b80f90cd219bc01c851e800f0074000802d0c6619a4337860d001600942428539018a03d424f82890aa20164010863508261144053803d000d009600e802107ee002c24f8001005a01ec0668c9319120314111821d18fe0fac6404021803a0004206901f0016127c30e86330c420084242849d00f602546498c8b040a00ca010c01d0002103480f802d0cde19a4304800b0c6614e427c8835043a026a00ec04d003a000431a861f0c3a18cc047821d0ae90076018800b003a1004673401d8062002c034840719c9002e000802d0cd219bc304800b000218d430f861d0c660074010809519da324410e8575000d0086012822300410096000840f203e18d433886690c6619bc0038095017d0086000840f203e104401686350c66001c10e8095106a)) (q (ReplayFast.packedGroup 2 0x7c0088043000600142bf8029001a0bb4007400380ca1a1c0098033090a00d426e84db052e025c281802501a6007c151802100661a1c021802d00f2003c01c80031cca009c14988948023121401a80d3093e0a2429c879b094e1a1c28f8037032e06bc0098065004a37a43a58723002200140ed8f950041) (ReplayFast.packedGroup 1 0x5c000802b002a005c001800901ca00c2001c0170016001c2778687006e004c010802501a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28790 : (runProg 6 (evenMask 217) (s28790,get4 s28790 0) p28790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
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
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h76 h84 h93 h102 h104 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),Z5054,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1826 52),(R Z5772 u106 106),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 Z2897 52),Z7405,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4404 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),Z5355,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z2154 46),Z6118,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7692 u28 28) u104 104),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z493,(R Z4780 u76 76),Z493,Z493⟩,⟨(R Z1362 u28 28),Z5492,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z6698,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3505⟩,⟨⟨(R u7 Z722 7),(R Z4896 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1641,Z5626,Z1641,Z1641⟩,⟨(R u52 Z2668 52),Z7078,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4191,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5240,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u102 Z1902 102),Z5796,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2952 121),Z7501,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4564 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5393,Z1182,Z1182⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4811 u76 76),Z547,Z547⟩,⟨Z1391,(R Z5529 u93 93),Z1391,Z1391⟩,⟨Z2507,Z6901,Z2507,Z2507⟩,Z3563⟩,⟨⟨Z780,(R Z4956 u106 106),Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5663 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7131 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4263,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1073 u93 93),Z5289,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1984 7),Z5823,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z7568 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,(R Z5423 u93 93),Z1222,Z1222⟩,⟨Z2260,(R Z6382 u104 104),Z2260,Z2260⟩,Z3386⟩,⟨⟨Z647,(R Z4842 u76 76),Z647,Z647⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5566 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u52 Z2564 52),Z6959,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3609⟩,⟨⟨(R u1 Z814 1),Z4994,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u38 38),Z5683,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7232,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4331 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,Z5322,Z1114,Z1114⟩,⟨(R Z2056 u38 38),Z5850,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3119 u116 116),Z7634,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z443,Z4724,Z443,Z443⟩,⟨(R Z1282 u93 93),(R Z5469 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,Z3441⟩,⟨⟨Z686,(R Z4874 u76 76),Z686,Z686⟩,⟨(R u127 Z1586 127),Z5592,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2632,Z7037,Z2632,Z2632⟩,Z3645⟩,⟨⟨(R Z887 u20 20),Z5026,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1793,(R Z5753 u106 106),Z1793,Z1793⟩,⟨(R u127 Z2856 127),Z7314,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4083 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z948 84),Z5200,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1835 52),(R Z5777 u106 106),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2926 u116 116),Z7438,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4416 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z5374 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u47 47),Z6138,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7712,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z515,(R (R Z4789 u76 76) u106 106),Z515,Z515⟩,⟨(R Z1366 u28 28),Z5500,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6887,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3521⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4927 u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1649,Z5632,Z1649,Z1649⟩,⟨(R u52 Z2674 52),Z7095,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4200 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5253,Z1023,Z1023⟩,⟨Z1923,Z5802,Z1923,Z1923⟩,⟨(R u121 Z2957 121),Z7508,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R Z4571 u106 106),Z334,Z334⟩,⟨(R Z1205 u20 20),Z5398,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2248,(R Z6310 u28 28),Z2248,Z2248⟩,⟨Z3337,(R Z7765 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4823 u76 76) u93 93),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1422 84),(R (R Z5545 u93 93) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2524 57),Z6918,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3570⟩,⟨⟨Z788,Z4961,Z788,Z788⟩,⟨(R u65 Z1695 65),(R Z5667 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2761,(R Z7158 u104 104),Z2761,Z2761⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4283,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5294,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5830,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7582,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1226 84),Z5436,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2267,Z6426,Z2267,Z2267⟩,Z3415⟩,⟨⟨Z653,(R (R Z4859 u76 76) u106 106),Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5570 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2605,(R Z6972 u28 28),Z2605,Z2605⟩,Z3614⟩,⟨⟨(R u65 Z843 65),Z5000,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1750 102),Z5688,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7248 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4356,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5332 u93 93),Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z5857,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z7646 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z456,(R Z4744 u76 76),Z456,Z456⟩,⟨(R (R Z1312 u28 28) u58 58),Z5476,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u111 Z2336 111),(R Z6546 u28 28),(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3447⟩,⟨⟨Z695,(R Z4880 u76 76),Z695,Z695⟩,⟨(R u127 Z1598 127),(R Z5608 u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2655,Z7047,Z2655,Z2655⟩,Z3661⟩,⟨⟨Z897,Z5033,Z897,Z897⟩,⟨Z1799,(R Z5758 u106 106),Z1799,Z1799⟩,⟨(R u127 Z2862 127),Z7332,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u67 67),Z5210,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u68 Z1859 68),(R Z5783 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7469 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4464,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),(R Z5378 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2224,Z6154,Z2224,Z2224⟩,⟨(R u126 Z3304 126),(R Z7735 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z531,(R Z4796 u76 76),Z531,Z531⟩,⟨Z1373,(R (R Z5511 u93 93) u106 106),Z1373,Z1373⟩,⟨(R u111 Z2449 111),(R Z6891 u28 28),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3530⟩,⟨⟨(R u71 Z748 71),(R Z4942 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,Z5636,Z1654,Z1654⟩,⟨(R u52 Z2683 52),Z7107,(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4236,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1046,(R Z5270 u106 106),Z1046,Z1046⟩,⟨(R u102 Z1969 102),Z5809,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7522 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4579 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),Z5403,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2252,(R Z6330 u104 104),Z2252,Z2252⟩,⟨Z3373,(R Z7818 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z609,(R Z4829 u76 76),Z609,Z609⟩,⟨(R u84 Z1431 84),(R (R Z5549 u93 93) u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),Z6928,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3577⟩,⟨⟨Z804,(R Z4971 u93 93),Z804,Z804⟩,⟨(R u65 Z1703 65),Z5672,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2769 u125 125),Z7176,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5301,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5839,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7591 u28 28),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4683,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),Z5449,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2276,Z6462,Z2276,Z2276⟩,Z3424⟩,⟨⟨(R u46 Z659 46),(R (R Z4863 u76 76) u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1547 u93 93),(R Z5578 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2611,Z6983,Z2611,Z2611⟩,Z3620⟩,⟨⟨(R u65 Z854 65),(R Z5015 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u106 106),Z5693,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2848,Z7293,Z2848,Z2848⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4371 u93 93),Z268,Z268⟩,⟨Z1126,(R Z5337 u93 93),Z1126,Z1126⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3206 126),Z7667,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z472,(R Z4748 u76 76),Z472,Z472⟩,⟨Z1328,Z5483,Z1328,Z1328⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6602,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3472⟩,⟨⟨(R Z703 u110 110),(R Z4885 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5612 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,Z7057,Z2659,Z2659⟩,Z3689⟩,⟨⟨(R u84 Z905 84),Z5038,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1815 u67 67),(R Z5763 u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u127 Z2866 127),Z7347,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4036 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4108,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R Z5223 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1894 u38 38),Z5790,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),(R Z7479 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4555 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5387,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 Z2232 111),(R Z6194 u28 28),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3318,(R Z7748 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4806 u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1386,(R Z5524 u93 93),Z1386,Z1386⟩,⟨(R u111 Z2486 111),Z6895,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3546⟩,⟨⟨Z770,Z4947,Z770,Z770⟩,⟨Z1658,Z5644,Z1658,Z1658⟩,⟨Z2719,Z7114,Z2719,Z2719⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4248,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1056,(R Z5274 u106 106),Z1056,Z1056⟩,⟨(R (R u102 Z1975 102) u110 110),Z5818,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,(R Z7552 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),Z4592,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1215 84),Z5410,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2256,Z6358,Z2256,Z2256⟩,Z3380⟩,⟨⟨Z626,(R Z4836 u76 76),Z626,Z626⟩,⟨(R Z1443 u76 76),(R Z5559 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 Z2550 121),Z6942,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3593⟩,⟨⟨Z808,Z4984,Z808,Z808⟩,⟨Z1726,Z5678,Z1726,Z1726⟩,⟨(R u126 Z2803 126),Z7209,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4307,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1103,Z5315,Z1103,Z1103⟩,⟨(R Z2051 u38 38),Z5844,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u121 Z3060 121),Z7599,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4704,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5465 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6494 u28 28),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3430⟩,⟨⟨(R u46 Z670 46),(R Z4869 u76 76),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1577 u63 63),(R Z5588 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u52 Z2617 52),(R Z6995 u28 28),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3637⟩,⟨⟨Z873,(R Z5019 u106 106),Z873,Z873⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨Z2852,Z7303,Z2852,Z2852⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4391 u93 93),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z2143 46),Z6058,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u127 Z3246 127),Z7677,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z4774 u76 76) u106 106),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1339,Z5488,Z1339,Z1339⟩,⟨(R u111 Z2428 111),Z6638,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3498⟩,⟨⟨(R u7 Z710 7),(R Z4890 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1634,Z5617,Z1634,Z1634⟩,⟨(R Z2663 u116 116),Z7070,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3694⟩,⟨⟨Z915,Z5044,Z915,Z915⟩,⟨Z1819,(R Z5768 u106 106),Z1819,Z1819⟩,⟨Z2878,Z7364,Z2878,Z2878⟩,(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4067 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z943,(R Z5194 u93 93),Z943,Z943⟩,⟨Z1829,(R Z5774 u106 106),Z1829,Z1829⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7413 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4411 u93 93),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),Z5356,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2160 u58 58),Z6122,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7693 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z496,(R Z4781 u76 76),Z496,Z496⟩,⟨(R Z1363 u28 28),Z5494,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6884,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3506⟩,⟨⟨(R u71 Z733 71),(R Z4898 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,Z5627,Z1642,Z1642⟩,⟨(R u52 Z2669 52),Z7083,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4192,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5248 u106 106),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u102 Z1903 102),Z5797,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2953 121),(R Z7502 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4565 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1197,Z5394,Z1197,Z1197⟩,⟨Z2244,Z6230,Z2244,Z2244⟩,⟨Z3328,(R Z7758 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z550,(R (R (R Z4816 u76 76) u93 93) u106 106),Z550,Z550⟩,⟨Z1392,(R Z5530 u93 93),Z1392,Z1392⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨Z782,Z4958,Z782,Z782⟩,⟨(R u65 Z1689 65),(R Z5664 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2748,(R (R Z7132 u28 28) u104 104),Z2748,Z2748⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4268,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u93 93),Z5290,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1987 7),Z5825,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3033 57),Z7572,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4636,Z387,Z387⟩,⟨Z1223,(R Z5424 u93 93),Z1223,Z1223⟩,⟨Z2261,Z6386,Z2261,Z2261⟩,Z3388⟩,⟨⟨(R Z649 u93 93),(R Z4844 u76 76),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5567 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2576 52),(R Z6961 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3610⟩,⟨⟨(R u1 Z817 1),Z4995,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1739 102),Z5684,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u126 Z2813 126),Z7234,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4332 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,Z5324,Z1116,Z1116⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z3120,Z7637,Z3120,Z3120⟩⟩,⟨⟨Z452,(R Z4739 u76 76),Z452,Z452⟩,⟨Z1288,(R Z5470 u106 106),Z1288,Z1288⟩,⟨(R u46 Z2304 46),(R Z6534 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3443⟩,⟨⟨Z689,(R Z4876 u76 76),Z689,Z689⟩,⟨(R u127 Z1588 127),Z5593,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2639,Z7038,Z2639,Z2639⟩,Z3647⟩,⟨⟨(R Z888 u20 20),Z5029,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1794,(R Z5754 u106 106),Z1794,Z1794⟩,⟨Z2858,Z7320,Z2858,Z2858⟩,(R (R Z4011 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4084 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),Z5201,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1846,(R Z5779 u106 106),Z1846,Z1846⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7447 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4423,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),(R Z5375 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u47 47),Z6142,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 Z3301 126),(R Z7718 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z517,(R Z4792 u76 76),Z517,Z517⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u127 (R u111 Z2443 111) 127),Z6888,(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3522⟩,⟨⟨(R u71 Z742 71),Z4929,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,Z5633,Z1651,Z1651⟩,⟨(R u52 Z2677 52),(R Z7097 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4215 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5255,Z1032,Z1032⟩,⟨(R u102 Z1956 102),Z5804,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2961 121),Z7513,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4575 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z5399,Z1206,Z1206⟩,⟨Z2249,Z6318,Z2249,Z2249⟩,⟨Z3339,Z7770,Z3339,Z3339⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4824 u76 76) u93 93),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R u84 Z1425 84),(R (R Z5546 u93 93) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3572⟩,⟨⟨Z798,Z4963,Z798,Z798⟩,⟨(R u65 Z1698 65),(R Z5668 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z7162,Z2764,Z2764⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4284,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5295,Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z5833,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R Z7588 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4655,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1227 84),(R Z5444 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2268,Z6434,Z2268,Z2268⟩,Z3417⟩,⟨⟨Z654,(R (R Z4860 u76 76) u106 106),Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5572 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2607 u116 116),Z6973,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3615⟩,⟨⟨(R u65 Z845 65),(R Z5012 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1751 102),Z5689,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2825,(R Z7251 u28 28),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4359,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R Z5333 u93 93),Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z5858,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3201 126),(R Z7648 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z459,(R Z4745 u76 76),Z459,Z459⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5478,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6550 u28 28) u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R Z700 u110 110),(R Z4881 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1600 u93 93),(R Z5609 u106 106),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2656,Z7049,Z2656,Z2656⟩,Z3663⟩,⟨⟨(R u84 Z901 84),Z5034,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1805,(R Z5759 u106 106),Z1805,Z1805⟩,⟨Z2863,(R Z7333 u28 28),Z2863,Z2863⟩,(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R Z5212 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5784 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2941 57),Z7470,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4476 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),(R Z5379 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 Z2226 111),Z6166,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 Z3305 126),(R Z7737 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z535,(R Z4797 u76 76),Z535,Z535⟩,⟨Z1375,(R Z5514 u93 93),Z1375,Z1375⟩,⟨Z2454,Z6892,Z2454,Z2454⟩,Z3531⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z4944,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1655,Z5638,Z1655,Z1655⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7108 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4243,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1047,(R Z5271 u106 106),Z1047,Z1047⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5812,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7525 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4580 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,Z5405,Z1210,Z1210⟩,⟨Z2253,Z6334,Z2253,Z2253⟩,⟨Z3375,(R Z7836 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4830 u76 76),Z620,Z620⟩,⟨Z1433,(R Z5551 u93 93),Z1433,Z1433⟩,⟨(R u121 Z2544 121),Z6934,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3579⟩,⟨⟨(R Z805 u76 76),(R Z4972 u93 93),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),Z5673,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2770 u125 125),Z7182,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4300,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5304,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),Z5840,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7592 u28 28) u104 104),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z5450,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6466,Z2285,Z2285⟩,Z3425⟩,⟨⟨(R u46 Z661 46),(R (R Z4864 u76 76) u106 106),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1553,(R Z5579 u93 93),Z1553,Z1553⟩,⟨(R Z2612 u116 116),Z6986,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3632⟩,⟨⟨(R u65 Z856 65),(R Z5016 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,⟨(R Z2849 u63 63),Z7295,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4376 u93 93),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1127,Z5340,Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6030,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3208 126),Z7672,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z483,(R Z4749 u76 76),Z483,Z483⟩,⟨Z1336,Z5484,Z1336,Z1336⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6610 u104 104),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3475⟩,⟨⟨(R Z704 u110 110),(R Z4886 u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5613 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z7062,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3690⟩,⟨⟨(R u84 Z906 84),Z5039,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1816 u67 67),(R Z5764 u106 106),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u127 Z2868 127),(R Z7353 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4112,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R (R Z5225 u93 93) u106 106),(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨Z1897,Z5791,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7489,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4556 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5390,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 Z2233 111),Z6202,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3319,(R Z7750 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4807 u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1388,(R Z5525 u93 93),Z1388,Z1388⟩,⟨(R u111 Z2487 111),(R Z6896 u104 104),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3547⟩,⟨⟨Z774,Z4949,Z774,Z774⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2735,Z7119,Z2735,Z2735⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4255,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1062,(R Z5275 u106 106),Z1062,Z1062⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5819,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z7553,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4624,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),Z5415,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2257,(R Z6362 u28 28),Z2257,Z2257⟩,Z3382⟩,⟨⟨Z629,(R (R Z4839 u76 76) u106 106),Z629,Z629⟩,⟨Z1461,(R Z5560 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2551 121),Z6950,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3594⟩,⟨⟨(R Z809 u76 76),Z4986,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1734 u38 38),Z5680,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7217 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3858⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4308,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1105,(R Z5317 u106 106),Z1105,Z1105⟩,⟨(R Z2052 u38 38),Z5845,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3071,Z7606,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),Z4712,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z5466 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6502,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3433⟩,⟨⟨Z679,(R Z4870 u76 76),Z679,Z679⟩,⟨(R Z1578 u63 63),Z5589,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u52 Z2619 52),Z7003,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3641⟩,⟨⟨Z882,Z5021,Z882,Z882⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R u127 Z2853 127),Z7308,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z3995 u76 76) u93 93)⟩⟩,⟨⟨⟨Z284,(R Z4396 u93 93),Z284,Z284⟩,⟨(R u7 Z1135 7),Z5347,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z2147 46),Z6070,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u127 (R u111 Z3254 111) 127),Z7684,(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4775 u76 76),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1340,Z5489,Z1340,Z1340⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6650,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3500⟩,⟨⟨(R u7 Z713 7),(R Z4891 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,Z5618,Z1637,Z1637⟩,⟨(R Z2664 u116 116),(R Z7072 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3696⟩,⟨⟨Z917,Z5045,Z917,Z917⟩,⟨(R u52 Z1821 52),(R Z5769 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2884 52),Z7371,(R u52 Z2884 52),(R u52 Z2884 52)⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4068 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z945 84),Z5196,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1830 52),(R Z5775 u106 106),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2913,Z7417,Z2913,Z2913⟩⟩,⟨⟨(R u102 Z293 102),(R Z4412 u93 93),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1145 7),Z5358,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7696 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z503,(R Z4782 u76 76),Z503,Z503⟩,⟨(R Z1364 u28 28),Z5496,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2438 111),Z6885,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3517⟩,⟨⟨(R u71 Z736 71),(R Z4899 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1644,Z5629,Z1644,Z1644⟩,⟨(R u52 Z2671 52),Z7084,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4196,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5250,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u102 Z1905 102),Z5799,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2955 121),Z7503,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4567 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,Z5395,Z1202,Z1202⟩,⟨Z2245,(R Z6254 u28 28),Z2245,Z2245⟩,⟨Z3333,(R (R Z7759 u28 28) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z553,(R (R Z4818 u76 76) u93 93),Z553,Z553⟩,⟨Z1393,(R (R Z5543 u93 93) u106 106),Z1393,Z1393⟩,⟨(R u57 Z2512 57),Z6911,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨Z783,Z4959,Z783,Z783⟩,⟨(R u65 Z1692 65),(R Z5665 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2757,(R Z7133 u28 28),Z2757,Z2757⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4275 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u93 93),Z5292,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),Z7577,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4640,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1224,(R Z5433 u106 106),Z1224,Z1224⟩,⟨Z2262,(R Z6410 u28 28),Z2262,Z2262⟩,Z3390⟩,⟨⟨(R Z651 u93 93),(R Z4846 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R Z5568 u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6965,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3611⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7242,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4344,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z5328 u93 93),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z5854,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3121 u116 116),Z7639,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z453,(R (R Z4741 u76 76) u106 106),Z453,Z453⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5471 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2332 111),(R Z6538 u28 28),(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3445⟩,⟨⟨Z690,(R Z4877 u76 76),Z690,Z690⟩,⟨(R u127 Z1589 127),Z5595,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2651,Z7041,Z2651,Z2651⟩,Z3649⟩,⟨⟨(R u84 Z892 84),Z5030,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1796,(R Z5755 u106 106),Z1796,Z1796⟩,⟨(R u127 Z2859 127),(R Z7322 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4088,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),Z5203,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u68 Z1848 68),(R Z5780 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2928 u104 104),Z7455,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4431 u106 106),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),(R Z5376 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u111 Z2220 111),Z6146,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3302 126),Z7722,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z518,(R Z4793 u76 76),Z518,Z518⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6889,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3524⟩,⟨⟨(R u71 Z745 71),Z4930,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,Z5634,Z1652,Z1652⟩,⟨(R u52 Z2678 52),Z7101,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3778⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4216 u106 106),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1038,(R Z5268 u106 106),Z1038,Z1038⟩,⟨(R u102 Z1957 102),Z5805,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4576 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u20 20),Z5400,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2250,Z6322,Z2250,Z2250⟩,⟨Z3341,Z7776,Z3341,Z3341⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4826 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1427,(R (R Z5547 u93 93) u106 106),Z1427,Z1427⟩,⟨(R u121 Z2538 121),Z6921,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3574⟩,⟨⟨Z799,(R Z4967 u93 93),Z799,Z799⟩,⟨(R u65 Z1700 65),(R Z5669 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2766 u125 125),(R Z7163 u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4287,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1082,Z5296,Z1082,Z1082⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5835,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z3048 121),(R Z7589 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4660,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1232,Z5446,Z1232,Z1232⟩,⟨Z2273,Z6446,Z2273,Z2273⟩,Z3420⟩,⟨⟨(R u46 Z656 46),(R (R Z4861 u76 76) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),(R Z5574 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2608 u116 116),Z6976,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3616⟩,⟨⟨(R u65 Z847 65),(R Z5013 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1754,Z5690,Z1754,Z1754⟩,⟨Z2826,(R Z7253 u28 28),Z2826,Z2826⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4363,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z5335 u93 93),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z5860,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),Z7654,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z460,(R Z4746 u76 76),Z460,Z460⟩,⟨Z1325,Z5481,Z1325,Z1325⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6554 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3470⟩,⟨⟨(R Z701 u110 110),(R Z4883 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨Z2657,Z7054,Z2657,Z2657⟩,Z3665⟩,⟨⟨(R u84 Z903 84),Z5036,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1813 u67 67),(R Z5761 u106 106),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2864,Z7334,Z2864,Z2864⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4100,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),Z5214,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,(R Z5786 u106 106),Z1871,Z1871⟩,⟨(R u57 Z2945 57),(R Z7474 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4484,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5380 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 Z2228 111),Z6182,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u126 Z3306 126),(R Z7742 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z538,(R (R Z4803 u76 76) u106 106),Z538,Z538⟩,⟨Z1379,(R (R Z5522 u93 93) u106 106),Z1379,Z1379⟩,⟨(R u46 Z2469 46),Z6893,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3534⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z4945,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1656,Z5640,Z1656,Z1656⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7109,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1049,(R Z5272 u106 106),Z1049,Z1049⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5814,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7533,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4583 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨Z2254,Z6346,Z2254,Z2254⟩,⟨Z3376,Z7839,Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z4831 u76 76),Z621,Z621⟩,⟨(R u84 Z1435 84),(R Z5552 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2547 121),Z6937,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3589⟩,⟨⟨(R Z806 u76 76),(R Z4981 u106 106),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1706,Z5675,Z1706,Z1706⟩,⟨(R Z2771 u125 125),Z7196,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4303,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5305,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5841,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z3058 121),(R Z7593 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4688,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5451,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u106 106),Z6470,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3427⟩,⟨⟨Z663,(R (R Z4865 u76 76) u106 106),Z663,Z663⟩,⟨Z1554,(R Z5582 u93 93),Z1554,Z1554⟩,⟨Z2613,Z6988,Z2613,Z2613⟩,Z3633⟩,⟨⟨Z859,(R Z5017 u106 106),Z859,Z859⟩,⟨Z1777,Z5696,Z1777,Z1777⟩,⟨(R Z2850 u63 63),Z7296,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4383 u93 93) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1128,(R Z5342 u106 106),Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z6046,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7673 u104 104),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4770 u76 76) u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1337,Z5485,Z1337,Z1337⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6614,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3489⟩,⟨⟨Z705,(R Z4887 u76 76),Z705,Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5614 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),Z7064,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3691⟩,⟨⟨Z908,Z5040,Z908,Z908⟩,⟨(R Z1817 u67 67),(R Z5765 u106 106),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u127 Z2869 127),(R Z7356 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1004 68) 84),(R Z5228 u93 93),(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u102 Z1898 102),Z5793,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2949 121),(R Z7491 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4559 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z5391,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2239,Z6206,Z2239,Z2239⟩,⟨Z3321,(R Z7753 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4808 u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1389,(R Z5526 u93 93),Z1389,Z1389⟩,⟨(R u111 Z2490 111),Z6897,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3550⟩,⟨⟨Z777,Z4950,Z777,Z777⟩,⟨(R u1 Z1663 1),Z5648,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7129 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4256,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u93 93),Z5283,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,Z5820,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7556,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4627,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u84 Z1220 84),(R Z5419 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2258,Z6370,Z2258,Z2258⟩,Z3384⟩,⟨⟨Z632,(R Z4840 u76 76),Z632,Z632⟩,⟨Z1464,(R Z5563 u93 93),Z1464,Z1464⟩,⟨Z2556,Z6953,Z2556,Z2556⟩,Z3596⟩,⟨⟨(R Z810 u76 76),(R Z4992 u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1735 u38 38),Z5681,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2807 126),Z7221,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3859⟩⟩,⟨⟨⟨Z194,(R Z4316 u93 93),Z194,Z194⟩,⟨Z1107,Z5319,Z1107,Z1107⟩,⟨(R Z2053 u38 38),Z5847,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7618 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z436,Z4715,Z436,Z436⟩,⟨(R u121 Z1276 121),(R Z5467 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2293 u76 76),Z6506,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3437⟩,⟨⟨Z680,(R Z4871 u76 76),Z680,Z680⟩,⟨(R Z1579 u63 63),Z5590,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u52 Z2620 52),(R Z7022 u104 104),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3642⟩,⟨⟨Z884,Z5022,Z884,Z884⟩,⟨Z1791,Z5702,Z1791,Z1791⟩,⟨Z2854,Z7309,Z2854,Z2854⟩,(R (R Z3996 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4399 u93 93),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1137 7),Z5349,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 Z2149 46),(R Z6082 u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u127 (R u111 Z3256 111) 127),(R Z7688 u28 28),(R u127 (R u111 Z3256 111) 127),(R u127 (R u111 Z3256 111) 127)⟩⟩,⟨⟨(R Z491 u106 106),(R Z4776 u76 76),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1341,Z5490,Z1341,Z1341⟩,⟨(R u111 Z2432 111),(R Z6674 u104 104),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R Z4892 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5622,Z1638,Z1638⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,Z3708⟩,⟨⟨(R Z938 u20 20),Z5048,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1823,(R Z5770 u106 106),Z1823,Z1823⟩,⟨(R u52 Z2885 52),Z7377,(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4076,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z947 84),(R Z5198 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u52 Z1832 52),(R Z5776 u106 106),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2925 u104 104) u116 116),Z7428,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z294,(R Z4415 u93 93),Z294,Z294⟩,⟨(R u7 Z1146 7),Z5360,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z6130 u28 28),Z2198,Z2198⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7699,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z514,(R Z4787 u76 76),Z514,Z514⟩,⟨(R Z1365 u28 28),Z5497,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6886,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3519⟩,⟨⟨(R u71 Z739 71),(R Z4901 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z5630,Z1646,Z1646⟩,⟨(R u52 Z2672 52),Z7089,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4199 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5251,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1914,Z5800,Z1914,Z1914⟩,⟨(R u121 Z2956 121),Z7506,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4568 u106 106),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2246,Z6294,Z2246,Z2246⟩,⟨Z3335,(R (R Z7762 u28 28) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z559,(R (R Z4819 u76 76) u93 93),Z559,Z559⟩,⟨Z1421,(R (R Z5544 u93 93) u106 106),Z1421,Z1421⟩,⟨(R u57 Z2518 57),Z6917,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩,⟨⟨Z787,Z4960,Z787,Z787⟩,⟨(R u65 Z1694 65),(R Z5666 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2758,Z7154,Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4276 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5293,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7578 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4643,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1225 84),Z5435,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2266,Z6422,Z2266,Z2266⟩,Z3413⟩,⟨⟨Z652,(R Z4847 u76 76),Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5569 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2596,Z6971,Z2596,Z2596⟩,Z3613⟩,⟨⟨(R u65 Z840 65),Z4999,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),Z5687,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 Z2816 126),Z7244,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R Z5330 u93 93) u106 106),Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z5855,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3123 u116 116),(R Z7643 u28 28),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z454,(R Z4743 u76 76),Z454,Z454⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5473,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u111 Z2334 111),(R Z6542 u28 28),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3446⟩,⟨⟨Z692,(R Z4879 u76 76),Z692,Z692⟩,⟨(R u127 Z1597 127),Z5596,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2652,Z7044,Z2652,Z2652⟩,Z3651⟩,⟨⟨(R u84 Z894 84),Z5031,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1797,(R Z5756 u106 106),Z1797,Z1797⟩,⟨(R u127 Z2860 127),Z7326,(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4091,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,Z5206,Z958,Z958⟩,⟨(R u68 Z1853 68),(R Z5781 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7468,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4447,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5377 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 Z2222 111),(R Z6150 u104 104),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3303 126),(R Z7734 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z519,(R Z4794 u76 76),Z519,Z519⟩,⟨Z1372,Z5506,Z1372,Z1372⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6890,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3527⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z4940,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1653,Z5635,Z1653,Z1653⟩,⟨(R u52 Z2680 52),Z7103,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4228,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5269 u106 106),Z1044,Z1044⟩,⟨(R u102 Z1960 102),Z5808,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2963 121),Z7518,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4577 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1208 u20 20),Z5401,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2251,Z6326,Z2251,Z2251⟩,⟨Z3372,(R Z7782 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z599,(R (R Z4828 u76 76) u106 106),Z599,Z599⟩,⟨(R u84 Z1429 84),(R (R Z5548 u93 93) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z6926,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩,⟨⟨Z800,(R (R Z4969 u93 93) u106 106),Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z5670 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2767 u125 125),Z7174,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4292,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5298,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7590 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4668,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5447,Z1235,Z1235⟩,⟨Z2274,Z6450,Z2274,Z2274⟩,Z3422⟩,⟨⟨Z657,(R (R Z4862 u76 76) u106 106),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z5575 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2610 u116 116),Z6978,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R Z5014 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1757 102),Z5691,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2832,(R Z7278 u104 104),Z2832,Z2832⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1125,(R Z5336 u93 93),Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z5863,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z7661,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,(R Z4747 u76 76),Z462,Z462⟩,⟨Z1326,Z5482,Z1326,Z1326⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6566 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3471⟩,⟨⟨(R Z702 u110 110),(R Z4884 u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1614,(R Z5611 u106 106),Z1614,Z1614⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3670⟩,⟨⟨(R u84 Z904 84),Z5037,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1814 u67 67),(R Z5762 u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u127 Z2865 127),Z7337,(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u68 Z999 68) 84),Z5215,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨(R Z1893 u38 38),Z5789,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z7478,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4508,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5382,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨Z3317,(R Z7744 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4805 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1384,(R Z5523 u93 93),Z1384,Z1384⟩,⟨Z2472,Z6894,Z2472,Z2472⟩,Z3545⟩,⟨⟨Z758,Z4946,Z758,Z758⟩,⟨Z1657,Z5641,Z1657,Z1657⟩,⟨(R u52 (R Z2692 u20 20) 52),Z7112,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4247,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1053,(R Z5273 u106 106),Z1053,Z1053⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5817,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7546,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4584 u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u84 Z1213 84),Z5409,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,Z6354,Z2255,Z2255⟩,Z3378⟩,⟨⟨Z625,(R Z4834 u76 76),Z625,Z625⟩,⟨(R u84 Z1438 84),(R Z5556 u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2548 121),Z6940,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3591⟩,⟨⟨(R Z807 u76 76),Z4983,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1712,Z5677,Z1712,Z1712⟩,⟨(R u126 Z2800 126),Z7203,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4304,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5310,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2038,Z5843,Z2038,Z2038⟩,⟨(R u121 Z3059 121),(R Z7596 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4696,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),Z5452,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6478,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3428⟩,⟨⟨(R u46 Z665 46),(R (R Z4866 u76 76) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1574,(R Z5584 u93 93),Z1574,Z1574⟩,⟨(R u52 Z2616 52),(R Z6992 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3635⟩,⟨⟨Z864,(R Z5018 u106 106),Z864,Z864⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R Z2851 u63 63),Z7301,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3988 u76 76)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z4384 u93 93) u106 106),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1129,Z5344,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6054,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u111 Z3245 111) 127),Z7674,(R u127 (R u111 Z3245 111) 127),(R u127 (R u111 Z3245 111) 127)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4771 u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1338,Z5486,Z1338,Z1338⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6634 u104 104),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3491⟩,⟨⟨(R u7 Z707 7),(R Z4889 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1633,(R Z5615 u106 106),Z1633,Z1633⟩,⟨(R Z2662 u116 116),Z7068,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3692⟩,⟨⟨Z910,Z5042,Z910,Z910⟩,⟨Z1818,(R Z5766 u106 106),Z1818,Z1818⟩,⟨Z2874,(R Z7358 u28 28),Z2874,Z2874⟩,(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R Z5237 u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1900 102),Z5794,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2951 121),Z7495,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4560 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5392,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2242,(R Z6214 u104 104),Z2242,Z2242⟩,⟨Z3323,(R (R Z7754 u28 28) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z545 u67 67),(R Z4810 u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1390,(R Z5527 u93 93),Z1390,Z1390⟩,⟨(R (R Z2506 u104 104) u110 110),Z6900,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3551⟩,⟨⟨Z779,Z4954,Z779,Z779⟩,⟨(R u1 Z1666 1),Z5650,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4260 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1072,Z5285,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5821,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7567,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4628,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u84 Z1221 84),(R (R Z5421 u93 93) u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2259,Z6374,Z2259,Z2259⟩,Z3385⟩,⟨⟨(R Z646 u93 93),(R Z4841 u76 76),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,Z6955,Z2560,Z2560⟩,Z3608⟩,⟨⟨Z811,Z4993,Z811,Z811⟩,⟨(R Z1737 u38 38),Z5682,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u126 Z2809 126),Z7227,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5320,Z1108,Z1108⟩,⟨Z2055,Z5848,Z2055,Z2055⟩,⟨(R Z3118 u116 116),(R Z7633 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z440,Z4716,Z440,Z440⟩,⟨(R u121 Z1277 121),(R Z5468 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6518,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3439⟩,⟨⟨Z683,(R Z4873 u76 76),Z683,Z683⟩,⟨Z1584,Z5591,Z1584,Z1584⟩,⟨(R u52 Z2623 52),Z7026,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3644⟩,⟨⟨(R Z885 u20 20),Z5023,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1792,Z5705,Z1792,Z1792⟩,⟨Z2855,(R Z7310 u28 28),Z2855,Z2855⟩,(R Z3997 u76 76)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4400 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1139 7),(R Z5353 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6114,Z2151,Z2151⟩,⟨(R u127 (R u111 Z3257 111) 127),(R Z7691 u28 28),(R u127 (R u111 Z3257 111) 127),(R u127 (R u111 Z3257 111) 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R Z4777 u76 76),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1358,Z5491,Z1358,Z1358⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6686 u104 104),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3503⟩,⟨⟨(R u7 Z719 7),(R Z4895 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,Z5625,Z1640,Z1640⟩,⟨(R u52 Z2667 52),Z7076,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3712⟩,⟨⟨(R Z940 u20 20),Z5049,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1824 52),(R Z5771 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2888,(R Z7383 u104 104),Z2888,Z2888⟩,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28790 ok28790)
