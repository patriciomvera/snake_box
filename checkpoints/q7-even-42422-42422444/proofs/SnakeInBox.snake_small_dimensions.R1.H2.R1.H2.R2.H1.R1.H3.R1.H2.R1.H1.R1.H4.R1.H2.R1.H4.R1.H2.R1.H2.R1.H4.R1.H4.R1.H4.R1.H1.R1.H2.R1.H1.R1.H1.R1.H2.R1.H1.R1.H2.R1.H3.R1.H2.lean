import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35269 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008898684836642856) (lf 8191327254005001420868) (lf 155653)) (node (lf 99517145063587) (lf 7527082322370501181480) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159889) (lf 1008906380142968886) (lf 7047159889) (lf 7047159889)) (node (lf 7584161893) (lf 1103496269055787046) (lf 7584161893) (lf 7584161893))) (node (node (lf 24740957921293) (lf 918834388602028086) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550758563) (lf 92367030616104) (lf 12550758563) (lf 12550758563)) (node (lf 123709085556881) (lf 963875881427320896) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 116557293060180) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015642841255) (lf 963864886311043116) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 1144030862041186388) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195173) (lf 7674728321559367811092) (lf 3195173) (lf 3195173))) (node (node (lf 1279039888305635348) (lf 6641602571436743295004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592289) (lf 9371900851529957670964) (lf 4362592289) (lf 4362592289)) (node (lf 1144036915530088654) (lf 1103472077786349576) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3506533) (lf 8560226086891635212320) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335443) (lf 954857688062918700) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 8264961092519480180776) (lf 100616656707747) (lf 100616656707747)) (node (lf 13893198019) (lf 864793391090106426) (lf 13893198019) (lf 13893198019)) (node (lf 15168258218) (lf 1103489673596534846) (lf 15168258218) (lf 15168258218))) (node (node (lf 7526974222789667537028) (lf 100063611633675) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 810742498980167724) (lf 3288719403) (lf 3288719403)) (node (lf 14698586323) (lf 1080969471739166784) (lf 14698586323) (lf 14698586323)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626117) (lf 117656804851798) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623145) (lf 1035922480349102124) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509781) (lf 1035945568885309526) (lf 123709622509781) (lf 123709622509781)) (node (lf 3424567) (lf 7969741119849947774998) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 819740900799725596) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 9371954894725486215220) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 1103489670241091596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473785) (lf 972868784883105830) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 819754091852234763) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 8855301938875533361192) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301381) (lf 9371954898024021098554) (lf 121510062301381) (lf 121510062301381)) (node (lf 2089191) (lf 1103496271471706186) (lf 2089191) (lf 2089191))) (node (node (lf 927837190414745734) (lf 954868683179196480) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691421747) (lf 8855274919476792344620) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 1008918473428697164) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260675) (lf 5903651734897633214476) (lf 3260675) (lf 3260675))) (node (node (lf 10134659209) (lf 123154362990688) (lf 10134659209) (lf 10134659209)) (node (lf 105015911276699) (lf 9371765743541136310324) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 119854821310554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424585) (lf 8560226081394077073430) (lf 3424585) (lf 3424585))) (node (node (lf 106113677893777) (lf 8043744272225569259548) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163408068740) (lf 8855274924974350483510) (lf 112163408068740) (lf 112163408068740)) (node (lf 6778806341) (lf 1103473178237517846) (lf 6778806341) (lf 6778806341)) (node (lf 810733703893778460) (lf 8560289140584953397286) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 9371900844932887904296) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893198023) (lf 8855355995265201438784) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 7305586267904576503816) (lf 811059) (lf 811059))) (node (node (lf 14027071633) (lf 105561169854475) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 8265060173910305767468) (lf 3557072917) (lf 3557072917)) (node (lf 103367511405016791359471638) (lf 963886875201421396) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178773) (lf 8560226075896518934540) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 1144040758250029158) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691405495) (lf 9371810779537410097204) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701911) (lf 1144037459111116896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408215) (lf 7969885237237047148570) (lf 3408215) (lf 3408215))) (node (node (lf 15235063971) (lf 1080949680529866780) (lf 15235063971) (lf 15235063971)) (node (lf 5436399685) (lf 918834387595395126) (lf 5436399685) (lf 5436399685)) (node (lf 15504007335) (lf 1103490771094913056) (lf 15504007335) (lf 15504007335)) (node (lf 774711504212951080) (lf 7674728344649111994430) (lf 774711504212951080) (lf 774711504212951080))))) (node (node (node (node (lf 1106053) (lf 1035920282600914984) (lf 8560226107782356140102) (lf 1106053)) (node (lf 99517145063557) (lf 8264952085320225423400) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098593296452) (lf 1144014369366769718) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8121098345) (lf 1103489672254357546) (lf 8121098345) (lf 8121098345))) (node (node (lf 81000834017446539126980612) (lf 963870384875814966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 1080956277599633448) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 8855419045659984740416) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 1080980468130512980) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 8855419034664868462636) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 9372026969911710318676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260711) (lf 8191246162823429537812) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397525) (lf 8264916049926136627228) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953567392) (lf 8486466143189543338036) (lf 12953567392) (lf 12953567392)) (node (lf 53332689952801) (lf 1103486371437723656) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 8560036937906308562980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 981879286095626284) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 9371765736944066543656) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 8265060181606887161914) (lf 1679437) (lf 1679437)) (node (lf 827469) (lf 1103500668712976446) (lf 827469) (lf 827469))) (node (node (lf 385041) (lf 864793392096739386) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 7527091331768779194412) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 8486457149184428113996) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 8560172030501967134728) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957683957892) (lf 119856096378970) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705065) (lf 1144008871808794668) (lf 8120705065) (lf 8120705065)) (node (lf 123159866687700) (lf 8855473100950141190230) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277113) (lf 1044917583901753366) (lf 3277113) (lf 3277113))) (node (node (lf 4228112411) (lf 837755300651417628) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 1144013269855141940) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 1103503963892465676) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 7674701309857208188966) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 864790093561856052) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 7896125290236420390952) (lf 57727112241161) (lf 57727112241161)) (node (lf 936861435992506508) (lf 1144016568390025274) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2089135) (lf 1103509466014089296) (lf 2089135) (lf 2089135))) (node (node (lf 3288473613) (lf 981890280943468608) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 7822284272944942678060) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1035940071327170636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 14563860617) (lf 1144037459983581280) (lf 14563860617) (lf 14563860617)) (node (lf 104466155454618) (lf 837768493448773684) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853197) (lf 1080983765390327898) (lf 14832853197) (lf 14832853197)) (node (lf 3195211) (lf 7453205266386399789082) (lf 3195211) (lf 3195211))) (node (node (lf 15100813457) (lf 963856090218020892) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 7896071254737473241142) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1103490770423824406) (lf 1892455) (lf 1892455)) (node (lf 864776899690758172) (lf 1044939574134423600) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 11342585993) (lf 1035926879402246196) (lf 11342585993) (lf 11342585993)) (node (lf 127554691580068) (lf 8486466136592473571368) (lf 127554691580068) (lf 127554691580068)) (node (lf 1695943) (lf 8043735284817523802176) (lf 1695943) (lf 1695943)) (node (lf 2007267) (lf 6272586614173472079880) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1008918476045942860) (lf 10134659219) (lf 10134659219)) (node (lf 134152566751380) (lf 9371864818334892130348) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 9371909876321398472788) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 139647037456504) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117047) (lf 8265060178308352278580) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862875) (lf 131949449314404) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391835) (lf 8191327230915257237530) (lf 3391835) (lf 3391835))) (node (node (lf 12013887651) (lf 6715389554328785485864) (lf 12013887651) (lf 12013887651)) (node (lf 5973352519) (lf 8855392018564662329398) (lf 5973352519) (lf 5973352519)) (node (lf 135805189808295) (lf 1103473179177041956) (lf 135805189808295) (lf 135805189808295)) (node (lf 819747494782369803) (lf 7969885257028256448574) (lf 819747494782369803) (lf 819747494782369803))))) (node (node (node (node (lf 1597573) (lf 1144006673389568040) (lf 8191327257303536304202) (lf 1597573)) (node (lf 810740302977712260) (lf 810740299956912168) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12175202411205714526218) (lf 9372026953419035902006) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132506789404841) (lf 134702925594672) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95118293082253) (lf 1008906381418037302) (lf 95118293082253) (lf 95118293082253)) (node (lf 3020201997) (lf 7084360466799689891884) (lf 3020201997) (lf 3020201997)) (node (lf 1080987069898653840) (lf 1008911877701107776) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986798679) (lf 891787497708060680) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 1144030862645379156) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986125593821334) (lf 8855446056262632734764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426882133) (lf 8855419057754612645974) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 8560262109091584475156) (lf 3211569) (lf 3211569))) (node (node (lf 88521223348365) (lf 6715425576528734748700) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581216) (lf 8265123228703135580212) (lf 1581216) (lf 1581216)) (node (lf 12986944728738332016672) (lf 1103496267042521096) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424627) (lf 7305793448880598712356) (lf 3424627) (lf 3424627)))) (node (node (node (lf 4630585349) (lf 94567328940076) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447494) (lf 837761897721184296) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5167996997) (lf 9371864826031473524794) (lf 5167996997) (lf 5167996997)) (node (lf 2089201) (lf 1103500669115629636) (lf 2089201) (lf 2089201))) (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 1433771) (lf 819749696892747820) (lf 1433771) (lf 1433771)) (node (lf 8043744303020015894674) (lf 963882477154910284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 210015244697662) (lf 8560181037701221892104) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10256777031044682629126) (lf 119856096542810) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1405189058732654632) (lf 7822239241346715402292) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1558297154224209946) (lf 9372026971011221946454) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293661) (lf 8855301932278463594524) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778626117) (lf 1080962874669400116) (lf 6778626117) (lf 6778626117)) (node (lf 1859683) (lf 134700106907668) (lf 1859683) (lf 1859683)) (node (lf 3408255) (lf 7674728331454972461094) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1105927) (lf 918833289358835764) (lf 1105927) (lf 1105927)) (node (lf 2751766537) (lf 8855355982071061905448) (lf 2751766537) (lf 2751766537)) (node (lf 5436465227) (lf 9372026955618059157562) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 6124985639985762959368) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 105562176782400) (lf 3288604689) (lf 3288604689)) (node (lf 12550856883) (lf 864785693166534700) (lf 12550856883) (lf 12550856883)) (node (lf 52232775721031) (lf 8855473095452583051340) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7969759128750899150860) (lf 3260681) (lf 3260681))) (node (node (lf 14563942537) (lf 131950724382820) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244535) (lf 7822284277342989189172) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101304989) (lf 1080987063388242016) (lf 15101304989) (lf 15101304989)) (node (lf 3342673) (lf 7010528444612839030810) (lf 3342673) (lf 3342673))) (node (node (lf 1335331) (lf 8855446047466539712540) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 8486367065097252634678) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400238713586335814) (lf 1103509462121775126) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 85771235917852) (lf 936857579513495600) (lf 85771235917852) (lf 85771235917852)))) (node (node (node (lf 221195) (lf 98964099989515) (lf 221195) (lf 221195)) (node (lf 127554691563656) (lf 981877084455125032) (lf 127554691563656) (lf 127554691563656)) (node (lf 7583965261) (lf 8855392024062220468288) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 7969687068957837836296) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 112158239719431) (lf 10403111059) (lf 10403111059)) (node (lf 3691405351) (lf 8855392013067104190508) (lf 3691405351) (lf 3691405351)) (node (lf 119311441649815) (lf 9371927890719907987540) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 7010483405318030360596) (lf 3391773) (lf 3391773))) (node (node (lf 981886983818403978) (lf 6641584557038233780252) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 140200551833775) (lf 918833288083767348) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610245099727) (lf 9372026979807314968678) (lf 122610245099727) (lf 122610245099727)) (node (lf 3318163) (lf 972865486348222496) (lf 3318163) (lf 3318163))) (node (node (lf 55528894275619) (lf 7895981175048344272936) (lf 55528894275619) (lf 55528894275619)) (node (lf 5973270537) (lf 8855401025763917086774) (lf 5973270537) (lf 5973270537)) (node (lf 7047274597) (lf 1103496268921569316) (lf 7047274597) (lf 7047274597)) (node (lf 864783491727163403) (lf 8560262132181328658494) (lf 864783491727163403) (lf 864783491727163403))))) (node (node (node (node (lf 1597575) (lf 837764098019508268) (lf 8560289168072744091736) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 7527091329569755938856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893214411) (lf 7896071256936496496698) (lf 13893214411) (lf 13893214411)) (node (lf 131957033582760) (lf 134704133701680) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112710479093893) (lf 1035927978913873974) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611226252) (lf 8043591158634331406380) (lf 11611226252) (lf 11611226252)) (node (lf 5704933443) (lf 105561170149440) (lf 5704933443) (lf 5704933443)) (node (lf 17114783959) (lf 7231979435594699227144) (lf 17114783959) (lf 17114783959))) (node (node (lf 14295474325) (lf 1008923973604081750) (lf 14295474325) (lf 14295474325)) (node (lf 3691421737) (lf 1080958476085919788) (lf 3691421737) (lf 3691421737)) (node (lf 6510288981) (lf 8486511197877514797142) (lf 6510288981) (lf 6510288981)) (node (lf 3391797) (lf 8191048005539336503318) (lf 3391797) (lf 3391797))) (node (node (lf 990879889489084556) (lf 810733702887145500) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 9371927873127721943092) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 1103464381473275916) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375481) (lf 8191327236412815376420) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630683653) (lf 94566053412875) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 8043645199630836695080) (lf 2751782949) (lf 2751782949)) (node (lf 5167947789) (lf 963872582892437562) (lf 5167947789) (lf 5167947789)) (node (lf 16175128783) (lf 1103496271203270726) (lf 16175128783) (lf 16175128783))) (node (node (lf 1695883) (lf 102262634921995) (lf 1695883) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 9371765739143089799212) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522515988) (lf 981896875664425036) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114783935) (lf 8191327221019652587528) (lf 17114783935) (lf 17114783935))) (node (node (lf 14429905047) (lf 123154631262304) (lf 14429905047) (lf 14429905047)) (node (lf 1414164371814629418) (lf 819754094939258932) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 8855446081551400173658) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 7674728322658879438870) (lf 3522881) (lf 3522881))) (node (node (lf 10625756967207516209168) (lf 8855355975473992138780) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117111747289283) (lf 7822257256844736544822) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 1103500665894404116) (lf 15504007331) (lf 15504007331)) (node (lf 98965106622475) (lf 8191291208715307974694) (lf 98965106622475) (lf 98965106622475)))) (node (node (node (lf 581639) (lf 963869285632622644) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 8265096200508301541416) (lf 7046832169) (lf 7046832169)) (node (lf 14027448523) (lf 8043699256020504772672) (lf 14027448523) (lf 14027448523)) (node (lf 16175136976) (lf 8559955857719852957704) (lf 16175136976) (lf 16175136976))) (node (node (lf 10805715085) (lf 1080969472745799744) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 9371810775139363586092) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 9372026965513663807564) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383))) (node (node (lf 118757323341960) (lf 139647305891940) (lf 118757323341960) (lf 118757323341960)) (node (lf 69823350956087) (lf 864790091213045812) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265136760400524181660) (lf 1035951067651424352) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473749) (lf 7453340374375221149722) (lf 3473749) (lf 3473749))) (node (node (lf 6644129827) (lf 85769960849436) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177349128326) (lf 7822338321638029361206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 1103472079396962336) (lf 128108608643271) (lf 128108608643271)) (node (lf 85769960259595) (lf 999917870841004080) (lf 85769960259595) (lf 85769960259595)))) (node (node (node (lf 1269899) (lf 837769595577647158) (lf 1269899) (lf 1269899)) (node (lf 102815948431523) (lf 8855446054063609479208) (lf 102815948431523) (lf 102815948431523)) (node (lf 123709085573325) (lf 8265105220901695832128) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 6125057697579801018376) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 963886877550231636) (lf 14161240211) (lf 14161240211)) (node (lf 3691307031) (lf 8265105209906579554348) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 9371954912317672259668) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178785) (lf 7969759133148945661972) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 7895963154052764991516) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287656622) (lf 954862083760619572) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1008928926708973774) (lf 1103463281693196296) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490145) (lf 7305793446681575456800) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 774711502937882664) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 8855419040162426601526) (lf 5436383241) (lf 5436383241)) (node (lf 8121032807) (lf 134701314867238) (lf 8121032807) (lf 8121032807)) (node (lf 954855489308098600) (lf 7969903274725300846660) (lf 954855489308098600) (lf 954855489308098600)))))) (node (node (node (node (node (lf 286725) (lf 92368037249064) (lf 8560262135479863541828) (lf 286725)) (node (lf 99517413499043) (lf 7822230227550390878248) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352457) (lf 1035927976699265078) (lf 5973352457) (lf 5973352457)) (node (lf 8121032805) (lf 1103500667102363686) (lf 8121032805) (lf 8121032805))) (node (node (lf 42334217805837) (lf 918834388870463542) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1144006672785375272) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 132505178579089) (lf 9371909865326282195008) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523817079) (lf 7231871349203642138632) (lf 8523817079) (lf 8523817079))) (node (node (lf 46732801187861) (lf 116557561495636) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 9371909854331165917228) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 8855473099850629562452) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162407) (lf 7969876226739257507860) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 6715389547731715719196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 8043744285419708792884) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 1103473177297993736) (lf 1843297) (lf 1843297)) (node (lf 3408231) (lf 8191327234213792120864) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 954857688331354156) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 819747497869492264) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698537163) (lf 7822338323837052616762) (lf 14698537163) (lf 14698537163)) (node (lf 925797) (lf 1103490773108179006) (lf 925797) (lf 925797))) (node (node (lf 7527046280383705464964) (lf 100064887242806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 9371756731943835041836) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 9372026958916594040896) (lf 14295916739) (lf 14295916739)) (node (lf 1144050110474928310) (lf 7674728314962298044424) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117108525670533) (lf 117655797940235) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510377) (lf 9371981911925203976236) (lf 4362510377) (lf 4362510377)) (node (lf 14564384981) (lf 1080981565830103126) (lf 14564384981) (lf 14564384981)) (node (lf 3178809) (lf 8191102048734865047574) (lf 3178809) (lf 3178809))) (node (node (lf 4228128799) (lf 8855256896282189807644) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1035926877187637300) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1103490769752735756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3506553) (lf 1044926379994775590) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000375941) (lf 819754097556504628) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 864783495485456424) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724033677) (lf 1035930175722520634) (lf 114912724033677) (lf 114912724033677)) (node (lf 1892559) (lf 1103509465611436106) (lf 1892559) (lf 1892559))) (node (node (lf 1187857) (lf 954868683447631936) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 837764096744439852) (lf 3959857203) (lf 3959857203)) (node (lf 119311307415701) (lf 8855446073854818779212) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293443) (lf 7010456379322219577356) (lf 3293443) (lf 3293443))) (node (node (lf 14563860629) (lf 123153356161035) (lf 14563860629) (lf 14563860629)) (node (lf 105015911211163) (lf 7084387492795500675124) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 1144034160576069722) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457353) (lf 8191327228716233981974) (lf 3457353) (lf 3457353))) (node (node (lf 123705863938193) (lf 8265105201110486532124) (lf 123705863938193) (lf 123705863938193)) (node (lf 116561454579844) (lf 837769594302578742) (lf 116561454579844) (lf 116561454579844)) (node (lf 57731139018789) (lf 134700241125398) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733704162213916) (lf 7305793452179133595690) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122313) (lf 98965107015732) (lf 1122313) (lf 1122313)) (node (lf 128104447402121) (lf 8043744278822639026216) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 918839885153534016) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 7674521149379438624776) (lf 679987) (lf 679987))) (node (node (lf 936836693155217544) (lf 105562445381696) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1387137825643986964) (lf 918828888695078956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215052822) (lf 8486466160781729382484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 8191327223218675843084) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 131950456012912) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691405487) (lf 7822338320538517733428) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451415) (lf 1080990361923141732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424599) (lf 8191246166121964421146) (lf 3424599) (lf 3424599))) (node (node (lf 11476983971) (lf 9372026939125384740892) (lf 11476983971) (lf 11476983971)) (node (lf 5973270597) (lf 7896161326730020814902) (lf 5973270597) (lf 5973270597)) (node (lf 127008828350631) (lf 1103496268653133856) (lf 127008828350631) (lf 127008828350631)) (node (lf 810740300963545128) (lf 7969876249829001691198) (lf 810740300963545128) (lf 810740300963545128))))) (node (node (node (node (lf 1138821) (lf 92368037412904) (lf 8191327255104513048646) (lf 1138821)) (node (lf 99517413499013) (lf 810740298614734888) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593280008) (lf 8855473083357955145782) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 66528037642281) (lf 1103490771766001706) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 81000834017453136398098442) (lf 981884783385329718) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3020251149) (lf 1144006672785539112) (lf 3020251149) (lf 3020251149)) (node (lf 1080978823360118928) (lf 981890279936835648) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8523800679) (lf 8191102041038283653128) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312403) (lf 116557293224020) (lf 10537312403) (lf 10537312403)) (node (lf 855784546461073558) (lf 981879284820557868) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 1144030862041350228) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 8560181044298291658772) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397517) (lf 774704904525938716) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581246) (lf 8855401024664405458996) (lf 1581246) (lf 1581246)) (node (lf 1585320401457315920) (lf 1103489669972656136) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3482023) (lf 1044925280483147812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 1008900883591462956) (lf 872488965) (lf 872488965)) (node (lf 127005875298467) (lf 7084387486198430908456) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 918836585276473402) (lf 44535388921925) (lf 44535388921925)) (node (lf 827437) (lf 1103509464806129726) (lf 827437) (lf 827437))) (node (node (lf 385055) (lf 864793392365174842) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 7822239236948668891180) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 8855392030659290234956) (lf 14430134419) (lf 14430134419)) (node (lf 1999068) (lf 7674737322161552801800) (lf 1999068) (lf 1999068))) (node (node (lf 1237015) (lf 1080983766665396314) (lf 1237015) (lf 1237015)) (node (lf 1405158271735988264) (lf 6863008549512073887796) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1794139) (lf 1035945570093285462) (lf 1794139) (lf 1794139)) (node (lf 3309881) (lf 7231979443291280621590) (lf 3309881) (lf 3309881))) (node (node (lf 4228112407) (lf 7527136358968959959068) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8855473082258443518004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 1103509461450686476) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3416479) (lf 7969849215037097885734) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 864790088797028363) (lf 13221666949) (lf 13221666949)) (node (lf 3288670245) (lf 8043699242826365239336) (lf 3288670245) (lf 3288670245)) (node (lf 990906280989769868) (lf 1035930176930496570) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114652879) (lf 1103503968992739416) (lf 17114652879) (lf 17114652879))) (node (node (lf 2214731785) (lf 981890281211904064) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 7896071249239915102252) (lf 12550840499) (lf 12550840499)) (node (lf 9003002017000365523092) (lf 1080976068271964236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 8560027917512914272268) (lf 3178761) (lf 3178761))) (node (node (lf 10805747849) (lf 126452897726564) (lf 10805747849) (lf 10805747849)) (node (lf 104466155389082) (lf 8855274923874838855732) (lf 104466155389082) (lf 104466155389082)) (node (lf 14832853149) (lf 9372026973210245202010) (lf 14832853149) (lf 14832853149)) (node (lf 3293515) (lf 7969714100451206758426) (lf 3293515) (lf 3293515))) (node (node (lf 15101075617) (lf 9371909845535072895004) (lf 15101075617) (lf 15101075617)) (node (lf 6912925767) (lf 8043645207327418089526) (lf 6912925767) (lf 6912925767)) (node (lf 57731273482311) (lf 1103492969447112726) (lf 57731273482311) (lf 57731273482311)) (node (lf 963856091224653852) (lf 891820483057057840) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 756683911430455428) (lf 1035926879670681652) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044928033423917192) (lf 8855401018067335692328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1827023) (lf 8265096213702441074752) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 693629112627183624) (lf 2007251) (lf 2007251))) (node (node (lf 10403094675) (lf 112159514984524) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 8265096202707324796972) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 8265123246295321624660) (lf 135804653084887) (lf 135804653084887)) (node (lf 3277079) (lf 5903651739295679725588) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 139646433427467) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 918833286741590068) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025162959) (lf 1144046255204073572) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440987) (lf 8560262112390119358490) (lf 3440987) (lf 3440987))) (node (node (lf 15235113123) (lf 7084324435803647606824) (lf 15235113123) (lf 15235113123)) (node (lf 7047094343) (lf 954863184614424630) (lf 7047094343) (lf 7047094343)) (node (lf 9076843046387410583718) (lf 134701180649508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 819747500486737960) (lf 7969903271426765963326) (lf 819747500486737960) (lf 819747500486737960))))) (node (node (node (node (lf 1138823) (lf 810742500255236140) (lf 8191327260602071187536) (lf 1138823)) (node (lf 810742502000967812) (lf 9371756729744811786280) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175256454401242972170) (lf 1144014369366933558) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 16108036326) (lf 134703328297008) (lf 16108036326) (lf 16108036326))) (node (node (lf 112710479126669) (lf 100064618643510) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 7527082324569524437036) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9371954901322555981888) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 936823494652854280) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 1144030862913814612) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220062870) (lf 1008900882584829996) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288983) (lf 981902374564741206) (lf 6510288983) (lf 6510288983)) (node (lf 3244337) (lf 5903651740395191353366) (lf 3244337) (lf 3244337))) (node (node (lf 121506840682645) (lf 7527082315773431414812) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 981883681524891700) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1103500665089097736) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506547) (lf 7674728330355460833316) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409392645) (lf 1080958477629521964) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 7527136365566029725736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 7896161328929044070458) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974479) (lf 1103503967650562116) (lf 1974479) (lf 1974479))) (node (node (lf 1433745) (lf 1008908580172857402) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 8486322023603420708908) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 8855401037858544992332) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 7969930263337716285448) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10256777044238822162438) (lf 1144034161180262490) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 7896026217641687826484) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1144031961552978006) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506491) (lf 8191210135125922136086) (lf 3506491) (lf 3506491))) (node (node (lf 10625612834976808796176) (lf 864776898415689756) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778691653) (lf 9372026952319524274228) (lf 6778691653) (lf 6778691653)) (node (lf 6913040483) (lf 1103489670777962516) (lf 6913040483) (lf 6913040483)) (node (lf 3441023) (lf 7674737338654227218470) (lf 3441023) (lf 3441023)))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 73735) (lf 73735)) (node (lf 7046766629) (lf 918826691014000680) (lf 7046766629) (lf 7046766629)) (node (lf 6376005711) (lf 1144016568390189114) (lf 6376005711) (lf 6376005711)) (node (lf 7583965233) (lf 7231790284410349322248) (lf 7583965233) (lf 7583965233))) (node (node (lf 5436088337) (lf 105562445217856) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 8486367059599694495788) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1035940072535146572) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 7453340366678639755276) (lf 3293449) (lf 3293449))) (node (node (lf 87970997764232) (lf 9060679780) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738356244527) (lf 7896071253637961613364) (lf 35738356244527) (lf 35738356244527)) (node (lf 14832804045) (lf 123153356193888) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 7969759136447480545306) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 1008892086491807772) (lf 2617548835) (lf 2617548835)) (node (lf 127008023044291) (lf 8855301946572114755638) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238713586335782) (lf 1103469879971020826) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 1035913685262712860) (lf 972891874627551280) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 352267) (lf 98965375615028) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 8855419032465845207080) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 954868682172563520) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 7231844327605877866504) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 112159246712908) (lf 12013723795) (lf 12013723795)) (node (lf 3691405335) (lf 954857687056285740) (lf 3691405335) (lf 3691405335)) (node (lf 135804250415255) (lf 1008922871475208276) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440925) (lf 7305658332095684329492) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 6715371533333206204444) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299327662) (lf 9371864822732938641460) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 140202699612375) (lf 1144040757646000230) (lf 140202699612375) (lf 140202699612375)) (node (lf 3375457) (lf 7453340377673756033056) (lf 3375457) (lf 3375457))) (node (node (lf 29140078370853) (lf 8043555127638289121320) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047012361) (lf 963870383869182006) (lf 7047012361) (lf 7047012361)) (node (lf 57731273498665) (lf 1103500666968145956) (lf 57731273498665) (lf 57731273498665)) (node (lf 864783496760524840) (lf 7674737355146901635140) (lf 864783496760524840) (lf 864783496760524840))))) (node (node (node (node (lf 1204363) (lf 864785695515344940) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 7822239234749645635624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 8043645209526441345082) (lf 120410282221763) (lf 120410282221763)) (node (lf 16108036264) (lf 134704670638128) (lf 16108036264) (lf 16108036264))) (node (node (lf 112711552835717) (lf 1080963975187660854) (lf 112711552835717) (lf 112711552835717)) (node (lf 95119165653132) (lf 8264952087519248678956) (lf 95119165653132) (lf 95119165653132)) (node (lf 5704933395) (lf 1144019866924908608) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 7305766411889671651336) (lf 17114783927) (lf 17114783927))) (node (node (lf 12147925125) (lf 117656804687958) (lf 12147925125) (lf 12147925125)) (node (lf 8120623157) (lf 94566053871660) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 8855446079352376918102) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424565) (lf 7010483406417541988374) (lf 3424565) (lf 3424565))) (node (node (lf 990878240020267148) (lf 7084369465202851627036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 1008905279289163828) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 1103466580496564236) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408249) (lf 8560262117887677497380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630814725) (lf 94567329103916) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 8265006128515753967656) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 9371909862027747311674) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175128751) (lf 1103500669249847366) (lf 16175128751) (lf 16175128751))) (node (node (lf 1433735) (lf 102263910498362) (lf 1433735) (lf 1433735)) (node (lf 91882494582086001678942224) (lf 7084387488397454164012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12544182333624451366932) (lf 8855419052257054507084) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140204310257855) (lf 8560262102494514708488) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 118209782145171) (lf 1035951068658057312) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 8486322028001467220020) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 999920078253867210) (lf 1008926171352268890) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 10805813393) (lf 918820093944234012) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 7896044233139708969014) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 1103509461987557396) (lf 1859779) (lf 1859779)) (node (lf 100064886702087) (lf 8560226090190170095654) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 1122439) (lf 981883683873701940) (lf 1122439) (lf 1122439)) (node (lf 57727649128457) (lf 954855486690852904) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027448519) (lf 8265060184905422045248) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 6272568599774962565128) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 1080969473014235200) (lf 14026940557) (lf 14026940557)) (node (lf 6863008549520194945170) (lf 7822338316140471222316) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232641372183) (lf 1144026463994839116) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7674728317161321299980) (lf 3244303) (lf 3244303))) (node (node (lf 118757994446984) (lf 1080990363735162982) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638576148527) (lf 8486367063997741006900) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 9371981940512506298464) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 7969849208440028119066) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 1144000075715608604) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 134700912214048) (lf 15638257863) (lf 15638257863)) (node (lf 85771236081692) (lf 1044953867785797680) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 1400971) (lf 864791193073483830) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1008898683561574440) (lf 11611234467) (lf 11611234467)) (node (lf 132505178595533) (lf 963875880085143616) (lf 132505178595533) (lf 132505178595533)) (node (lf 1108019663920054450) (lf 738665108900970504) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 7748434236364146507923) (lf 963886877818667092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7986405399) (lf 963864884968865836) (lf 7986405399) (lf 7986405399)) (node (lf 135804653068439) (lf 1035944469373681748) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211553) (lf 7453340371076686266388) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 756690506016423964) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298414) (lf 8486457135990288580660) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1144037465621479638) (lf 1103464381204840456) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3514795) (lf 7674728328156437577760) (lf 3514795) (lf 3514795))) (node (node (lf 55528894275589) (lf 9371720700947792756776) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047159877) (lf 981884782378696758) (lf 7047159877) (lf 7047159877)) (node (lf 66527500754985) (lf 1103486373450989606) (lf 66527500754985) (lf 66527500754985)) (node (lf 963862688294420520) (lf 7969930296323065118788) (lf 963862688294420520) (lf 963862688294420520)))))) (node (node (node (node (node (lf 286739) (lf 92368305684520) (lf 8560289157077627813956) (lf 286739)) (node (lf 99517413531813) (lf 7896017203845363302440) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094281) (lf 1080963973644058678) (lf 7047094281) (lf 7047094281)) (node (lf 66527500738601) (lf 1103509463195516966) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 80999653353768227677749252) (lf 954863185621057590) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 8855473075661373751336) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 981890278594658368) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 7305658325498614562824) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122309) (lf 1035944471588290644) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 8265123224305089069100) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1035944470581657684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559))) (node (node (lf 1279038238836817932) (lf 7527046286976412385308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4362477601) (lf 8265105214304626065460) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018385) (lf 1103475376321282056) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424615) (lf 8560262115688654241824) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 963864887317676076) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 8855256902879259574312) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698504387) (lf 7896125300132025040954) (lf 14698504387) (lf 14698504387)) (node (lf 925773) (lf 1103492972131467326) (lf 925773) (lf 925773))) (node (node (lf 7527046286980775231620) (lf 1144014369970962486) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 6863008545114027376684) (lf 4228259887) (lf 4228259887)) (node (lf 14295916691) (lf 1144019866925072448) (lf 14295916691) (lf 14295916691)) (node (lf 8121032793) (lf 7969876220142187741192) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136348821) (lf 117657073287254) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 1080958476622889004) (lf 8120705077) (lf 8120705077)) (node (lf 15101272279) (lf 117655798054998) (lf 15101272279) (lf 15101272279)) (node (lf 3211577) (lf 8560036930209727168534) (lf 3211577) (lf 3211577))) (node (node (lf 6375612447) (lf 819740902141902876) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1080962874132430900) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 1103496267310956556) (lf 123709622460577) (lf 123709622460577)) (node (lf 3539321) (lf 7231979452087373643814) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 837768495797583924) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 9371810772940340330536) (lf 2751782921) (lf 2751782921)) (node (lf 121509793800333) (lf 1080966172667314234) (lf 121509793800333) (lf 121509793800333)) (node (lf 1892527) (lf 1103500669920936016) (lf 1892527) (lf 1892527))) (node (node (lf 1140957193) (lf 963875882433953856) (lf 1140957193) (lf 1140957193)) (node (lf 3557187619) (lf 9371783753541599313964) (lf 3557187619) (lf 3557187619)) (node (lf 9003002018649834406084) (lf 1008918474770874444) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3318163) (lf 7674539165976971395084) (lf 3318163) (lf 3318163))) (node (node (lf 10805764233) (lf 123154631426144) (lf 10805764233) (lf 10805764233)) (node (lf 102816351084699) (lf 7527109350565335220276) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1035947769116541018) (lf 15101305051) (lf 15101305051)) (node (lf 3490121) (lf 8560262110191096102934) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454621) (lf 963856088875843612) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 7527136373262611120182) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 1103486372377247766) (lf 6778560549) (lf 6778560549)) (node (lf 819740903148535836) (lf 8560262121186212380714) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 9740061023700435124228) (lf 98962757812235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447385737) (lf 8265105207707556298792) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695947) (lf 9371864829330008408128) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 8191029983444245594120) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 1144019867529101376) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 8855401042256591503444) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162391) (lf 8560262104693537964044) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 131949449314315) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200686117051) (lf 7896125296833490157620) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364418591) (lf 126451891093604) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490135) (lf 7969903251635556663322) (lf 3490135) (lf 3490135))) (node (node (lf 12013854883) (lf 1144000075715772444) (lf 12013854883) (lf 12013854883)) (node (lf 7047012421) (lf 8265096208204882935862) (lf 7047012421) (lf 7047012421)) (node (lf 16577781927) (lf 1103500666699710496) (lf 16577781927) (lf 16577781927)) (node (lf 810740301231980584) (lf 8560172060188781084734) (lf 810740301231980584) (lf 810740301231980584))))) (node (node (node (node (lf 1204357) (lf 92367030124555) (lf 8560262136579375169606) (lf 1204357)) (node (lf 810742502202319010) (lf 8486313014205142695976) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1663051) (lf 1035927977907241014) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1103496269324222506) (lf 7584161833) (lf 7584161833))) (node (node (lf 95117487743109) (lf 981884783653765174) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 6715425585324827770924) (lf 26941055082509) (lf 26941055082509)) (node (lf 8855446076609906966672) (lf 1008911876358930496) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8523800663) (lf 8560036922513145774088) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 116556286296075) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974220161190) (lf 9371927868729675431980) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 981902373222563926) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 8191291198819703324692) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 8855211860285916020764) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 963869284357554228) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315872) (lf 1103490769484300296) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359091) (lf 7969849213937586257956) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1409359877) (lf 1008900883859898412) (lf 1409359877) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 8264979106917989695528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448843) (lf 8855355991966666555450) (lf 5436448843) (lf 5436448843)) (node (lf 630829) (lf 1103490773510832196) (lf 630829) (lf 630829))) (node (node (lf 81605370723245044590002182) (lf 954865384644313146) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8043600165833586163756) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 954875279242330188) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 7969885227341442498568) (lf 2089087) (lf 2089087))) (node (node (lf 47832446984211) (lf 119855828107354) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405189058061565992) (lf 7084369478396991160372) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1558297154224275530) (lf 9371981935014948159574) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7305766419586253045782) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 7896071240443822080028) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1035926878395613236) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 1103464382010146836) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359103) (lf 8560145025396877279270) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 864790093830291508) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 8265060171711282511912) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 9371981919621785370682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114652847) (lf 1103509466550960216) (lf 17114652847) (lf 17114652847))) (node (node (lf 3288473609) (lf 1008911878707740736) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 8043645201829859950636) (lf 12148170915) (lf 12148170915)) (node (lf 9003002018649834291348) (lf 112158239916108) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 7231889365801174908940) (lf 3211529) (lf 3211529))) (node (node (lf 14563942549) (lf 126453166162020) (lf 14563942549) (lf 14563942549)) (node (lf 102816283967642) (lf 837768494790950964) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305045) (lf 1144034160576233562) (lf 15101305045) (lf 15101305045)) (node (lf 3342667) (lf 8191075029336124031002) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454609) (lf 981870488727535644) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 8265006136212335362102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 1103496267982045206) (lf 57731273252903) (lf 57731273252903)) (node (lf 963856091493089308) (lf 936856480001851440) (lf 963856091493089308) (lf 963856091493089308)))) (node (node (node (lf 1138699) (lf 1080962875944468532) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 963862687287787560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 954868680830386240) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 7010456377123196321800) (lf 2007219) (lf 2007219))) (node (node (lf 12013707411) (lf 1035940073810214988) (lf 12013707411) (lf 12013707411)) (node (lf 134152566636692) (lf 954857685714108460) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610110881943) (lf 981901273710936148) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293463) (lf 7010456383720266088468) (lf 3293463) (lf 3293463))) (node (node (lf 837755303000948874) (lf 139647305891960) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015911309487) (lf 8486421107193269551156) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862871) (lf 139646433427556) (lf 140202833862871) (lf 140202833862871)) (node (lf 3490139) (lf 8560289133987883630618) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 7527046293573482151976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436399625) (lf 9371900852629469298742) (lf 5436399625) (lf 5436399625)) (node (lf 1908841) (lf 1103489671851704356) (lf 1908841) (lf 1908841)) (node (lf 837761898996252712) (lf 7969930293024530235454) (lf 837761898996252712) (lf 837761898996252712))))) (node (node (node (node (lf 1204359) (lf 819749699241558060) (lf 8560262142076933308496) (lf 1204359)) (node (lf 810742502202318980) (lf 6863008542915004121128) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 113813212455107) (lf 7527136375461634375738) (lf 113813212455107) (lf 113813212455107)) (node (lf 131957033582760) (lf 134703462531120) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 112711552868493) (lf 100062269456395) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 7822230229749414133804) (lf 95119165653132) (lf 95119165653132)) (node (lf 5839167571) (lf 1035933474257403968) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 972852292208689160) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 981902375571374166) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 9371954890327439704108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 9371927891819419615318) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309873) (lf 7010456384819777716246) (lf 3309873) (lf 3309873))) (node (node (lf 720662262378037388) (lf 810733701544968220) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 8855419039062914973748) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 1103503963624030216) (lf 123710025212113) (lf 123710025212113)) (node (lf 3539315) (lf 7969876235535350530084) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483134469) (lf 1080958477897957420) (lf 2483134469) (lf 2483134469)) (node (lf 1384489) (lf 7822284270745919422504) (lf 1384489) (lf 1384489)) (node (lf 5167996941) (lf 954865383637680186) (lf 5167996941) (lf 5167996941)) (node (lf 1974447) (lf 1103509465208782916) (lf 1974447) (lf 1974447))) (node (node (lf 1695889) (lf 102263910334522) (lf 1695889) (lf 1695889)) (node (lf 1433767) (lf 8855256905078282829868) (lf 1433767) (lf 1433767)) (node (lf 48933972254741) (lf 963882478497087564) (lf 48933972254741) (lf 48933972254741)) (node (lf 210015244501054) (lf 8191291192222633558024) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 12282159251) (lf 1144034161448697946) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115739) (lf 8043600170231632674868) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350171) (lf 1008926170010091610) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522875) (lf 8560145016600784257046) (lf 3522875) (lf 3522875))) (node (node (lf 10625756950164884652048) (lf 9371810766343270563868) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5704818693) (lf 1144013269855305780) (lf 5704818693) (lf 5704818693)) (node (lf 1892579) (lf 1103490770289606676) (lf 1892579) (lf 1892579)) (node (lf 3506559) (lf 7969885243834116915238) (lf 3506559) (lf 3506559)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 188423) (lf 188423)) (node (lf 57727112224777) (lf 9371864816135868874792) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 7822338327135587500096) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 7305577260705321746440) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 9371981929517390020684) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 7969849200743446724620) (lf 3195149) (lf 3195149))) (node (node (lf 972865490509791368) (lf 8053882891) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244511) (lf 8043645206227906461748) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832803997) (lf 1144037459110953056) (lf 14832803997) (lf 14832803997)) (node (lf 3391829) (lf 972862187813339162) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 1035913683048103964) (lf 2885984291) (lf 2885984291)) (node (lf 127008023109831) (lf 864791192066850870) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214755541699262988326) (lf 1103489671180615706) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 1080949681804935196) (lf 999913472794427440) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 614411) (lf 1144013270459334708) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 981877085797302312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7584096337) (lf 9371900858127027437632) (lf 7584096337) (lf 7584096337)) (node (lf 1859795) (lf 7305631303900850290696) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 112158239719435) (lf 14161207443) (lf 14161207443)) (node (lf 4228309031) (lf 9371900847131911159852) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 8855446078252865290324) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 7674593213570546450452) (lf 3490077) (lf 3490077))) (node (node (lf 981886983751221386) (lf 7084306414808068325404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019871287689398) (lf 7896161325630509187124) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 140202699612367) (lf 1144046255204139120) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408225) (lf 7969849211738563002400) (lf 3408225) (lf 3408225))) (node (node (lf 55528357437477) (lf 8264916056523206393896) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352517) (lf 9371909859828724056118) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642343) (lf 1103503965503078436) (lf 66528037642343) (lf 66528037642343)) (node (lf 918826692020633640) (lf 7969885260326791331908) (lf 918826692020633640) (lf 918826692020633640))))) (node (node (node (node (lf 1335435) (lf 864785695783780396) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 7896026211044618059816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 8265006138411358617658) (lf 13758980291) (lf 13758980291)) (node (lf 1859787) (lf 134705073340464) (lf 1859787) (lf 1859787))) (node (node (lf 112711552966797) (lf 1080963975456096310) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611177100) (lf 810742497637990444) (lf 11611177100) (lf 11611177100)) (node (lf 6107619411) (lf 1035933475465379904) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 7674701293364533772296) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 117657073123414) (lf 14295408773) (lf 14295408773)) (node (lf 4362526761) (lf 1144008871808630828) (lf 4362526761) (lf 4362526761)) (node (lf 8120901717) (lf 1008923972329013334) (lf 8120901717) (lf 8120901717)) (node (lf 3506485) (lf 7231844335302459260950) (lf 3506485) (lf 3506485))) (node (node (lf 990879889489035404) (lf 7527091322972686172188) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 8855446060660679245876) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 1103469879031496716) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424633) (lf 8560289139485441769508) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9463472261) (lf 1144008872681259052) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 864783494143279144) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 8855446063959214129210) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114734799) (lf 1103503967784779846) (lf 17114734799) (lf 17114734799))) (node (node (lf 1695879) (lf 1144016568994218042) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 8264979109117012951084) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531270608053633044) (lf 981896877006602316) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17114587327) (lf 8560289124092278980616) (lf 17114587327) (lf 17114587327))) (node (node (lf 963870385950048390) (lf 1035951068926492768) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371814563866) (lf 8855256909476329340980) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 999920078253867162) (lf 1035947767908565082) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293511) (lf 7969885235038023893014) (lf 3293511) (lf 3293511))) (node (node (lf 12953329821) (lf 954848890963263516) (lf 12953329821) (lf 12953329821)) (node (lf 116561924366530) (lf 8264979114614571089974) (lf 116561924366530) (lf 116561924366530)) (node (lf 1859747) (lf 1103469879702585366) (lf 1859747) (lf 1859747)) (node (lf 756690508365234204) (lf 8191327237512327004198) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 1237127) (lf 981883684142137396) (lf 1237127) (lf 1237127)) (node (lf 7046766601) (lf 8855392010868080934952) (lf 7046766601) (lf 7046766601)) (node (lf 14966989007) (lf 918839883811356736) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 7010438362724686807048) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 105561169854471) (lf 10805715081) (lf 10805715081)) (node (lf 1482805) (lf 7896125292435443646508) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8043744303011894837332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293455) (lf 7969876222341210996748) (lf 3293455) (lf 3293455))) (node (node (lf 118757994430600) (lf 126452897874022) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638576148511) (lf 8855301945472603127860) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 1080987063925211232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539285) (lf 8560145018799807512602) (lf 3539285) (lf 3539285))) (node (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575865442438) (lf 918834386253217846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638257831) (lf 1103486373048336416) (lf 15638257831) (lf 15638257831)) (node (lf 1144000076319801372) (lf 1044957166320730160) (lf 1144000076319801372) (lf 1144000076319801372)))) (node (node (node (lf 1663115) (lf 864791188308672523) (lf 1663115) (lf 1663115)) (node (lf 12550774955) (lf 1035920280117870632) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353743) (lf 8486466149786613104704) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007253) (lf 8560027915313891016712) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 1008922873824018516) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 8486466138791496826924) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1080980466318475348) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244321) (lf 7674701299961603538964) (lf 3244321) (lf 3244321))) (node (node (lf 15944730714125) (lf 8855193845887406506012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 8855392017465150701620) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479630) (lf 1103466580228128776) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391845) (lf 7674737335355692335136) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 6715425583125804515368) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973254153) (lf 1008906378800791606) (lf 5973254153) (lf 5973254153)) (node (lf 7047274537) (lf 1103489671985922086) (lf 7047274537) (lf 7047274537)) (node (lf 981877086803935272) (lf 8191291225207982391364) (lf 981877086803935272) (lf 981877086803935272)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1035920282332479528) (lf 7969930297422576746566) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 8043591156435308150824) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047159817) (lf 100063612010550) (lf 7047159817) (lf 7047159817)) (node (lf 7047258153) (lf 134701583302698) (lf 7047258153) (lf 7047258153))) (node (node (lf 81000833945388945089052676) (lf 954863185889493046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1035920281325846568) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670284) (lf 8486484164185122619456) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147479) (lf 7674593206973476683784) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 1035944471856726100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015642742935) (lf 981879283478380588) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1080980466855444564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227943) (lf 7674737328758622568468) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305586188) (lf 7895981168451274506268) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441187619047604256) (lf 963869283015376948) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018337) (lf 134699301601288) (lf 53332690018337) (lf 53332690018337)) (node (lf 3457383) (lf 747687701318516772) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 963864887586111532) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 819747499211669544) (lf 127005338443943) (lf 127005338443943)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 925741) (lf 1103496270666399806) (lf 925741) (lf 925741))) (node (node (lf 253969) (lf 1144014370239397942) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 7084369473998944649260) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 954875277900152908) (lf 14698602707) (lf 14698602707)) (node (lf 1693419988264484952) (lf 8191237149027105013768) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 117110136283269) (lf 1144031962157006934) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606761) (lf 9372026947921477763116) (lf 8120606761) (lf 8120606761)) (node (lf 15101272277) (lf 1144031961552814166) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 882787994900496406) (lf 3227961) (lf 3227961))) (node (node (lf 2080595991) (lf 7527109337371195686940) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 98964100382772) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 1103500665357533196) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3187075) (lf 7305766428382346068006) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 837768496066019380) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 7822338313941447966760) (lf 7046766631) (lf 7046766631)) (node (lf 990906280989769924) (lf 102262635266106) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2089167) (lf 1103503968455868496) (lf 2089167) (lf 2089167))) (node (node (lf 2214731789) (lf 963875882702389312) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 7527136367765052981292) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406036) (lf 9371954907919625748556) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 14563942551) (lf 1144037459715145824) (lf 14563942551) (lf 14563942551)) (node (lf 104466155454634) (lf 8264979113515059462196) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853205) (lf 9371981937213971415130) (lf 14832853205) (lf 14832853205)) (node (lf 3162443) (lf 7010483408616565243930) (lf 3162443) (lf 3162443))) (node (node (lf 12953329809) (lf 8486466129995403804700) (lf 12953329809) (lf 12953329809)) (node (lf 116561924366468) (lf 7822284278442500816950) (lf 116561924366468) (lf 116561924366468)) (node (lf 13134550210374361710628) (lf 1103489670912180246) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 819740903416971292) (lf 972881979022753840) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 11342520453) (lf 98965375451188) (lf 11342520453) (lf 11342520453)) (node (lf 92919873962120) (lf 963862685945610280) (lf 92919873962120) (lf 92919873962120)) (node (lf 14966972615) (lf 7896161332227578953792) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 5903651732698609958920) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 1144019867797536832) (lf 1812127763) (lf 1812127763)) (node (lf 134152566751396) (lf 918828890037256236) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748167) (lf 963886876543598676) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211543) (lf 7231799298206673846292) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 131950724448368) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691372719) (lf 8043699249423435006004) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195735) (lf 1144040757645852772) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359067) (lf 8560226083593100328986) (lf 3359067) (lf 3359067))) (node (node (lf 15235080355) (lf 6641602578033813061672) (lf 15235080355) (lf 15235080355)) (node (lf 4765294601) (lf 954863183272247350) (lf 4765294601) (lf 4765294601)) (node (lf 15503777959) (lf 1103509462792863776) (lf 15503777959) (lf 15503777959)) (node (lf 819747500218302504) (lf 7674737351848366751806) (lf 819747500218302504) (lf 819747500218302504))))) (node (node (node (node (lf 1335429) (lf 92368305848360) (lf 8560289158177139441734) (lf 1335429)) (node (lf 774711505958748292) (lf 8855247895680004816936) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99739700883462732043010058) (lf 1080963974181027894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032745) (lf 1103509463463952426) (lf 8121032745) (lf 8121032745))) (node (node (lf 112709673787525) (lf 1008906381149601846) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703013) (lf 6862999537914772619308) (lf 3288703013) (lf 3288703013)) (node (lf 1080987069898670224) (lf 8855446067257749012544) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8523800631) (lf 882780298319101960) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 116557561659476) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161174) (lf 1008900881242652716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973401685) (lf 8486484176279750525014) (lf 5973401685) (lf 5973401685)) (node (lf 3178801) (lf 8560226080294565445652) (lf 3178801) (lf 3178801))) (node (node (lf 121506572230805) (lf 774704905868115996) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953567392) (lf 9371909858729212428340) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457250336) (lf 1103492968507588616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391859) (lf 8560145024297365651492) (lf 3391859) (lf 3391859)))) (node (node (node (lf 2483101701) (lf 94567060504620) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 837761896379007016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 918836586618650682) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974503) (lf 1103496271069052996) (lf 1974503) (lf 1974503))) (node (node (lf 1187979) (lf 954865384912748602) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 8264961094718503436332) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 8265105227498765598796) (lf 14698569875) (lf 14698569875)) (node (lf 210015244697694) (lf 8191246156226359771144) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10256632915856606773254) (lf 119854821228555) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732671016) (lf 7527091336166825705524) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1558297154224275482) (lf 1080981566367072342) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 7674701301061115166742) (lf 3391803) (lf 3391803))) (node (node (lf 1318945) (lf 864776897073512476) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 9371981916323250487348) (lf 5704884293) (lf 5704884293)) (node (lf 1013430876934635680) (lf 1103469879568367636) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 7305793449980110340134) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 918833289090400308) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 918826689671823400) (lf 57727649128485) (lf 57727649128485)) (node (lf 990906280989720716) (lf 1080966173204283450) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262184165550) (lf 1103509466953613406) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 5435957257) (lf 1008911878976176192) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 8265006130714777223212) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 1144026463994675276) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 7674611223571009454092) (lf 3227913) (lf 3227913))) (node (node (lf 14563844233) (lf 131950455947364) (lf 14563844233) (lf 14563844233)) (node (lf 1564735) (lf 7527136372163099492404) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 1035951066443448416) (lf 15101305037) (lf 15101305037)) (node (lf 3211601) (lf 7969741122048971030554) (lf 3211601) (lf 3211601))) (node (node (lf 1008911880453062800) (lf 1008892085149630492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211393151171) (lf 864791190724673590) (lf 118211393151171) (lf 118211393151171)) (node (lf 56631493189671) (lf 1103500666028621846) (lf 56631493189671) (lf 56631493189671)) (node (lf 1008892087766876188) (lf 972885277557686320) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 106507) (lf 98965107179572) (lf 106507) (lf 106507)) (node (lf 127554691580040) (lf 9371909852132142661672) (lf 127554691580040) (lf 127554691580040)) (node (lf 6510223437) (lf 8486457142587358347328) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 7674539163777948139528) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1080976070084001868) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8486457131592242069548) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 981901275053113428) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 7969687075554907602964) (lf 3375389) (lf 3375389))) (node (node (lf 981870491076804746) (lf 6346436651858344083484) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200551866551) (lf 8855355988668131672116) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202833862863) (lf 1080990362460094566) (lf 140202833862863) (lf 140202833862863)) (node (lf 3539291) (lf 891800691847594016) (lf 3539291) (lf 3539291))) (node (node (lf 1351717) (lf 7822194198753371848744) (lf 1351717) (lf 1351717)) (node (lf 7047159879) (lf 963870382527004726) (lf 7047159879) (lf 7047159879)) (node (lf 66527500755045) (lf 1103490771363348516) (lf 66527500755045) (lf 66527500755045)) (node (lf 864783496492089384) (lf 8560226103384309628990) (lf 864783496492089384) (lf 864783496492089384))))) (node (node (node (node (lf 1335431) (lf 819749699509993516) (lf 8560289163674697580624) (lf 1335431)) (node (lf 1368103) (lf 7084369471799921393704) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 7822284280641524072506) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638249640) (lf 134703730999344) (lf 15638249640) (lf 15638249640))) (node (node (lf 95118293049477) (lf 100064887078966) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611226276) (lf 7896017206044386557996) (lf 11611226276) (lf 11611226276)) (node (lf 6107603027) (lf 1080969471202197568) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 1044909887320358920) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147990677) (lf 1008923973335646294) (lf 12147990677) (lf 12147990677)) (node (lf 4362526773) (lf 1035922479141126188) (lf 4362526773) (lf 4362526773)) (node (lf 8120901719) (lf 1008923970986836054) (lf 8120901719) (lf 8120901719)) (node (lf 3375413) (lf 7969687076654419230742) (lf 3375413) (lf 3375413))) (node (node (lf 990879889489084564) (lf 8855247889082935050268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 6644342851) (lf 981883682867068980) (lf 6644342851) (lf 6644342851)) (node (lf 123710025212065) (lf 1103509461182251016) (lf 123710025212065) (lf 123710025212065)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 94567060668460) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 7896071247040891846696) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436448837) (lf 9371900854828492554298) (lf 5436448837) (lf 5436448837)) (node (lf 17114734823) (lf 1103492972668338246) (lf 17114734823) (lf 17114734823))) (node (node (lf 1433739) (lf 102263642062906) (lf 1433739) (lf 1433739)) (node (lf 1564847) (lf 819749698234925100) (lf 1564847) (lf 1564847)) (node (lf 1531272257522516036) (lf 9371909871923351961676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 17114783967) (lf 8560226073697495678984) (lf 17114783967) (lf 17114783967))) (node (node (lf 14429642899) (lf 123154362826848) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 8264961099116549947444) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 8486511200076538052698) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 10625756967207516225552) (lf 918820092602056732) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 7084387493895012302902) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1103496267847827476) (lf 15504007363) (lf 15504007363)) (node (lf 3539327) (lf 8191246172719034187814) (lf 3539327) (lf 3539327)))) (node (node (node (lf 319495) (lf 963869285364187188) (lf 319495) (lf 319495)) (node (lf 3288670217) (lf 7896161319033439420456) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 7896125303430559924288) (lf 6375989323) (lf 6375989323)) (node (lf 16175145169) (lf 7674512142180183867400) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731940489) (lf 1035933476740448320) (lf 9731940489) (lf 9731940489)) (node (lf 12550824099) (lf 864785694508711980) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470487) (lf 1080976068808933452) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244301) (lf 8560145011103226118156) (lf 3244301) (lf 3244301))) (node (node (lf 118757994446996) (lf 9329115236) (lf 118757994446996) (lf 118757994446996)) (node (lf 69823350956091) (lf 8265006135112823734324) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832738461) (lf 8855473106447699329120) (lf 14832738461) (lf 14832738461)) (node (lf 3424597) (lf 7305766421785276301338) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 1080949679992897564) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 9371810780636921724982) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400238713586106406) (lf 1103509462390210586) (lf 13208400238713586106406) (lf 13208400238713586106406)) (node (lf 85770967646236) (lf 1044949469739221040) (lf 85770967646236) (lf 85770967646236)))) (node (node (node (lf 1155211) (lf 837769595309211702) (lf 1155211) (lf 1155211)) (node (lf 11745468587) (lf 1008898682219397160) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461298487312) (lf 8043744292016778559552) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 7674566185375712411656) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 112159515148364) (lf 12013756563) (lf 12013756563)) (node (lf 4228309015) (lf 8043744281021662281772) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 1008922872817385556) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522845) (lf 8191102047635353419796) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 7527028272577902870556) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689390) (lf 8265096207105371308084) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 140202699579599) (lf 1103458883646619656) (lf 140202699579599) (lf 140202699579599)) (node (lf 3440993) (lf 8560145022098342395936) (lf 3440993) (lf 3440993))) (node (node (lf 55528894308389) (lf 774711501595705384) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094341) (lf 981884781036519478) (lf 7047094341) (lf 7047094341)) (node (lf 7584161895) (lf 1103509463061299236) (lf 7584161895) (lf 7584161895)) (node (lf 954855489039663144) (lf 8560181070686570725444) (lf 954855489039663144) (lf 954855489039663144))))) (node (node (node (node (lf 1597579) (lf 918828891312324652) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 8043600163634562908200) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 864793389747929146) (lf 14698520779) (lf 14698520779)) (node (lf 1663147) (lf 134705744511024) (lf 1663147) (lf 1663147))) (node (node (lf 6346382602072256233604) (lf 100064618807350) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 8855247897879028072492) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 9371981922920320254016) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 7969849198544423469064) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295670933) (lf 1035945571099918422) (lf 14295670933) (lf 14295670933)) (node (lf 8120705079) (lf 8855473077860397006892) (lf 8120705079) (lf 8120705079)) (node (lf 8120967257) (lf 9371954913417183887446) (lf 8120967257) (lf 8120967257)) (node (lf 3522869) (lf 7305658333195195957270) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 7896026204447548293148) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 1008905280631341108) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 134699570036748) (lf 123709890961617) (lf 123709890961617)) (node (lf 3449251) (lf 936839987327270950) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 819754097288069172) (lf 11074084997) (lf 11074084997)) (node (lf 3288670247) (lf 8486367057400671240232) (lf 3288670247) (lf 3288670247)) (node (lf 112713566560397) (lf 1008908579166224442) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734767) (lf 1103509465343000646) (lf 17114734767) (lf 17114734767))) (node (node (lf 1695919) (lf 918839886428602432) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 837764095402262572) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 9371927886321861476428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140204243140798) (lf 7010429357724455305228) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805764245) (lf 1080987064931844192) (lf 10805764245) (lf 10805764245)) (node (lf 1414162721943142426) (lf 819754096281436212) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253801626) (lf 1080983764853358682) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408201) (lf 8191246163922941165590) (lf 3408201) (lf 3408201))) (node (node (lf 15100813469) (lf 9371900838335818137628) (lf 15100813469) (lf 15100813469)) (node (lf 954875284410613892) (lf 837769592960401462) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047258211) (lf 1103472078725873686) (lf 7047258211) (lf 7047258211)) (node (lf 774704907143184412) (lf 8560262118987189125158) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1368199) (lf 1008905281637974068) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 954855488033030184) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712335) (lf 8486421113790339317824) (lf 1712335) (lf 1712335)) (node (lf 811091) (lf 7231799291609604079624) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 105562176946240) (lf 14026940553) (lf 14026940553)) (node (lf 3557187621) (lf 8043699245025388494892) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 8265105231896812109908) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326223) (lf 8560172032700990390284) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 126453166309478) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 864790092555223092) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701915) (lf 9372026976508780085344) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359063) (lf 7674737332057157451802) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 1035913684256079900) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 8855355989767643299894) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608413863) (lf 1103489671583268896) (lf 128108608413863) (lf 128108608413863)) (node (lf 1144000076588236828) (lf 7305793463174249873470) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1155085) (lf 864791193341919286) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 1080956277062664232) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353741) (lf 8855401031261475225664) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007221) (lf 747672308155727880) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122323) (lf 1008922874092453972) (lf 46732801122323) (lf 46732801122323)) (node (lf 93696104730988573316399126) (lf 8855401020266358947884) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061571270) (lf 116556286427220) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277089) (lf 7305793440084505690132) (lf 3277089) (lf 3277089))) (node (node (lf 18143888187405) (lf 756690507358601244) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 954862085102796852) (lf 4362592305) (lf 4362592305)) (node (lf 1144037465621446862) (lf 1103469878763061256) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3457381) (lf 8191246169420499304480) (lf 3457381) (lf 3457381))) (node (node (lf 95119098552483) (lf 7084360464600666636328) (lf 95119098552483) (lf 95119098552483)) (node (lf 7046995977) (lf 8855446061760190873654) (lf 7046995977) (lf 7046995977)) (node (lf 66528037642341) (lf 1103490771497566246) (lf 66528037642341) (lf 66528037642341)) (node (lf 1008898684568207400) (lf 8560226106682844512324) (lf 1008898684568207400) (lf 1008898684568207400)))))))
set_option maxRecDepth 524288 in
private def p35269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22213ac07304e902160378084882301d420843cd80b20f3210ec0570439086e02b821a843f015c10f413180aa04c2099c055026504be02a812e881f01d4207441380ea104a043c06f010d022e037808a8ef71e7c3c847638f3e1e123a3c79f0ec51d063cf87408e431e7c39046f18f561bc2393c7970e4d1b663d386d88e771e9c3a347398e761ce239ac73b0e691c7e39d871e8def1cec37b47798ef61de23b6c77b0ed91d963bd87648eb71dec3ad47458ef61d1237ac77b0de91dfe3c587868e871e2c3a147718f161dfa361c7af0d851cae3b8872a8e531e2439446ff8f121bfa380c7a90e0119963ca86648f1b1e4c33246c38f1a1992003c6c3000d1b063608006a21b032c029910c8e93015c3a450db81ce015486d507f80f641fa821c0612085411e06f9046a0a70384829442780fa109a052c0770149028e03b80a285d719fc175503380be40ca116c05f045908ce02f8232845f017c117423180be08c2141c07b050540f603d903c898f19f426343d980c20f6209ec05d0279028603b80a0813f01dc04f44cd8cfa1332264c67d0991131633e84c4899719f426542e98cfe0ba2176c67f05d940b603c902c82df01e40b7416d80f205b20b9c07902e50f6e03083da87bb01841ee43d780c20f5a833c67f20cd41861d09060a04f017c813510da21a019238ac5bb004d1ba6066871483671ba40d95123804a084a890c5a5091d0f7e03083de800b0904002511f8afa15fc57bc4a70a81001606680048e9b158457b47378e6e1d3288ec023001a0f0a035c05b00d5446e0758026959b2a6458583251599446609a80faa22f076c1075115807a1844035511388ba0302371c7890dc5432e37481b68e930a9c86546db8f521d22056c0ad0db604c2888c2fd0009435601580888dbf1b7c05646d98db202b23c7c7ab0f1e199250ac35714291c2e367871284330e0c15e400580a6437c3b8870b0432001400190d4a1bf014c36986ed21bd1be605686f9036d443e0ee8298a21b1cb40d946d78d9e1b5a885c49d0aba14ba397c7b10dfb1eac39746e98dd21bf23a8c2b306ed1b1e3638750a21306bc1c651078a12051c27f5105869e0e32364c6c90eb5440e248858ca20314bc87fc7b10ed31eac3b4479d8f3e1e7236ec6dd015943f63b2877b0f691d563d58754a1f70b0c19d50f9844a0c3287bc229061943d634685610d6543ce1a7838aa1e30b1c1af833aa18b036486250ef8e6a1cec3b7852e8f5b1ebc3d690aea1db117c06050eb88d615f2872c0d721c91c1e3cb87068e5b1bf4367c7970d9d1c5602b824121d51c363d7872c85771c3438a82baa1d700b403246d58f521b52864d0c9057543a60e28390a1c3015c87050e781920a3415d50e580ee00f404f46c7815a1b1c36f50e38526084a870c1d70435437e0328001025d414601f9050a1bb021415c90d18daa1c563d4871088b301f422c80c08dd31e5c37446db8dd21e5c36d46c58d8a1c52862c07703224312372c7a70dc9431e03280ad218e1b2a381d0d10e05436e0d3812ea1b31e9c38150d781b20e4237cd0c70df105c603c81708dd71bac3c48708a1ab04bc03290d38dca43463d386caa19f0b8401b81fca19b1b14385421585660c42106c20d001e08520bac07902e9432e0eb821882eb03c40ba50c9815a1c3c863c7a70db14316021809ea187017c15981db045d430634186b1206340c435350458082411285fc07902e942f6350813905a60c3a83dc51f08ea182483d41e783ca079c33d50818aae4202364c6c90f4542ee33e86aaa17306bc2c650b780d2056a85ac139062142ce34285f90d4d42c60b08180a15f1a0c3595085a10a1cb238cc7ab0e3142b608b90a58cfe4292855c0e1039d42a60d78390a14f1a441e584dca14b0b2417450a3a12a1632850c3251539427e0ef8026a13b1d5c25c509b808a083a84cc68f0d65425e2c590958eaa1eac3ba50938cfa127c29185550232131a848c67d0596047c174508f892e12e2846c5490d551e463c886648eaf1e7c3ab47678ece1ebc377508b81c20e42844c753210f1ebc3b350858f5e1e62841c4dd0ea61d7e3d7875e8e371e7c38d50818382024c0cc507f855e0a0a83ec549083e111a83dc6a720f3162c248c79d0f3e1dda243c487016a124283bc50f20eb125425b5073801a008c1df50719dba0a347e7506f86ca0d22283c3a10a0d0b9e33f82e6a0db41b475983eb1d5941b68358eb707de3aaa835c40107d23ac2832c57920ca1412834c7890dd5419e16582e6915f01ec1a688aea0cb15e434c857ca0c702e405e802683bf077c0f0867aa0c3018423083d6a0bf11ac06044b181de12c282ec54f0895416e33786750a0541662288476a0af153c22750558162073a829c59d08ba123a828c05b04ca01aa827c10d0406009a283c07d08c2109a280c5070ce21402826c5a30d5516562ca86aaa097116c824c06107320f62823c45b091d411602d80df00d5410e22d83d6a08319ac81fc5570d5540f60f18282a0771e6c3bec7ab0ef940e633590378a9e1aaa81ac6790ce208a418850338bce409a818c799205f1ebc3d6502d81f205ba815c4a3094a009a814c2c706a20ce2813c1e3055a08ca812c55d093a14b280dc51308de406a811c5170a3e31e2810c31f0652289280fcc810a26324280ec47108ea331280dc3cb0811) (ReplayFast.packedGroup 6 0x1fe424b851b1ce21a9c1ff84b68ff321543fc82ed040a240c31588229ecb006c0a2813d23ba0d6c1ae8f610a360c6c9404f61816e01f403b806d003a01e47778f651d8e39c419082f50066014c06280651e9e1b2c11986d908aa179c7b047c38f8e0c6c8bf87c2a5071f1c936816124fb01dc03c927d1ddd218618d8860a50345fc42a527f80ee01e424b851b097249f67a5817f1d8d49ee2b685a8a4f318ac44b5277891e112a93ac8bb24e61aaa465c8cb111949ce00d800b0cfe19f409448cb863e232a938c31f0f9149862af852ea10301f403c8af6917722ec93088bb003604f484987ed017202dc009807700f20dcc0de908124d206540cc80fd022e152c93888830c52225a938c07d00f60b1c344831b10aa218442e84970a3612e43a986c30b621882930d26124df06f41c6526180fa01ec933811724c149b6443851b112149ae461851b119d49a603b80790aa206fc0cc5267a4ce21fc1928842a4cf0c7c18d884ca4cb498c28d88c306a2221a931c8cf06a2224245dc8bb037a04fc45188e300fa01ec18b887324c30ba433b8620917701dc03c8195022e228c43983170722238a455c6c90971211e3bd87b28fdb22ac1c888bb10f204fc18d8321108e1fb417688b5040a18ac40c525f9dda05fc7614ebf82f205ec75f48ab917622ac18f8878a4bb0ab40f1822ea4b7296c1d88a4683d704e424f84c50a061414233904883d307a40f5867aa4b31da43ba858ca4af1524906525582360bb2929c68b0d61494623483dca49f0774141524da49a3a5c1228fa2a49b096411f82571d191eb63d68798a493017492451c9894e4722925d245018201e41a6524980c21402923c5e70465021636b8084a48b01ec15780c0a48703dc85f40ad80aa02b2920c04d004d48fe2db869f0cf548f604a8298a47703c409e523989d248de23383dca4031184900523586860abc1b9523386c20b441a352318aae02740ce522f891616aa916c60b0bfe282a915ca0f0c0a2e92914d2230ac21d4c913d02f0d5d44261a79108a44b072c1c84f2185ee3c82911c4950a1a12e2910c5b30d85485e24a9216a14712542868561214612e290fc50d0ac2487687a921b8b1a48663bc87b4a42f143487a84b9242b1d5c3d95213822e0ba2908c11f05d1483e2a684c4a41b129c29e520b81d605b2904c6f10ee9481e2a586aaa40b0abc1bc520389421312900c3a107b10f1e02583c0877b0ef400883c6a3ff036c05151fd808e47ee21f839b077d47e62af858ca3ef151c25084c6a3eb107c8c451f385960d328f8c65f096d47be24a91ed8eaa12da8f5c4a1099547a616582e8a3cf04e48f2c6a10a11478e16491d6a3c31a8418751df893e13228eec49f098d476e16482eaa3b3156c85751d78d4204e418751d584fa0d328e9c549083e14ea8e8c54b2391473e3aa8561239b1dd42c551cb8d4204e42918502a39305a429e51c78abe14c28e2c497213b42743b551c3855e0dda8e0c20522d5048e09184caa37f11b42c551bd8a3612e425b80fd075a067422781af08da164a8ddc4a10a7546e633386aaa36f19ac35541c38c7e18f406081c3090a16aa8dac63f0181070e0e180c0a36704642634185820606128d8c70d0ddd46be13e8346a35b0b2c1a351ab85860cfa8d4c12505d9469e0d88182a34b44242c651a388ba121406051a1892e14ca8cfc2af06860dea8cec07701b20302840c5572102030403b8198a33715242a05199808e02828b0c0e122c1444e0709112a32f19fc1084efb8aa20672769cf591df605f47695195807a02828c9c5712323129c29d518f81e205b237dc2f7025d06d604286fb0369463607b82cb02d9462e1c181a32219462625385450ace14ea8c3c13d09da05728c2c0eb031205b28c1c20d041e0b3417440f982da05c407c853aa253012c89451818cda1aaa38ac5bd0e2945fe33f86aaa2fb154c85d517b8aaa1aaa8bcc56d0b4d45de1d283a30cf545d62a7844685fb0bf407287490dd604ba8b9c2450e9145c63d783bea2df15540cc516d88d20f628b5c2c905cd45a634c856d0d7d459e17c8748a2cb1544355516380ba03028b0c59d039d457e2a986aaa2bb0de4168834ca2b7193c8acc5b50c41455e31980c0a2ab03a409e46fb8daa1bea8a9c03f00d545463d783c2a28f11ac8a3513f88ce44fa8a7c39907ad417e15b905ea293119c8a4514d8b6a17aa8a5c2f921b61bac10f4665892e19928a4c4f907b944fe1cc913e85770aec3a451478d7a44c28a2c2f921b5450e1618338a283154c263513f89f20f5a89ed0690d8144ee22d8488a2730e6427483d6a26f0e641df5135804a0f02899c1df041d199639a8664a2630adc327512f82220804013512d856e0dca371c6e30d8144ae31085bd042544a626183c28e13077c10942bb8e121ca4195427585420aec13a51278d7a449615b8378a247008407982e9042544563a486eb21b5437615b80c0a1ab1d943c6506d8dca436a835c0d700d5413e06d84430145407e1cc83c2915f153c0e747af873e0e7433d47ab80ca434c86d47a98ef2162a3cbc0c9006a0a343cb47a781c21222189c497075e12da185c30b0ce60c4a3cfc01122451e5e03790dc8f2b046c8274219854a08623c9c5ed20d91e4603c88ae8f17408c80f478980b644523c3c06f21a91e16201906a80cb014c032408980de)) (q (ReplayFast.packedGroup 6 0xecc25b435d8a8a0d723fcc07d00f2124c24b919b10511efe40b806d0ff201dc03c88010f7e04640cd4801810220a40b087f910121dbc41388010a16072c42e8156904f209c4168527039649f442ec31b023e204a413c0811052442c413831b093e148c409811f098d2026040882902c20b1c05c80790e6a43c419d883d069e202442e85270a4620b441385790aba0bdc78c485d80f20bdc78b48098a3e20b48b48517104d1fe62a987ed8faa207a3efc3c308991f563148830838b01dc03c81c48f9f18ac45a47c78a9a14848ee47c38f8620142f788088f8717ec302894c8e4301f403b847f08950d7603e80790ad214fa0e2c551038a06621adc62b11d5020603e80790a8e0202198c65b09710aa61af835a85171c7c3ae408189421502036c28b016e1fb445d806d05520d741bd88a301021a4c320895e81031fb415488bb00da006c09e828b0fb6228c16380b706ba0dec279893102c20cec39986f5010242a40c142ff8c56255a040c7ed00da006c09e828b11460b1c09582a911761f6c05b835d06f613cc498816106761cc439082ff0e661bd403b807b0f86060407e80810206243c24f8523098e154c47b8083053220ea040c03301fa0df443982ed0f8e203c19882050e5220ec368808100ca01ec03c8391028a39ac1448e688f8f01e411f82450722051473547c3a1520a2a3ddc02b00c910ce0f7826686bb1f6c45182c706ba0cec39887330e421db421980791146006c09e812b06a63bb40a381451eb639b43dd82ff0cb61a04347896d09e61afc498855b0a5d1eee03b80791d860314019807b1ea202e400f82a7048a075c03286cb21b2086c2e483f107b23d5a1aec01b114604f403e807700f2058449884a72312466c2798543128a10cc47b896d0ab63b4c75f9099085a1ed43bc858e85170aa403688bb0fda006c09e80b706e6228c47187db058e02bc03e807905161cd419d81611262129c8c4919b06ba150c0e7894511ee1ed42ad81b10ef2163c2168f728517238c03b807b0f6e0d74498816105160c7418b883b101e0d54439435d80fa01e425384f30a8625b41adc55b21310a2e03b80791d8601ec1458f50855301b43f690f311460d44471406d91761fb400d813d00da0aa43e384350ff20d6c0b0835d0f7613cc313892a8f770d3c3ef84330f9d0d7640b882906be13cc41e435b803604f43e3834f015e01dc03d807910aa1a648b486bf09da0d6c0e7835d0aa649947aa8f531d8e3d2c144838310390d7693180b9015e01dc03c848d0faa0d741a888db103a11cc0418ec486bb1eec44e435b803604f442a8699069e1afc276916908660e340a2835b113a189c40b435b86b60d747b087c30c4e18ac4a847c3906a20b428d87c31045215605c80b700fa01ec8ad47f985520d3c1c587f88f9f006c09e807d00f205843e748018a3e20b23fcc7ed055218c43efc7df114e0d5c43f47df86a20d7c47347d5917e0d4444147cf8faa1f3c73884a709da150a3eac93506be22323e7c07d2312151c936835f1292146c48947c7869e1f1c1af87df0d3245a435f87cf0ab60d7c3ef86890c6241ec3ea443580ee01ec14c42a9855210d43f5c13f07211f0e2a987bb8c4a188c47544f380fa01e425385730a8510d61548435016e01f403b800b00f6007414c8391028a18842da867704660ba48958266886b01f403b800b00f6007414c8621041e19dc1758ec8886704fc1c642a980ee01ec154887f24ce0ca43f59279102e0d56102829a855322ec93880b706e601b445d87ed003604f403e807700f20aa446584a72312150c2a3854909da0c7c93588bf1daa10d47f5435380ee01e4189c86110a90aa6163801b027a01f403b807902c23b0c7ac833b0e621d5c18f9267062614942a6854f0552230c45f80fd092e10cc25e431380ee01e476180af039e233c7a3817f1dda050c08f927f118501b645d87ed003604f405b807700f21fe42928143028e2174189837300da0d4c938816110a90d4e03c87c710fe22440b081b11e8d01b6189885d00361fe40a38149028604f4291852509da22ec3f6807d00ee01b403c926309e61f1c3dd888710fe05840d8835306aa3bac7608f491e9a399c194810108ae031486344f38fda006c09e87f9062602dc1b984f309da0c7c1af86bf11cd0c4e45d87c30fda006c3fc81431212217409e81470a46149428580b9016e02bc03e807702c20e341a7837b0c62123c19d83130d122274225880092130afc16382c305d2210a189c07d00ee1cc43ce87570d4e112c3048909062623ba764cec910860c9c3f54ec986360c843f2485d803604f4840885c8ff3006c09e90810ff22176446831b22fe2172738c07700f60cdc768817d1df1218675f8ef102fa3b223fcc01b027a49d48ee88bb0fda02dc03c87f906e60aa43e3888710fe05844309169114e0d5c28e8f5a90c302bc0e7928285530aa418f851d11850aa6938807b00f2058493e8f531eb60514154835d1ec11fe691287f890ab497c7a348018c4a220a3fcc37d003604f493a91dd11761fb403b8079072205143e181610ff2221c9368eef1d8e39c40818101018a200419580650e561b4a400c0b7003a01e411a8245045a3d3a3fcc7c30ff2218417683211002081449c862b10591fe634482c702c2006c0a2813d23ba01e47b2833b0e621e743ab831b0642) (q (ReplayFast.packedGroup 6 0x34662b18d18a62f12ac09d91e4a62b01341e151ed876647b24b8c32912e14c4e84387728e371c6c3b55311876638c2987c51b097d4abe957815aa61b0c94985c317113d4b4e9698848a613145c860530786ae311a982c89d0d4e1a1c5c7521d8ac214341ab81b124394c0e1d99076a60314645c252ff8eb61e8c44e48098b662022940c50d020606c49409222a5fb326418b8c06a5f70c9463d52f5a5ea326a97cc31f16714bde1928d68a5eb0c946b652f393c2040c68352f18652283a977c32512814bb61928c8ca5d70c6c5fe45cd8b9a40c2974c1b103014b9e18d8bcea5cb06c42c9920903014b8e0758128a5c306c465052df8f3a1a9a96ecb5d167a0c7c5d852db809a0a7296cc10325af242c18d8884a1e30d7c878872f0d614b56424886f25a70c7c41f52d1863e2d0292fcddf0b1238ca0dac0c7036944be104912ea24703a4891496d854a25b2914c68d245107ae29181ea85fb06ac17e400585460012870c46d21c102260168064806b00d404450d587e64352913d22724bd22462a4889091cf19f4473421981a20862963c54b258d3d463e38f509eaf155c7ab52cf8a9e1f7a923c2b5248d4b361ac9098a393152c8e4478981ae1e223c3c0c50f0d1f5631687d4a0d700f4835503d855a40f2965c04504254b2630883d8a58f05a429f52c580e201cc8d552c388d64b0615880c0a273119c89c52bf8ce60d1a837c67320dd4af6168830ca57700840068210a5731e8c47552b78616227a95ac69f062219dc2f540a785f20914072802d256a04bc05580a7043e1c0c03252b5805a09143769069219a1b4410f80a900c94ace33c8310a5630b2c1a452afa2aa0572956c46b0d7a15f2955c573241921ce02481288fb721cc4ab87db11ee040c1db8db2a553153426352a78d221a1c3468d72a54b18040d951118c0217dc3048d64a1c30fb49364793a1c21e4a3c2d0e11d6e1e1475d50e1a1c24442951c329149d3b7e0819216836718343048a80810b3b7c754802b0109039e073817b018e06ca8cac0d723294a860ee820ea53f128429e529d8b72009a818c68320621aba94dc39920854a661a6837a8df7176c8b64085818a021403240cb819601920d9c1a1070206cc37d529788c614e42be5295a52a4a5c4c081f713154a5e0f981f513294a564b7897b03f225c2949c02d019a0192948c1db04654a3e13e8296a51b011c04f528ba51623f428a88f8a517146c2888916a513155c0ce52878aa6132a942c66b0cce14220c5c18b01414a0e24b84b6a5031d543ba8592a4ff124c284527d8a7205ba93cc59f0d5549d642b83cb10d11ef63fb87bd02061f8a938c1af0b253d4602e80610a0202f48fb8f510af949b693683f907fe4022936cff3080a3fda7b0c1ab1ec122be0588557115d39de1ff8e2c9ceb152422543bf803200242a683be9ce739cc73b83e11ce949ae030805f0d3a17aa731c3e11cc543561f590d48d8f0054004852702510226146808888ef1b1c23b52678cde1422932c6c90d4d02b633c86730a110006066824105461b6405686cb00020192931c3ef07f63a8292fd25f1fea101c7fb525f87fa0ffc806522787ce0fcc1f89002a31338e41fc8e2ca1c30fc41f683f320290a9e15390e083d71a840f543bf8a9e0efa388c7010e21456675883e31d513dee00c80090cfa0f0a18ac69b06293de67bc83ed1ef544468888403080a4032888d007080e402286ac3e51d4542062fc860312953fae33a866f0a093a5e74b8e8c9ee719fc81f474588161d143d14f658fae06c446f4f61855644427acc6830d5d3d5e04e844e9eab0d5c8574f518d323bba7a7c2e10b8d3d363bc92230b1a3d2e07e81af02a53d2624a90a69cab15248bf4e5380c2394c1f683f91dfd394e030805b1caa0f847294f198aa645fa78bc01900120f0a77cc06100b63be480784051d5d3be61f683eb1d793bc60ad8159022e4152776c0bd00c201742bf8eed0af93bbe030805d093e141275cc06100ba016c75c8e6509aa3aba776c4a70a093afe05e80b11d7d3bae26086aa9da7489c3b94ed180c2017c02e8f3f05f23eda764c6b30f531ea43da4e97846e3a5a763c365071d0c5602f805d06de0b4418a4ec5a12e12da761c5470d553b0602f805d05920c4275fd08d0911094602f8ebf04ae09447c34ebf80be016c73f824b1cf139c634890d5214d39be02f805d06d20c2a736c54b033939ae83183d89ccf10fc1cd842699a3079c116496d86fe096415e43a9875219ea4a4c5390a0d24d62958177066605840b88e6e9263152420b91929257073424085aa922733443148d6292130c945c547678ece060a475c6850d4d239e24f88db8d4219ea467c1390d42229a465c5510b5522ee34d83690d7d229e253853b2402142244ec6830d4d224620f844c911b157c2964887813a0a62430c52723ed206603e807b22b10d5603b807b06a91f3e21a82ff85fe1f3c40c485d85da20a60a583908b7f1d7c26f42ff8b7e0bfc41d482790e6040c3ed4823817202bc32b848e800f1cac00347218a9e1c8240fd02f0d611f7e03e8077003e002c3ef48178f1a1d6c25b48098eb61e323fcc55708950d6e316835a8b7f16fc31587f90c4e25423fcc0b70f7f0e2c318837a8b7f205c34482c70f7e208c912882d0a361f5440f87f9106220243d1878d0b7e1a9a404c75b1003) (ReplayFast.packedGroup 6 0xc2a2dfc5bf0f314fa69f48ad6a93f08041048026a93b28e418f8a1ea93728d418f8a1aa7a34f445515499881a14b2968d2d106360c945eb5497864a2e02a4acbb5194a0c5c6095395a72a318aa49c6a121695246254923ea1ff157c93090ff21314bb69768b9aa91f0c7c558548d864a2de29d2c0fd24454d369d28b9ea67b1a2441f4b5596aa0c9499e4b55a69a2d52a45cad727d22a82993d32717614e569ca8b70a6ef4ddc5cb5489863e2ad2a43c75f0f315216346849d0ac64404359548381324a22a40c15f032d51fe2ad921ba4361acaa3ec65b0a5d51ee769858c9a23157c2b08d10a8f3352c8858d308e9b157c3a65433a8661502a3bc1150132066aa3ac51907664a0aa2dd45b289151ce8bb83de9ff3142c25c4edd8a061414233857c885f0ebc7fd8ff9085e3b72a38c2b519a151be34a84dea8db02d42bf546b86522862a34c4a926d5519e1659212903f207c3a951cda39a14b2a32c4a90cf5518e2af84970596146ca2f876b0f664984857815f069e4ac2a2fc75728be12e2a30c0fd2149473e28c91cf20ed517e07e82e8a8bb0ebc2378519212e4a0aa2dc76b0eae4a0aa2cc047033548161a692050691515e343926520ed51561d79076a8a71e84a28c77f0ba51b8e236855b0b15041e3718106a89f0c5c640544d837a0e42a25c699282d512624b852ea88f065c0cd80d90145498624b9260a573017402f831093ff1d6c95c49fd93fa0c7c4ff49fd93fa0ca45964cf98a3e33e2a22c5191801510e18d8a20a883147c635543f9a76125c67b543da87a2e7c28c8b7ea87b147c28e8b76a87714745f25439a86e5066a0c83170632290aa1bc325064e0c6c50b5435864a0c9c51a543388c615fa93bc07700fa02bc05c9276a85b016c02e815aa85350b428c851f285150c680a8f850b124062a16d4310a3a50b2a18ccdf0a2e33daa17c05d00b60562a16c50f1a3950ae18d888ea853144c673542780b6017c13753138b164c4c29854258232132a9bad375173215745c753758ac2157c5c1522da6ea2d7a915d22d2455284e5098b60a8470d241a5807b2839508603c807b0695507e24f936aa83b0b5c16c8026a83701e403b819aa0df41bca0b5419944e0c8c5ea541786ca1afaa0ac31b1149504e237851f0b151ea62b085150f523d629efc11927bd43de34f90f6a8230d8495e540f88be123aa06d3a506360c945e6540b8bd611a41eb54098ac21454818540782be14caa02c2d106de0d22a01c2d106de0d1a98cc497263150061b0838ca797187c9e553ff831205ba686c55f1a194ff633e917aa7f71a7c2dc867aa74b4e9464853f98ac6157c68e5377a6ee322a502c32914094dbe168936f01d60d32968d2d116c14fde18d832714454fd6237858a91cf0b4447353f388020fec1f78ff2a7e3158c68b53ef8cee0d1a9f2c54709424f929f6c31b17b54fae341868519a94fa618b8ab6a7cf1a7433d53e5898a47dc1cd83c6a7c7148c69253e181820d8c1c55079a0f222729efc1bd03394f7618d8c089003146440053db8c522dca9ecc39b26294f5e1b093a984524ea29eaca0b06422ce29e9cc8b064629d2509c32914254f4619389faa79f036404f536f85a24dba9e6c32514794ed62a793b4a2bb05bc8ae834aa7970d9495f5399a7321e0299dc50b26754f262b086aea78f19c435f53c5864a269298ec7790eca1d6c34684950ac24c729e1c2d127831a7c1885329a6520b8a9dfc6a10272140a9dec3b3097d4eee03f8186a77311fc2d553b7864a2a9a9dac47f0b4d4ece02280a4a7630c944d743a9874e0ea29d7c5110a36345a9d6c46501814eae168836106914ea634f92bca74f0114050537b864a2d8a9a8d33f16fe4dec639533fa6a24cfa9d2c31718014e8e2f788eaa7430c9c51d5379864a4de24b8c32512e14e7e37b834d02be469c9cec07f05314e6e06d80a0a7331d6c25f53978d0e320a9cac31717c127fe19089fea72709c48ca829ca7230c8c529538f864e28ca9c6c32914014e2e257816b0a794e261b0838aa70f07bc03f829ca70b0c9464a5383864a31729c0cd530a1a34929bfc2d1247d4df62a58169236e14f29bdc31717d54de61918a7aa6ef0c5c5fd537594220c7459f515d82de457295fd2bf0d7d4dce341868b1ac94dc6191897ea6df05bc1a652efa5de23329b6c09b05314dae34c867aa6d3183c2fc8a7c9f0706c47c153678bda1a9a9b2c31b064e28929b1d2e725f94d862c6849189221a9a88dc07d098a131c1cd911a9a1b158468641238aa60eec091530d8636301296ad2d5261a4d7e46f831b10f547363b491cca6bb32841918a88a6b70ca45015359864a0c9c5225357802208429aac021217d4d4e85f819aa6a30c9418d8bc6a5cf0c94973534f863e30129a6c31b17954d2e2548026a6930c9464d534781fa48c29a2c31f16b54d0e34783590d614d065bf933f96a20c7c59852f9a5f22d62991d32316ad4cf618f8b34a37b155c3cd87a30eaa1de48de533b8d3a13fa99cc65d0d4d4cde34f830ca66b17d447553338cea19bc27f53318c121a9a997c5f521814cb6187932b81e205ba637c32518dd4ca633184b8a64f0c5c607532581c2123a991c31f166d4c861928c96a63f06c40c34cdd8abe158466e531d896e13741f0858a8f2712ac33d47858f261e1298dc321166d4c664469089096d)))) (q (q (ReplayFast.packedGroup 6 0xb24ad5882b0c5624da3d2c94127421ffc02f805d00b64d9c42f831b064a223c466830b06d20d3c4a387a52b6717b413747a58f4a142c8608940a6cf1e949d087ff26ce0534176942b926e0814315882aa6cf1e94267805d00b623f60a9811f0a511e964a0806100ba1e9428b8f3c8f4b250434384cf27421ffc02f805d00b6056407e87a511fa4a2c24a84b90eb61e8c9b3826e8f4b017402d815901fa056c4a0811f0232217c82a942b12821a1c9d087ff00be017402d830b06d20d841a78947116609bc13382c30bda07bc17187170e3e40bc3d286b309a2227249fc623127d4e864a08235002e56cc49d93a10d0a0c9c190885f111e0b2490882e92a8223f407e891725161254455c8ab0d4d56d6050829cab670c9c190885f111e56c634f8ec0aa87133c945890b0a1a2502a73d0a50421001617c8004a9bb0274a7354d58a96535201ac0c90069480e2a594dc92db151c90146dd854a1b74362896c81eb1a8407a831128ca550a001c0650006086a84fc03f213d56be1028270ab2b1514aca55ad8cfe4592ad5c20505cd56a624e81610a5d569e292927aab4b047cace55a3827a0b3c17455a180d20302876c0e121d9567e0e69596ab3b149c95451b58c7a46d2acdc20520cd105e20b853aab330e2cacbc36b01810e3e0e6838eab2b15a42d55593836216323d6c7ad113956462af9098ab1f011c0258194ab1b01dc03e844cab1701e403e8540aa6f489c75295371d7556261bb830eab0f04ec282953f0a055486a879520ab0b04d4188558382724efc33c91e0ab03097c188556d856a09baab4d41d004e042c0b284ab2ad9035e34f82292815028e06b80a29f8f546c96a4f75aad231ca7b8cf711f8e0e147ba555b8376556aabfd40d2645464e2a59192aafb01a4a884b41863e0c945a0557b8cee19bc1875579844207b2a69c68329a517962f2867aaaef125c25e5575829e09ba8c9d193018155ce34f85eaa88b01a4137543ba87651129fcc4a1094a42fa675d3f919d634eaa9ed53d194955c605880bd091155be25483aaaadb04dc07d556b85a2524aa32c6a128c9525e9539496aad3143c6405391a7222dc29c7d38f169d559e0ed9492aacb0b2491f4f378a3a3cdaab1c11910c15586236840a8cbb197419d555f8cba1aca3c9c69d0f25557603c807b06994d569aa8282aab742fc0cc554f80fa553aaacc35906ae2a92aabc3570675555622e857ea9bb059ca6e48db894e236aaa9d11f0a7d55461a790c0aa9f0e6c013413181ca04c2aa6c2b706f5552e1e783aaaa9311a42845547874e109aaa2c67905d150ee28f943aaa87017401354f18d664264a7854d3a54e534a776ceed2491550609c949323c20acc117553f88ce0f62a9ecc5306a2304aa9dc50b0a0250a2a9cc2c911b528a6194831f14513f467498fcd07ce3f42a9bc3e51d595446a888658aa6b297c28c8a7aa9c71a7ca87867aa49b4934a715533987e158461c5531873239aa50bc3992a392856a858a15142d54be8c38152aa5b1b24987552b94da0c8c6405529940a2d4ca93c327146d4d6ea1a935b16a154966398357186903d618880f50cf5548e0598376aa431a843c9551f8c4218d414141118222009aa8ec2cd059e009aa87c2d32a1d546e02f80bb29bd413e023904eaa332c4c28c8af2aa2f1a8409c8edcaa2b0b0c40b4155826a0552a89d487214d544622f8488aa1f0b54013550d88ba1222a85c35906be28aaa84c2b5045d541e235911e8003015c0004a05864a2812a71cc2106be2f52689c46f0b2533ae2b08d1299bb33746755379a6f2538aa82c947126615744935359922214344934a1394264d6454583231949540e24e8563214d540650f855f144153cea1e8325288133e6a79851d19f153fe09c93bf0a0212a41ec54fd813a1fe2a7dc139061553e608b82eca9ef479c2944bbb86ae0d645dd54f5a87a51041928317288b51145f55441a88231cc28c8c90a8831474a2054f39a1614646b054f18d1630327b8c37f07023dc2a77c357067153b609e815899d7337c2b18cea982f305c1af8bc6a9d7297c1918b7ea49b0d641ab8bc28d6b0d5c19c872f0d69306e60d856318310976926825d04b2091c73f40ed81da03bc33d54bb8d0652eaa74c1bb0181284e5098bb4a9cf155c22654e58a9614ea9d0c7ff0bf624ea9bcd37927423242a71cb9f14120ca45ab54e186ae494aa0cc46f2831537e02e837706155376257853ca92f1a14696522d93fa48b2a0cc3af0a323fea916d419245950dea4b8c7493fb50dc4fe54dba82a21d2a60c36301814d06a608c709e730c6c9a04f378a2e319a72fcf391cbe0fb479b5397913a1a9c1929396a9b31a0c3438d30a9af1a0c3448c10a9ab05a42a054d38d1634aaa68c0b306f1533e0fc81f713f153361cc83daa99711f4242924aa99317c46b754c786362a4aa62c31f1551530e1928bb2a9830c945be54bfa93e0b9aa5ec497092a31daa5cd4b910dd52ee346868f17e544063468563093a440435741c38aa2070aa5cd30b11bd52de3158aa0a96b18ac41b4479890211e406054b3a5d62e6a84dc1dd213552c618d8b92a5f3145467052e7a5ce4be2a57c1af220552b634e867b253b16dc94e42238b72088c2f554aba7f6009aa54c5171709529e1dc84caa94b01341e08025041d43f687e84dea947198c29754a18256) (ReplayFast.packedGroup 6 0x224c311889a8b97172c23987a980ba016c00a910b06c205b43bdc1bd0d7704640a945cb88e6057c2e786b91e661adc00989410d02017402d80150b961aec885834f06c21acc0b687b1037a1bf40a990fb01fa22c490b88ac8d774b5c732831b0d76485477a45cb924e24442e5910b2829172e24a8681069e505434f836112c222f416190fb0e621e743a3877b0d4e172c26e44738b9e250479980bd0d7215fc338853d0a8e152c9458015001204a42a486b70026017402d8473069e054c0d7858d0eea1dcc3aa902f215e4bbc49344738026442c351862f0636222445284730f51442e02f805d06151ae64a080130d6e173c8d28f330d71245e0b0910a8d731ae434b869b122d469634d80130a2a399248bc9170f461de48d24f338d6e004c4a085cf1e661a5c34d92750a2a157448b879b0eaa0c6c44586bb110a199c76152758d36399248bd0b3122d3cce2e78f330b9e3ba42ad86b7128219c4009805f00ba14542b0831b114a1a7c1858961069e0d8445e9103058649d429452ef8026017402d8911244603f40818153037a1f7293ac55b0a8e14f40af90b3210a0cea881c05d00b6005400491029e673ba42ad86b7128219c402f805d00b60054004831b11120c2c1b08f33220705640ad81bd230a04a487ec5470a793cce333867100c23b0ca7b4e6586362222239c89b08e6220235dc05d00b6488c07e810302a606f43e246b78026173c33388570d6e157442d86bb092a3b0c42946bb8b9e215c0098e650d3620fc34b88691282145434085f921660f2c3d087990efe1d7c27082f90baa16cc43146b79cca1a6c41f806100be017435b8f331f6e1aec78f4f338b9e399434b92748d6f1a6c41f805d0d6e0be435c82f51e6539964a080130b9e215c28a80bd0afe21d42b08e6500be01847db805b1d5e017479f82f9048a20fc3f18e8b86160d3cad987ac9ccb004c2e7885710ea158405e857f1282145402f805d00b6399474583f30f5a436e1a7893f061620fa832c53d10b53996340805d00b61734434869f107e3d3426c8e6507e620fc49f87ac9e9b24fc85782f921f925064a0886e9e47158443a4941a0ca173c4a08f4d0d36227c490954312161a040098f2321b51aee35d8fa785ee3e9a791c4951e46488c3a9875f05f2138286dd0651282173c490954300c2017c2948fb49e47017402d8f22a0cb173c4908f4d0d2e3d8e1e5895c9e9b004c4a089690b9e394448589212a863bde77b8ef49e4703f408187d7037a054a77bc05d00b61ec43da87551e993bd634086ae9de70f9c7ff4ee9802654142b0855f122925062e789409ca325a42b089208e9315841be806100be017402d8ed11e7e3abc7db889f048a0c2c197834f06c21c8c87a88b70dca43643d890db0e921bf48d549418cce004c4a086970d3624844ae889f07963944768855d1d8624b2728c667017a3b0c2bc49418cce004c05e857f22f625024a3c8890ac222924a0c06100be017402d801512d224842b08941113e1a7c185895d069e0d841e590f5116e05b479f8eaf1f6e3d8c3d882c3048a445437e83389283248428989690ac21a0417783190d46202c49f8ec908ea3be43088962927f017c02e82f705ea3c8a2e7c6670ce202f4030805d0b9e148c9248ec320c924ee28f91032165245e18d889889af056c02e805b002a002426b48cd825205622e7c5cf285e017402d8015001204a442fc1bd02b5173e34c869d0d421a0433380130a1613ac42f896910de257448585cf119a245c49bc14d0721245e009805f00ba016c0a981bd0fae040c77b8e510abe0fb44968ebf1de92336485889f10de25a405d806100be017400a80091e3e3b4417b855f1f4e24b41bd91c90fae04a40818ef28b9f21bc44f890b12d202ec030805d002a002417c82f50b9e3cfc796855f06f624b48e487d70252040c77445cf921621bc44f82c112d202ec02e805b002a00242e786b10f621ed43aa878f0ef2125c49688cd02a603f409484bf23920f9c1bd8e5c919b06bc0de85930fae0f84447c103097d217e34c869d0cce217c009886910ea142c02e805b002a002485987a30ef251340948153035e1634689855f109e423442d485f8026142c34e86a106362264859879b0f461d543bc944d110a017402d8015001204a43e28153020606bc9878593075a394a3ffc15b09af05640de812881eb1a64030805d094e2332009c4d7122e56dc44786a11d8256dc44780130a16135c48b86a112824e843ff806100be017402d80f506160c44737834f04de19e44a385ed23ce156c3d640f5a5de217a009c4d7122e1a84030805f00ba002400980171fd61414335867901e923362b985089167018402e86771fd6053417444d7a7421ffc459885f00be016c26b942b04d9135e26b893b27421ffc49b8611127d22ce26b893b1282018402f805d1166223c192830b105623341a795731cde17b4984894691670c6c4a044d789ae4e84a1387fe9057017c02e87a58cee19bc18844d79282017c02e95b7111e0c2c3d2885f064a135c466836111651e96adb888f274220ac3ff44d7ab6e223c02f805d06160d3c2f687a512821a1c19282c3119a39bc4a389370a2e16cc9d187ad0f36135c3c746c385861b0aadbd5b727421ffc02f805b04cd56de4a093a10ffe0c6ca15885ea6cf151c29d52b580c2017c02e92b49057)) (q (ReplayFast.packedGroup 6 0x1f8c2e785cb04dd1aee02e805b0ef5172e28985ed0d4e1e8c3bc867d00ba016c2e58eeb02a5172e2898015035e06f42c68d130ab61574427941710b6154c0b684a10b95173e00988570a260624084805d00b6056c0d794270bda1a9c3d187790b1a156c2ae941710b6128488144b3896611cc02e805b002a002496a85290ffd130e3aa873e88e7215c009818910de1a1c28a8e6f062a2114084805f00ba0c4433682bf0cf20c2c1a786bb0f361e8c37e87550ef20cec0af84c300262124239846f22be213a239c4730b96173a35dc6a7216617b495a88688b9f017402d95930b221f040d786ba8b97156c2ae906489b3017402d815b0b964152261c8570026017402d852910a64e940ac44738a8e162c2ae885a832702ec02f805d0325062626184730312142c05e857f0212004c05d805f00ba173c37083250636136419386870026142c02f805d00b61d2418583110cda1ea44088153035e09bc2f686a70f361e8c3aa87790d564bbc2c685471dd11ea61a780130a16158487a87b50ef2017402d90b902a51d2618d805d00b6251c4528153035e51ea370c05f00b621d42b087a90f5a17b43a4882b107e0c8413787e28b9f11cc0c4810900be01742e7893710921b8418f8311107d1ea602f805d21b51d262b0806100be43d43d687b30bda1e742f590b310d11b8605d805f10920c7c41f82d129bd173e05d805f00ba0c9418d893709b321ec0c9c19329bd135602f805b0eba1d6c38f87a305c61a9c0f785ed04d9130e23981890212215c493850b017a15fc02f805d00b614a41928327063623143fd888906160c443d4834f0cf209bc2f687ad21fa3ba2239c921031202f42bf8109002602ec02f805d08e603f426a896910de130c44f830b06220d3c33c82d121ea485c45b83770f62242c3d486fd0232130429e90fb0fae058449644c392d21a3407e850b00b63b4426c890b098624fc76483ed07c23a9a26cc969127e485a26ace51002511ce0c4850b017a15fc009805f00ba016c0a981af12d239442c68773205e43d41a7893f256d064e16883108313017402d815908e6249c00981890a2a25a20c4c18908e621d405e857f0212017c02e81931f7a3d0c4b482f9064a22944728119062250443d487dd0cf2440c45e8f6902c224ca0c9cee90a8e02f42bf84a10a7a004c058805f00ba016c00a811902b605b40e7941112d20c6c4a3418988e6249c43a80fd017a15fc084801300be017402d801500124d64488812924461d543ba815b035e06f40c4819311ca1634774853d062e19e4188894688e702f42bf8013002a0024239812909aa158475c954300ba3d0c02f8fbd00b6056c12282f9031206447b48ee3018a00ac3d544d5802a0024239812910ae017402d8921064a217c4624473821211cc77484d510ae248448a80fd00be017402d832506362314444830b282204640ad834f11621f2c0d790af21621bc43d844d588e63ba405e857f0212004c058805f00ba016c00a84d90b9e24b408c815b0fae05bc0e787490dc213547de8f6905f2058444f9411116d1b8602e85131e85173e009851500be3ef402e8f431d72005408c816f1ed2069c0028fd889b31a34009805f10de216c28a849d1f7a3d3441f84d902321f0226cc85b002600540bb816f1ed2058442293ab0dc111ce05e857f0b9e136423946e1a0aa3e0c42444d98942151c29e801309b23a2c00981770a26017c02e8fbd1e8602c402e805b05f2056c44f87a9039d136634684a10a8e14f40af80fd00c2017c02e805b0a2a402c7de8f4309b23d34370815b035e0604904858c8dc3017c7de80612016173425085470a7a017400a85cb02da1f4c9e187c488e7248425088570a8e11cc29e46b7864a23122e7c4a1017a15fc2a3853d0026158442b892108e70c9473288c4821311cc2e790550212142ca1645cf802604242e7851b08e619c435c86b72126230235cc50b0b964a2a35bc0130212173c28d86a1063e424c44245cf88e60424285805d00b6173c82a815a8b9f042433888ad0a16172caa141098b9e21bc23988df0d6e250426784730b9e1ae477a85291dee11cc2e786b9128202f4267857f0026018402e805b02123dfc35d8f64821312cc02f86b900c202f44a084cf0afe3bdc7db805d1e7e016c75784730b9e3bd44b486710162073c0a681771e1252e47e3802d01ca042418591d10dc20d3c49686e5228a521277bc4730b9e2504a5c869f1ec53bd64b4801311be19c477b890b1dea1ed43bc95931d17172c3eb49418b9e22b235cc5cf0d7222b623988df10de2484350930a8d7311cc2e788df0026133c4378e510d6f1a6c98545cf88e61adc42485cf00261ae4462856111ca1a6c9af46b98d424d7a35bc3250b9e004c23992d30d421a6c79188568b9f11cc02f805d0d6e0c9418f883f0d3e1a6c18588690b9e21d235bc05f00ba212418d887b0d3e1a6c18588d511ca173e1a785f90f5911ce8d284730b9e1ae479986b712823a2c77c8327063622b277cc933282a127434f89612a2642ca456c0bd0afe004c77c88ad0d453be6340910b069e1eb42f68ef91d913a2e02f805d00b6249c193831b0ff63a2c44451a58026147c4a045cb8aaa46ca239c6b7002625042e784730b9614549458e658f5239922e5c5cf0d721adc4a085cb0d460c9c18d88ad8fce017c02d826f0c22) (q (ReplayFast.packedGroup 6 0x47421c1c67d2852338c2858669256e0e446f3944125a60e0c93a86590b9e03021c1ce1f0706472a95bc23525ae1964370956d028a0ac415a82b71ba2383c70282fd1c551b8693a86670cd61b8406051cb856e38aa671c50b19c61aa466fc48519bd338e42780690a1603f433e867f285241fca7a46a599fe14646a9443d8a3a10f21f7cce323961a941f745cf8cce19ac95b85cea5af19a4969c07b00fa1882963c46909fd10f628f8cf287df10f42f683ef0802101c1fd93090a164b1c96992d6a61319f47178d911c724bfe020901ea5af209c28580fd25ae4c241c892ff02ad4c2633f867d0a1649d4333866d0cd60514281905f061e0e2ca7a52ff8cfa19fc09c94f4a5df19f480f52d7a4ea362c6c6845b209618ec06052d38cfa01a46c58d9109060ef2963c6590cce19f4335847f077a362c96381450b3a140a963c82724ea1aa42d4863523454ade22e8658887b4adc95a850b01fa1aa433f8519258e2e9c6b48d53020627640df85a90b5e3bec2b580db091610f422194dd0c4e2c6a963d2b501fa1aa433f86011762357408189e1037e16a42d78efb0ad6036c245843d088653743158b24a56b19f495a52b78cfa1474301860919f94ad667f86011a0d4a7e0de815ca51719f494585f50bfe33ea945c67d19fa17bc681527d82062e72413c0fd0d5219f433f941b104e243a8e8c66d23a149d6333866b00ba018428251d1aaba01b28e5c67d0cfe1a945c68ce7020627244908d25124a142c354867d285206fc2f886010b5216bc6958d2f0c76468a4e2c1031389338e8e584b519c5472e671851d2396142c671867f1422040c4bf80fd0a3229ec0df91d0a397181c8e552098c7643b28e8c6a9033a41ac0ae51cb8a16338c07e86a90cfa19fc28e8519080e4a945d38d531ad2040c4ec81bf1df616bc835847f077a362a671c67d19c6181c3078cfe99c719f452d860314bd337e0e485ae938f19f433f89c71712040c67149c38cfa19fc4e18b850206337a3e5c67d0cfe23e43e5810310ad26b633e867f18ce2d4c08189aca36709f4140820e83cb08b40f282e699a30acc66851a586ca0e2a8bac36f275144d6905919a9f9f09e41a64fa3801e44d27c5c3f91f9d3e26a9080269d2f0da41c54e7d883e4b1a388c4a72a8d0a1e2a4853a83fb07f474b8e7c83fb07f4120823b1f1507f67c4824d1f45075606682a103aa00bc143824d05721c440fe479787060a943cb517386d20e240e391b4a28b127c889c6a1220704e42824ec38cfa3b0a87ec55f1eb1028e2a2855102dd00f601e80a2a1b7127c8e550cb8f8e153429090bb80961312841d075092a420a85cc35f058e0ce283fc13902b1419613e834b068e19dc07b927d0c413f6607580ef0a79374e2aa84ca9b3b11fc8ba425985ea0962155c07b056243b212cc2ab043d094e22d83dc8497092c12c8253048e3e1a125cd9d0472092c7d14d9d9f1608fc7c44d9b845209a253ec55f205e421ca3e86ae8c17182c6e9817f1b35182e0be81791b3917ee2fd8fc683eb2a0450881f913f107ce0f981f5174d17ee2fd860b14fe17d453e460b8bde17fc54245fb8bf618143058d629f8f183454086011511183630686071ad13d8e0178f629f7b007c1e04fb783d20a0a7d3c34301f13c2e78783ed1e153e0e2a690ba9eff14ac0b74f6985120a8415c4f6583d241fa396c72d00c93c560d18f149ec709340324f4d8a4e0572799c00d1e653d0e163833a9e7f0c1c1c44f3380460f02791c02500460b6c3d7412f8342432c0974f0985f23e9a156c1e3055a08b2230cd4f19f6146c6b243df88c20e841ef4ef9841a445c77bc2c900920ba22eac5ef0ba93bd620f919a9dd715142b4853c9dd33ba45e28325165d3ba618f831b169d3b8e2a392aa9da304e40ad4eb9823e0bb2757c63321b93a2e2ae858c9ccb0ad49484e519282543ca494963809a084a493c92715cd251ea8e8027021a0ba24a0c5b707a617aa49fc4950a224bfc25c49338592559caa049278c062b8a48ad4c5158d211e42386b2917b19fcab248b184520c2a456c7a12745213e0e383908fff05141c847d3884a14ea3d4c04d2a9d1dee02e942301e2009a3a4cc0d193a0c5c5d646e1a226173e22d84fe89c7076c11644d985f245ca26ac07b055a0302260c311113d06260c4863108e6258c311895288e7062423985cf09aa0424009805f00ba1454343832506360c9c370887b062a0c2c415831111520d3c33c84c111b24cc43cd86fd0ed243ec8a1815f04e6188435e840d204a43f446444c189aa19f48bd80130212062423985cf09aa0c6c19386e1064a017c02e887b062219e426c830b069e0c5445487ef0a2a02c402d8015039e05b40a984c1284e138c2ad855d0a7a2322271c7ef0d0e17b430886a711a223543cd87a10f320f2c2d986fd0efe1d7c27185d521f644548a146e18d0e017c02d8e6f0d761f9c370907b113609bc308889907221cfe0d7893a8dc300542ad855d282e222c0b686b78a8e4a7a2e7c9210b960c6c737888889ab11cc084801300be017402d8015001250a4294815b02b203f409481bd25aa0c4415f85cb0b9e237c4608687064e488c26a87ee8b9f017c02d83250646242c40592230eba1c7c21982e28b971adc49044b38d22205a239c857002612cc4298473107e1a540c4810900be016c43792d50642) (ReplayFast.packedGroup 6 0x12d435c87cb21c6382409c8dd694072cc41908a02a27f0c9c98d4e0981fa142c87190ed038e44946ebc67d0cfe50f47048dd6a24b199c33585030a0a119c354866d23ae0d9c1b480c12b163b72876c67f245a073c09c80dd02b1438e35486670cda19fc335941b037a06ec916813923ae42d49df85050566119c06047cb896a0744014867f1eea43b43e581bd26f2146ca9547cb80523dd425a90e28d7312d4285866b24ea1f2c35c89208cc319842e350ed8cfa19fc9808b74a1c7270c28d85ce819f033c0668e189ef7039409944b583a207240e580290a1619b433f84b5245a492c8eb44b583a206fc0e580290cfe173c50289ac83a3142c07e815d01fa12d40e84f758cfa19fc52b8ce7064e2dd279cc327143507462858157072207426ebd43b06320c6c52f44b58052142c07e86a9096a41ac0ce8e090b5e41146ef84b50a1603f4354867f20d6338c0ce8e090b5e41146f68dd71b41383e0bf92949c1319f433f943d0206146428e89d29baf05fc14e929499c719fc01f821103ba0834835829887df1aa48b4917924f6086e15b90ec832709f491940298052064c1f7866d0cfa19fc10d8ce300d24894a1e94291bae184c2ef905129260e44a1d814505c237a417c8dbe9baf338c912806725de38d482383f51c91338e28580fd0cfa19fc0ae81cb287a0aac6cb82e11bee0ff4245ce35066f013497742ab8bb6184a10dc029043600a428580fd0cce19f4335929f02b2057419b81cb038e50a483f84ff23a2417c1c542599bde0fb46f8421b8722142c333867d0cd6072c0a285052851021e36d84108053199c014821b04c6019c04392ef0326184c034867d0786007c02d850b0cda19fc335825909160514671949309fe0aaca7a4ce38cfa0ef428580fd0d5250a42e785af08863bea245c02900ce021c977850b01fa199c33e866b02ae1414a1481bf0b9d096628586670cd63ce428e81d10a09086e1f7802900ce021c977867d077a064c33f8e3f07d239242218dab0436097c6fb8e1f053a0b841468a950a3a2a8210dc3ef1b5603f4354821b028a07446f3819d0a3a05fc671862313c1086e702850b0cce19b43358dd10a0a0c4417c8f3917e5021e014806900b6064c1f786a90cce19b433e867f010e38d425a83e307ea07449a88e3f1c920c44823845b09160894ac68478810f00a4034867d0cfe4144131821b010e0b845a8851d16bd086e333866d0cfa19fc6f684b503a20c449a84087810e0b8410d40878cda19f433f9493010e12d49a840878cfa19fc6fe8e1305c24d441c2851d1bbe2cfc0a282f91b8d00ce1fe84031c5d00a60198193046a0fbc28580fd0d5219f433f815902ba01746eb81d100521474201882704b24bbc89f804d010e169c6f882e12879021e977804d02b2057402e845b01c2412c04380c084b338d471786130bbe116c07085c91bfa096486c86cb2526384a12cc259054e38849228e08810f089c1334029846a00a40198dd7010e19f4032840307e2031471c8e2d0072368a043cdd70066021c1f88e2c810f1b3436a80fd0a1605640c98029006607440ae86670cfa19ac1de84290a3a100c1f88e390886414c6d184ff018a021c0bb85ce9baf03f42858dd68067142c07e80331b16375e25a81d102b10f3604a829c806719f40198d8107de365c0c9850b01fa19fc0ac815d05c250f40e4821b20fe474430983cd0e7b177c13343cd9ef6199c33584ff055715ac32280c0843719fc79c8b8c8067064c1f78d970c26172411a850b01fa1aa433e826102b205746c18d8700ba0a8c0e884b51b160ef4026901f078636341c9839b1b1e11541e6873d219a0a9c0198d850556112a0e8c67d0cfe4d4409c8f3919cd00e622183bc8067011433f821b054e07448718d84805319f4014802d006600e46c58d77077a407c2218d8d07d23642671c67f174e040c4ec49c58466099a3c8c67f264d182e33f92fd174d173e33f92b6870719fc4e28b8686c7188c3128cb0866f49d43e5419386c648941b183ef19c6142c0c9838324ea0cdc2e786350181173e354856b08fa169a19bc50b0cda19f403c807b0016007c2e783c31c6a375c7078e2b096a0cdc3c8438386c6142c354867f0c163ce44138b8d12420e0c0df85a9234616ba79cc67d1e6e19fc192851d16e9182e0c9860b0cfa19fc79c8bf31eea0c5c5c64f398a3a19f433f8f3917c5182e333866d21f1064e2858ce306c64494925867f03260dc41b793090ad215bc30581bf0f9626b406088270f9b0c9442c460b81fa1aa40ab916302ea01dca0d860b0f994c2628583ef0d5219f42d493b50b4e06fc1de86570f9638d487684b511f5064e892866703264c2415b8376a613142c1b18ce30d5219b4aae836d2996030423585a6a497199c336866b24ea4efc85a856d0ad60acc9258376a24b19f433f91250a3a4cfa892cce30cfe52e44139124a56f0e0c5c65125a36a44921c1c67d19ce040c4e4436387de338c28580fd0cce19f4335942924ea0e0c30885cf256e140c282953f2402119c0118157018246d423386a9223e4c240de838b06c605b2984c67d0cce19b433f82b5056e0c34a7a52b78cfa50a428586670cd64adc23592c6a56f19f4a14850b0706173c93a8ce3018219f4a148139056e0e2c33e867f29e9472e4e9810319ed173e333866b003e02e496485050272))))) (q (q (q (ReplayFast.packedGroup 6 0x386c1bf8e28820319f433f8b7f0376266408081c901b2037406180b501662e9c1d988c3046a18440be80650da21ca419682ef098318c41bc417d8d5219f46bb8d8b02fa0ef48248d7d0896271c29c92ac86d700dc33e836b1216209c26085cb85c20cdc07280370cce19b433e867f18e64d4418b83230b9653aa1b5c10305c20cdc0728037104e199c336836b0fae13044d98317064626944bf85cba16a04e413082630d9913061c581c71d5d0dae0de84c1062e237c1b544c18376199c33686330c6a53a48b1805f09810cde01b88270b9e248419b836b8c6a18cca744337806e19fc5c68dc119020c5c5f980e50052087a072c0370cb2039469786231a49039632c80370052039417083371c9a05447ba43378cb2039417086670cd64ad419b8151028a391470d85051be6195401f8d6925de4c4219bc2e10cb20dac2028df107fe10141f98e2f066e38e21b5d2b51b22361c6c086551ad20ecc1f58d8b066e3632072c67f1bad00de014867f06d6172c01b8b5316b2180c07286591c9a3924239cb5d0a4a11d45ab40e58b9619fc1b58037109a2d4c01486670cda230c11a86b905de42d409c91d70656098413182250e461b3423986e501b23dec0728dc28d73230c33f8b590c0619f45a883b310922134354862316ba184435c8e31108607248da85a716c2272e2ad9030908719fc5ad81af16ae24ec2ad89c70c66412235cc67f16b62cb43448b590c0619f45a883b3035e1aa433381470a4a2d5c49d86a70ab61e6c453875525062d5201bc5cb005219fc18f80370ca21ae410f862316710fbe18f867f1086391470d847506fe430499183ef1681087e30d861321b2051c7228e1b01aa087a35cc0370ca20c7c19485cb0052199c336867f1396281459990ed1c9a051c35c8310939700a433f89cb19d218247268e49166f149423a8b3699d3199c33686b92169272e328867f2456393472484750a4a282235cc029045237ec35c40378652172c014867f006e19645d28a0f0c061ae672681511eea07bc1384037863e172c014867f0bda00dc5028b33170e2e2c3088b890b6633a43188b8e806f0c7c2e586670cda19fc01b8b3d0b9b272c85a403786d6230c2f6831f0b9600a433e867f0cd6184401b935116722cec1d986850b6623ac3cd87a10eaa1dfc3188629250617442e98b411dd217345aa403786d6230c18f83290b96199c33690b50272475c02f822504c2098c35c86cd006e03946c38dc3019e434c03246cd9b02033c87140e5853a19fc36680e502661b9c83486d50da24a4c6bb828d006a18a454e46cd853a19fc6e68d7b1b320354044828d0d9a2a7436a911e8d7301dc06c86b92339447e6cc86290069438e6c090e31b7d230e333866d0cfe48b430b85dd2169172e892832506d6172c2f686590f93180c64b45cba24a0c9c192831b05c20dac333866d0cfa172c6338a35178e230c63890b50272475c32c82b304c2098c2398d811b7e030c87145cba23e449419282e106d600a407e81030f9245e48b48be30b9626b463f81bb0cb218448da8c7d190616cc6745179864a0c6c33f922d17a60ecc1c1c6590c220e0c5e8516981fa0dac19281030f92447c892832705c2199c33690b523ae0acc8b484728f931aa4a0d87c8a2d302d40dd80dd136225d47ba83b30c2209846f68d811be241241f68deea23f0c9418d836b0cce19b433e911ea24b0c9418d836b0cce19b433e8623223f31ec5e788d318da42d48eb8103056626bc0dd8472a1b3199c33689cb062133a634286670cda227486087a1069e1dfc18682170ba517362e688ad8ab6474a1c1c5b30b8e1dc4456436b87060e2c333866d0396071c1b590b502720d9c1b4805f224a199c33690b50d5219f4335847300f20074005801b003e01f405c911f29ee179c73544738cce19b485a805f027211cc060436b838e0e0c1c589c306d617b486c8dfb063633a286cc66924d60adc06083d520be271a674c5f90c06300a4e5c61b0452184a4e3c6670cd6441a4e1c66d00f601dcaae829905fd0dae1c1838b069e00a4336867f21820daca6d897900f201ec05b929892f30e2c0e387cba1ba1ae6333866b017a1ae482f92c68d73051c239c0bd0cce19ac82f954886d7071c333866b06ca0dac23981470f9e1f2c35c80c08f97199c33580610d7a1422239c6670cd61af428184ff23a211a48b1438387160d3c014867f12f2391470d83830bda1f2c86081cb038e06f423989c3236a0d941b487ce938719f433f8b8f19d2040c4e547cb8c36184c06a8979005219f433f81cb037a270c10f87cb08ea2e2a10fc5c9046a199c33682ef0452380c18882a3043e051486c8d930d9602221c1c979005219641c18e4c92f319f40e585288707199c336867d21da25e40de87cb070608a4188814504dd0e0e4e3928b0bde0e0a876c67f170e17fc5c550e38112434e07290d302653dd67248df71b2e122e1f683f9091638fa704c3ed1c7d37ee33f86030bf22e8a6ebcbb11bae37ec72484750a4a2e7a6fdc67f0c022e9a6ebc67f174e180472649799eea2f8c0818dc1064e06f44bc4dc1837a173a5f1d52b064a549a4cfc3ed1c751f2e18d832517c62f2408181bd133d07460e88dfb05f2371235cc5772a9112d6333867f0cda48b485a805f23ae492c87190ec83a30bdc17a8dc0805303f4285802903a2) (ReplayFast.packedGroup 6 0x1f0e09287d48beb1f0c2fa88670f96002c00e85ed086a084c47f8d9b12f11f0e2fa88670f960c9c40245f58f0e22d43e187cb0bea366459b839101fa047c08b82c9244a06bc48187d1127242c424b851b28be1bca2fac5f50f861f2c469886b0f0e22d416490ad0fa2058431888d3116a02dc1bb895923ae0d5ca42891c90d70c7c44b47d58aaa506a3e1c86b0bea1f0c3ea85f5120e33a240ec813064a207247fc7cb168217e44a6486b90d633a449e8d7c91f723ec288851b123123ee47d851511fd25e618d8896927b241c03c807d0a9214fc0408077003e002c82989e6920f01e403e85490a7e156c8cd84a7092602043e58721135a50a431b85f9120e25e449e4ce999d21f2a46bc103030d21ae2fa886b0bea1f2c1c8832511ad256e24a8511097117d640c87cb12b625442fa894c92b7256c3e547c386aa18bc3e1486b8f9618bc43385ef10d536668528b3691af18bc46b4d7d886a1f5246bc7cb11a617bc46b4ce98c0624a25abc07700f245ba5a8c07700f60a6a3e1c7c30f951f561ad87d5124d256e2f785ff12b52d0630187ca966f1e1c3e74a05816e0dec1c549e7878611224e3c07d00f601e42a186750c4126b605c807d00f2554a4bcc07d00ee112cac6846d075a3b12461c78706aa0bfa43cc22904dd2166311895690870d5c1ac8878904f17b41f9926c8493092412d82551f0d1f2605b87c88f97255c2f8895f0c0218bc4b347c985fe0dca3c8c70d21f51e1e03d807923e51cb6012802305b5173e114861104d1173610294f88a73043c09b852302b111ce01184ad02da466a1f7c62313610e0e0de8119246106e61dc841b089904be1028296820b419c8f48049236503fe3118d26806f0fbc2398327064a00dc07e86a90cfa0e4407f9435146e040c29c819d12e903fe01b80fd0d520e441f78473064a00a4170831b070626b40ce867d18ce040c07f810518f60c9c30183b3025e173471a8ddf1c26034471882650a52362c2c1872d03711736354819d008a19f433f83bd078648c401292ca825f19f46f58dd91be637c46f680d50a52011c97785831bde04bc1f68dbf029236021c1c391070617343c886591bee37ac6f886550f910e0e33e867f26a22f3c30183b30c460e0c5e9447387de0b8401b80fd0d5219f433f84730722320464c8c730f0e040c64889b3033a14e41d985cf0f9601144138e2f23fa0f0c01292cb29fa0ef2413c6a9033a011433e839118e632641d9867f08de11d46318ca1246219649658265004200940a991870786497a3e5c67d18e632641d98ded077a48c4305c62b15ad173e1c885cd0f2219646f58df11bee195465045398cfe14e4916456f8c4634ba29cc13920d6054a239c56f07de0c8c17080370a72182c014847301fa1aa433e879119ce34942e78a6d033a0ecc02287cb01ca0fb441383851bbe407c6f048278cfa384c80f8e148f97199c33681492b011e46333866d216a04e40a9825f19c5182e6f583851bb115be1f7831706fa00dc07e867d0cfe2fcc9a8860b0f0e040c60089a50a7211bc5f092310c562ada1f7c037005203f433f83ef0ade2e323c3c6a90dcb14942d74589a96e2e9a2b7c67d0cfe2dfc5d3839116be05f429c84730a4a2e7c23a83b31762196446185cd0ade377c6ee91270b12054c07284f10b970fb46f045898cce19f433580670292407c284456f870a162470891271c3911ce70d83851bc90fbe01b802907de19fc1c88b53063e2ccc29c817d140a215c5c3867d16ea21643548603076615bc1c28de51bbe377429485ab0ab644e43d684731bc115be33e867f16ea2e1c1d9860307222d4c18f8b330a7205f4502885710b21aa470d8e111c2614a42d5855b22721eb470a8473971e0fb42b783712b4203921f7c037072203f433f83ef16b20ca418f853914162ce409c85cd02ae19642928ba508ea2e6a1f7c0370052180c1c880fd0d5219fc1f7922d0272054c671906b118637dc0ce829d1b56383c6f343ef872219fc1f786591c3e379c7248e4d070a11ca1f7c3910cfe17342e586d707de14e236bc62316b9172e1c8867f0c22172c5968b5b0b661b5c3188b608daf1a2444e90c10f420bd4a2845cb82fa43042e545cd8cce19b485a813904c6054a2e5c67f0c622d021f7c31f0cfe172c59e831f0cfe20fc59b83ee8b97199c33685cc8a73378c1c28e18896b18ac54643378c56279a10fcd971c1239220bec38106fe376a080d1f10b8d03966bf83851b0d00de08080e5006e00a433e853902fa341c08189e1037a328410f879082fb00a401b80e5066e040429c82e102fa05440a38525043e184c30d85c9096a172c0de84752819172e33e8475239512d66c88df11b9a09840538e0082fb00a401b80e5066e040429c82e1104e03f433692751be605f42e587cb0716475c71484b517aa0bd41308e028b9719f40dd81c718e6040c4d9417d866e49d40148037020214e441380fd06fa0c5c0be85cb0f96040c0dd80dd20fe2692366c6d70f0d1ae63118ba68a7319fc5d3836b8c462ec2080c337006e209c33f836b10de25e4014803701ca0cdc1b581010cfe2d7c46186110d7205f40a385388d7300dc19b836b0cfe21bc41387ca8a7319fc5d3866d23ae2cfc0e882b50a71040633f8b5f174e19b405988c30c2204048eb8b3f02fa051c0e88539a04e4a4414b94b682fb)) (q (ReplayFast.packedGroup 6 0x4c76287931ca5170b5494553c98d1a4f2249ec3eb12791f5633e87d48373151c0dc4473883611ca7b4c0c91ed1175634285d49e9b072c7a6439588560e5284dc293213551de2a994a6a28b148c8a249418d3a250226ac05f09a94c2e35694d29257153c49551bb8a8e46ea0c8c1912615432e24f90caa13f016c84f47db8cfe1f6a9fdd0af29e1448e0069122a6ef19fca9c53698d06525a9b3c55728ed3ea616993fa9dfb180c9b440a79dfa3cbc0538fa8a583418494d844aa567188423492c0a33303648cc514b96aa4dda3d5c49f21264d9c0b7418b81b2062a0dbc1a1036d02a617c82450f5602a48a550e38a9e16ba803c047073610fc1e0418f81d6063c8714ff38ce24aca73fcff31cfe0fc41f483e31d453fce8038ff307fa0fd47554ff39fe6100c7505007a00e3fd2a90c11f23b947b63cd849723d9544e24a91bca6db15847645219a432564a1a2c34526da5072a82c16124c152aea558658a95f52bc35354f78abe3b22a75c65908da3b222dfc5bf0d4d4cb634d940505a20dbc9965481892e423c29780fd2901232e0df88caa9bf0f6c80654db8a4a14029dcc54f277147f62f686588ba316cc2f885d0a00f47f480354cba86a409c1a34897809a225c109418182060602a4ac3bd0786011c82e49e39a9605844f152dda5ba52545e98325181d525618b831b19414b469689494a9933bdc4a349b598ea040c4da54c587de26baa5cc6470181464e8c98423018152ae22f838b0722038486e54a38c420ac4327547d8aa61312a3dc5a50f4d517e16182e283cf0c3c18882b303cd51461339435856608ca844c1611e8514b60bc908e885b127421684370a5a422483a542d869e156cac1542b86c2509616891d6a8471bc4858541586be2b0aa08c2c70f1d50362b993ff8a92233a9e6c573275b129c8e953a5926645aa9d0d0a522d6046c88b52b9a3e219d477a51a386ae43d2881c7150c4125261d983b119551b961c882b70d7a4e840cc846b224e0ddc16881690b021a8495c82b70d7a4e840cc837702d24ab4235858100f225248a391a30dc9252615b86bd274206641bb8169255a449c2358581033a0d0c0b280790b6a18844a48479089e012caa7822b2ad5252635095471292149488153a18a961544956539b8942107c89a84caa6b342bc9a6c7b10dfa1da4a51833a942f018450b525ba69a496c52743d7a2ee0f5a92dc3af24b54d560259150a69b0ecc92d534b808e454234bc6970d7d44b689686bea31709348c5533f815e073a993c0ef269542de0e390b6a64708941b394faa63715ac2d6845b0a0122f616488bd29552bde9058af68087010c9cd531181d605ba985c0d90143010c05053098cfe547433d50b58d3a08a485a81390cf219b433b850507a6538c033924b04cd4c1e5dd8bc8a60355fc9a652fd8abe51ea97ac62d0c522c1a92cc55f24b214ba733c6210536119473352cb99d63582888d1112596180c2fc8d62a59744446b4911129914b1e01292b785620a0a95ac5bd23e14a7e010800d041d4a6613e829a8147028c3555295840e0a72945c361275649ee078830ea4eb127c25180d6a2af18d48ab526d87764a1a77bcef722d5497e164811b05d5493609c8525239a08a4115916b249a12a41e98504a49b4904925c049007e0562920c027021a539a8e6c2c9292512468e6858b0cb6124269bc07d00be0ad49d6446380fa118a65dccbb0c5234fa698c55d1a61343e68785611a6d34e669c8d111a9548ae3388679061d48561e585d6a3fb39fc1fc8eac99bf18f466f80c0a23f017c88f51dd8a4647728fdc555284947ce13e8620a3e3107c3105179804e40ac1dc8dd2a2df111c22680db013d45a69aa91e901d64ffa89cc6770cde0c32776c18902123bb2892c64f08ca188288fc1db1ee943b628a851b18cd438e29a816ea1a711a486950d98d961cec20850d380c2030400f83d883cf079c117509d81c2195c22f9120a0d30e6437d45e98bc617a433d45e58bc21792829c5db24713fbe01283d89ec703347b14f878bce0f6a1cac45107293e0615b86fb08d2007c0604395872a10420d1c1a3054a1b627bdc5990afd3dd63d792409ecf076c12f822e9e8302440ce4ec58232482a757c65901be09c273fce7f1d4a0fb47fd4e7f87c20f9c7594e798c562ba2707d2f517512ba63148ae89c13323428d8c6c9bf74c1c64c4c1f9812326c1a88c48977f2efc5e7835f183d2efe1ac8357177d37b627784e70cf52aee6f68aa715760d7c56c4dedaab22ae41a88ac49bcf035413a4dd99bb208c26f2d24d2a7917562d985d49bb34a441384dd798e626cc0818b5e9b83543c8f04dbf8d42140a6cdc67f03b608424cfc99f1c89366609c85289afb4f345054ce9808604a25fac0470cfa47ea5f6c67d00712d06025812894d3199c33683108c0b34ac3028a6888c7118c06049e7808201aa124c04725dd090e24b909d0a5908f62be89ad018103de07b816c83fb07f411e8249048607f411e82491cf509565f68c3706a231d2127cc3b17ea0d4464141b582f606d211ec1fd049e095411e8e7e8487090c73c4979a42a4a0a49ec3ed07c23aa2073cf671fde3d047c080e71dc124661de83c30736417473a857c920f0fdc80348ff801e225e01283c28fcb0c943f2486b836242c23eac49f27cd1f2e4288325117d17d63e586030be9) (q (ReplayFast.packedGroup 6 0xdcc030805f00b600640048f0905f20f2c74088c507e20f9c7d58fa511fb148c1e148c18bf2419c8f4909103de03f446088d10a3a0ecc2d993990b8d0bc602f805d05e20c4416880bb061618c41bb47ef8176017c02e87ef10f60c2c9e1881b8c6e0dda3f7c2f111be018402f83210fde18448a642f185e218bc46a42f18ce60bc4084881b119302c402e805b2426073c47e815a9037237c08486730d4221ec19087ef2b56206c31588d085e319cc46f80bd0162018402e805b00120bc446286990d4221ec9af832110921fbcad58525242650bc0ad9249013e047c8b089191cfd0bc646f85f90cce017c02e851705e21a6c18588e5069e1eb42b188c905e7151435542f18796237c28b868100c2017c02e887b05e23ed478f852705e65832178c8df0796145c030805d05f20bc479e85272c1b234446085b3076652d624a8816a8b319e45e78f4d85020d32419c04b28b11efe250902c8c0f181c02d942f1e9a148c0c44607a1224844176960d214a579c16786070f7e527a417d4b512a51efe05d882f0f7e20ca4a7c6870d122222419c94f0c5620ca417c6230c4e20ba58ccb190c5a332a303d60d0c0e006421095e48c0f579c90886790cee19cc848867d1f6d17f6b0985fd0c0e3592b09ca810be22a1a779c93d1d6e3bcc8045611809a460ab07c56126c14386427960f023e4294b0690910716438486e560f856e0e2aa38c6770ce619e4a3885eaac1b047c85290910f9d582e28b8af89f6f18841588fb6a1c3191c1bd4eb1abce2b9a49ed0e1127a3ac2b01cc2b0c5a2afab00c47b090608f2afcc5550999578e06e815113ce1332897c023002a4294897916aabc3188c68353758c061824a784b91a6ea578c5c851b38cfa50a47264fc782a20e420d9cfc70c0606cc3078a7e9ecf35042af8d529b37357428e8cf484bf076c01f825f2bc201ac0598f670d3e02bc6cd805b0bc2580c16490ad2bde19ec81696012c1657e48d9834c920f0f94483560b84be5826ae48390abf300fc03595f90c82548ab03c5590d555816801900d07c24052644cc89191e157463f4c1f911e040c60f5603807e076c12f8210ac03097c01f81db2bc20504a7340d381aa034a7b7c0792bde4c42069c0d31edd57fe6a98d2519fe485c6b655fd82c25212afdc78706ed3fae35085051fd619e451b4f89990232942b18c8a899740ac2654a37a8ca3e2250eca1d2bf632041908a36abf70c7c18e8a6c943b28745f98329179157e634f95f2abef525c26455f582e203eaaf9c2c9061d31a624e8c68abdf19ec5e7c4af095a009a511d5ef180e288c1948bceabdf57bc54095f1863a3262af7c321063e28f2af6cc0f19420d44627497392e657b44cd8321136557b618e8329134925ce4b9897f063e25d29c8d39118c52996288851b14c957ae6508c0f063a2a225e9c32117a5530e1e5850f1fd103be07788729e8f1afc2d4821b0b4d3c6e23291f29e2b01a40e480e29e27409c1334ca39aa2348c2b08d6a8353328ca618d74833f067c0d381a103563d1a0cfcf13033e06a478d4f139e2a3c4aaf4c27d0531579e10282eca58701ec9614341868203daaf2c38b0722071c86e55e39742158c5c253f1a7e2355282dc5bb0b7a525a371d07d0dc6474a5ebcbd720b5578603580b30459577e17c8f34abbb0c1ca1a4e6d894e140a592d1e9214a0dd2510cb1b0c462c920bac1750329032e01680ca82eb39b40ba4a1b9442289c28d8a1aa51b112c946844695cf2b9c666862d16352b9e315862915cd249e3158629124d130e2879077098610229b8d371136555e613d85bd2af139c6289849d0aba39c2aedc2d5223107b613d85bd03d957662ad91e6abaf0eb444755d58d16157c359544982c25592398c7310e661d5c37a876d211e06042c39448aba742548fc555faabe1e6a4cec99d0c522682ae8cbcf0c522f12873c03521a2439aae7c49f23ba148c8a2949707321312ae6c55b2b254156004801500b6017482a815302b6148c094465d8cba1a9aae5c51b211d572606e91529f7b002c7de55c78d0a205aae2c55f26b1570e2328426aaaf1dbc3b687350f6a555aae0c6250c46333aadfc35702c242c4377902f0e1a555aadec023002204a2addcc2d0c523112adcc6230c4a30aa466c009002a016c46655b78c0628f25ebd53f1fd529165eb8321148943be8778f42a6b305849ac42438206090aaa3c5072a8e1412ad0d22b05663fca10ac0b72a1e08529e2c04d203d26469e28990ab0707fc1038026ab0341cc5a0557f81920ae210ac6a1042a3702ab6c0b706ed1eee06287baaacf127c907555f8eaa423aaabd55f2aad55961a88f42aab3188c5b75553949e188c5285383a7062daa9c7ca8119320c8c5d346c98d92223a9c6d38f064a4e32aa4cb9b132a06c45ac554388fe1962a9ec32518c1486690c92ccaa73129c2b992ab0d32463c28153959dd24e52777c1091ddd4b866ae92e113c10a2e25f828b28bd307e14582e2914f307c4534f4b875e11bc2058d13261e018c7a552f1a5e22d7297bd095111d483664b92f71749307e276918f24192efe5df8c1eaa574ba48d89526a61b2e949868d68aa4f0d5c87d54f1a61a2e92079c0f30279534e0b6854089bb12742b184dca94f0d7c87a54878d0e12742ae86a7290e137234ad4bb0d2a304a6a6cceb1a99525e087811d004d) (ReplayFast.packedGroup 6 0x3d4445865d0ab6190408388988cbb03d44458699003202b435f944b05d20d3c43b80fd02c2572c3a9875b0e1a1e8c32e46bb80260c842198885064e20fc307943b00ba22743cd87a10f461d543a187791e96220435d855f1caa222a35dc89d0f3240bc341801926c244248574433864e0064030805f00ba442c73791cd1fe6479c1a78875287a156c30787ac817702ec21982f103120c8408f90a511110bc629182f11ea102ee21980130a2a1a1c267801900ba016c00a818906421aec848811f02da054c85281af0c1e4d842ad855d01751ee68438916802f45fc00b4237846e360a3c8c05b00be3a2411f8e94815b018402e80ac8de7157ca4040178012005c108468180be0174534425191a20914128466180be016c12b88d48acb0f9c7be40a98032017402d81bd0151058e02f805b02c510ce29383b58032017402d81cb02b50e5e2a391ea86a3027414e4315a4d6201a178c11f1ddd058e102826681771adc44540a9822e054a053c06100be01747f991e480a30494aa28dd28033006417880a7063e058c44983ad076602ec442401985e2058c053831f00a202a428583290fce224c02d80190176221418a862911020d4407e84bf0eb618ac31187a3102a226c85995af0c2222621a8c0b100ba016c00481532bce073c457809f0b4a113a18ac5cd086502ee05480510162017402d85270a46047c46481530cf247ec0e7401985e2029c18f816300a202a419487e71126006489495e70865029e17881630152014405d80190012227c18e880b062a0dcc45b83511cf623941f983e707da21241cb80a7079623f449040a780be017402d801912ba18448948153118a029a1cbc05f00ba39747954315859656ac417416385e20144760869b0152546c0b189692b62257402e805f1fe620ac9bb8921079647a407e868106160d3c164850b0cfe4244464814d12160ed43a9902f0ebe1acc26e92790ab624b42a285aa82c747a407e90671d821a6c02e805f2b623fcc41593770a160ca4848816312c2247c4829081127d058e859879b0efa1d540b187fb12b61fda0b1c5f903de47040b1891b12b624020b1c5b30b8e18ac1d988208153014417880a91d821a6ca8d91e901fa3b0434d868100ba017c185834f2b623fcc415937700c2016c0ad9091035e058c490895d12d2242c1e584950a1e3ab47da8f3d072e12e20b1c05d00be3fcc41593770652058c0ecc51d0a2e23e20b1c05d00be3fcc415937702c61fec8e088250c56246a0b1c0fd1d821a6c340805d00be0c2c1a795b103b224440b1890483b3017c02d895b0eb61e8c85986a72b66201a054c05d00b6056c0d781d900a20bc405d805d00b600540ac81bf01fa047c05492490ab6159c2b6816f06f24ac418a87d7125a25a4adf88b6862b0c7c3e2888b114a56fc43b40a980a20bc40548315063e0ca43f395ab112610ce3158814862b02a407e81d900a219fc178889f12421f5c485831d092a143c40584b92b561d7441b86f7030e020c81b88f2815303f402882f10176018402f805d00b60b2c8c682e506e60c5444f8921121622dc28783511eb63e34a618e9f1f563cc401780a8862b017c02d831f0652253c44488850fce145c136895b0bda49920ecc05100ba016c778405180c2017c02e92d51fe6014421981d90312042428241d980b60174437815b02b20bc4194805f06160d3c46c88570a2e0c54a8d88752786076218ac8570a2e1a1c0df87c1035e03f402e805f1fe60c548c288451dd6216c78f90b10bda4b7c379443380a2017402f92d506160d3c7f982f100b60c940ac815b01fa06bc21983151d0222dc8c281bf1dd61f5c49690b102c21e44377443380b6014402e82f1064a056c0ac80fd0646202c02f92d506160d3c7f980150012546c7768969278606fc4ae8129241e494c1d6805f00b61ec43be871904de099c2f681ef05c619844a943978ea61d7481787390d660e1c2b2800480a3017402f92d506160d3c17880512a364f0c16883110d4204241cb832512d22574490852712163c241da8753205e494a1dac4951ff10e5e285887510de076643481638bf24302028c2f100c2017c02e830b1fe610cc437832900a2062435e91e6820f42cc49d879b035e1d5446f815280a321bc18a88450f72017c02e869b06220afc185834f1fe6142c02888d90a4e215c4298687092a3c7c2f686a70f361bf43aa878f06760ce40ec810702be3bac42d4107892a12dc4ad8397076a05840b181069e3f509c3f144338a160bc4191832510163a04293890b1e12017c18a88b700b63c7c496908f0eba1c7c219945e9e3f017c02e869b062219b41794f0980ba016c07e810302a606fc3eb4e8185e20c9402f805d0d360c443368ff300c2004c0c4914523ce03d482a890b0ab624b4a2e903f11e539ee030805f00ba246272ec2f91f4924667848f2c91cb017c02e805b1d020be472e48df81fa423a46cc05d00be3fcc030956b23ce15b4a8d48d5847e3a1a468c05b04a208e411f8e7a918b02f4058912085e32344178862311b1230617b82f51e4922a62d9945290f715342d3484980be01743f7d5df1f590bc646f80bb00c2017402d87ef11aa17e4178887b26be212446088a906e618c4472835f118a3cd472e8f2d0cae0fb479748c591be1fbc46a82f126be212443d88c1115218c4472835f0176)))) (q (q (ReplayFast.packedGroup 6 0x14949da4e7b8a42559a296d2610a5a47e232ec4970cb939b62b38e6c9cdf11fc871494b813a155c0cc46b786be40bc38690990ab63d0c0af86b6906720cc04e894a9cbb057c13992b88337155c0cd4e578c86394e32280c09ca301141084dc18fae132c42f81352be9337e12f81528ecf1d9c2994bcf84e647c214ac7e3052929a642788f8946f047c8ed4969823e42923dec5730f79258693687fc92bb3ae4174820b040619e4a3b882492a702cc0e7494f8aee03024a5c55523ee131c25293528f930da43e48836906715548fb84c7099a129425190bf1065251e08c8555037e149c0ce85af209e57e242bc55d26c120ce41983c08247048c42b492da7ca46ea490c09d26a5247e33a9274923708840134911a7564a2c0b740a38ad2028a004c00928b1132e00484ca92170024961490580123faa480c0092c0123f60048f6e91f30024acc48f380122f3a472c0091e8d237e0048a3691b30024afb48d580125792468c00920b5233600490e091930024ae748c58012560a45ec009292d08560048214916f002495948b38012464a10dc009043522be00494c8914f0024a5c434580120d12452c0092955227e004910291370024926489980124902231c00908c5224e00493269117002494e4889801252b2442c009216922060048e5090ef00249844875801222f2437c00919bd21a6004915690c700247c044598012116242fc0091ee91ea600487a890b7002486e4857801245e2429c0091b81212600494e2847b002411e4845801245ca41fc009241120de0049596905f0024acf482b80124f82412c009128d208600491b4902b0024ab44811801253a2405c0092a9d201e00494c090070024a8e4479801211e23fec0092a1d1fee004949e8fef0024a0e47f58012446a3f3c00924891f8e004919c8fbb002482f479580121e52060c0090181009e00480268faf002481547d38b7651a23e2c2d106de475a3e0c56923a51ef634c88a72a71070e00481c28f2303e429f4715822e48c21ebc67f05920f5a363c0fd23b51aee2ab80932ab51a0632c86370c2d19861a790fa83370274a6e819b081a501a32ed4110b824a0a14dc09d0535181e04e819a8673198c19c45a382c246aa26bce350d5510ce0048ef502d6474c20f83432206417c241808f1ce90efe13e93ef23e50ed6a4a907c86630c541a18ef4862b47c42da914685e3474c73e867504a3152420f91f11f4e14fa0ecc009179e1f4c01341898a8a15a433a861d0a75058e33d811180121c52084c0090ad20d747a341078a4647da07ac10d017b0024a5f40bb80120804a4f85bb2bdd02c604895e88147505c333906f02d6028a054c549083e474c29f904100bf12bc0b6405d8a2a4d8202dc36924dd00662b485a8802f0ee4a3e401580120484088401387ce3ec2004c01700be02c400a9427101602ec05e80190026142c3f1846d00ba016c0048153035e164c3ba875501521fdc3de831b2b961f9c3fe95710d024232004c14d0011006600c80f521d21b1a05dc3b50032017402d810709ad005602f80bb0a1617b4058846d002e006405e8009035e072c462801303120bc42c987750eee1d543ce801510161ef43fb83310d4d00563ba87550bda184408487d710de242c4a981032779002602e805b002a00240a986c70252041e1788188817b00640de8391003102ee00c805d00b6217c05d805f076a02f205dc0b100ba2332058c05f0176017c05880bda2fa55c2058c10702c6017c4179427002617b400c846d017a02c424783910c2206bc28f859302131ddc3ce87750eaa23ac353894b120a196c40041078032017c23680171016041c00995710a3e45f472a83910fee1ff40d784970b261dd43aa88011005041e02f80bb803219fc8268390815b153c8bf406186f60e2202fc05f1f06018402f8017015302a4401862922fa1fd2054c6070031018602f82f100be047c0c4405f80c2016c0838019126e017a053c55b24fd017e00c805b00ba054c0d780f502b214a428580130176005c02f80a9015a39bc18580a710220d3c2ad8683243502b602d805d02a606bc0ac850b0fce0c6c3f182e9116602b42ad81d9127617b418a40a98032016c02e8153037a06bc07a81590a52142c00980bb00be09bc2f68f170152042485282e9015a07662ad893b26c21a0c34488a50c822262084c05f00b609bc2f680130176006402e810903b2156c128830b1cde0d3c3d688751222040c3ee425184a24b6499e936084a31f1418d87c083b3017c02d826f0bda02ec030805d014e142424981d906364b643e241d990a620fc34486a70f361d544008862820f3c5c73f40f58032017402d81cb02a502ee00c80bb289a1f5a05dc90b00c2016c78b8e7f003224dc00b880b0152040c4378163105d02a6030805b1ca63c1c78083e71cad005e00c806100b602a405d8013002e0e2c1c8810701ea11bc47985530aae1524956890b1e2e1f5c73f8529029a02b472982e9020621ba083c0a9002e00641c881af0d5202ec009846d2ae23afc2a9892d1216125c28c85930eea1d54400895281eb198402f805b1f3e091474940bb8032018402d8017077e0e442d085a31cfd005e11a801704a102a600c92250176017c054852903b21e4412b82451f4102a605d801300ba016c1908327086620fc442943b0c1e02a43e286bb114a) (ReplayFast.packedGroup 6 0x4a0c62c4715837e1c525bac51d0a2e2dd2619c517186549b628b8ce4a08b06fc7374b85970a2dd428a8b76899b0464aae926d117912962a68527099a1294af1904498cf52f463344a58a4e4aa40ac84a5027949b616b827924d74c441a6526590060b9a92fcf57101653f2092d1a9024a58440284efd88ea330207ac2cb01e90c16339830491cb1a6447247c986ca1f222fecefd0bf91a56343869489bb1a3426e52538a2a521a82bc47f20ad03ce18180f2a317128ca3b489b8d3a226a44cc899042122063508880a18f014c86348758cfe21d23edd2730fb5403e017918a967715249cd41a381a2068a245c40509151b8607086e08e932cec3a4477ba8421dea575d5190a3a147c57550058d061a24a6b862318113af6802900f07ce3af2926c09b0539455e1c5863722ad49265df862b157549165ee831f18b92f661d98bd8a48302dcafd448f891e1122842d085067d484608f95452b393c263c38f0898d33f1415d8fbe98cf31a4633502190064082904c3212411066e1d6819aa41f04642aa8196a4134d9459e5021904a008405e40f581ea47a25e9d02117a629028fec20924a947ae5ff851b17d1476e081895a970b146c2888b84a3b32e7428d8b7ca36b1a1c3448bf09fd70b045e04d15a11e256c68a4d0d9a1a3faa8d5cb9b0a362de2601c6890d0a300a792c097252909ae8ca826a9bb3003c0ff95b49a330b2c79291e89a1f19b4a384bd19bb209ba31cd3af0c712f26687855f1a312cee59d831b26892cee5e8832516750486138826f25220acc1c5401582420824100801482430b9c176812110050056401801505d129161928bc8945328a45224a2b86420c7c51550d5a496084a815d3b715193aae81582969d4320fc8fb49e393c63142413c82721aa3a841fb8eaaa33b148c24f8553002e22f48ee41279006049c1745193961e18b466046b18d061ac28c8d283172946362a294d2a2f3145c28e8ce0a2e70ebc66551578c760dea8a6c10d1e0f222c7835129909e201a117c1db045d21be31f854d0a4e21ba890c10318e1446e0348270a217497414b5103812a112a87ec04500920672876c811033925d64ba8a2b02c228e2871c0db05313abe31e863f1d5e0302870c13929b542ee25590baa1bb15cc8c8508ba05e4f225c1c7d7170541160ae90450b5d29961938baa8c1f29943074d9b8a3e366a246d08b09192e0e45e959c8cc7198c25b49c1890a11f48b14663892e12545c18663092e125460f89c082ab042c0aa4c79a1da31e42888c6aa1771a84ac350b58362344a840c15702b201a40e7502ba74e0a627d0c66f03cd34f60ac95c902ad2c5e32c821b84360e2a52bc5612b2511ee241847b0181118605a81ce87af17e41eb902b0c0634f47d0846114ae17b41928ba323822c5caa190b49a7b17e464a446188c218c47d04d218222237a230c5f908c1310e8f191cd115f08941bb446188c2180c1eb90bb188640ac8488f1e88c3180c1eb90bb18860b446b386831a9e40ac64a8a570bea33ec23093851746419c8f48209040203f4a318d3d11e642b445789d521023482457c6a10cfe42b445791e313aa45dc1a781b128fe479a85dc60307ae40ac85d89691e3d42ee30183d7205632546b38d4f06ae1a0c52b8cfb08c24e145d191c1215a2c5c4ea81b12b8a486c90f8d3d0ab634844678549216b18b466450b1869e47625c4c325171142be1c0858ca1330c945d750818362428a837c0250022083a815cfa11ff317d42f688a49fd74fc469a4f9f827e0c2a79acb9b064e29da66eca67064e2e1a52bc3d71df920fe250854729a603ac2a043d79f420f5c52b85f5107e0e4252bd1fd1f411fd605a857c8cf719f4250867a8f5f2a0c1938ba88c734be4679460f94ae145452c45e599ba3d622f0c36d01810c1633c83050a110f5e7fc82c924220f5a2dcd0410fe90f5e81585e11f4218dc31c857f1e6a17848158ff9059219fc7d086370d3e18e41eb85b90bca08ac2948feb0bea22bc3d784ad0c1e402c1f290008b7317d42f695730b7241ba093c1271f3d41be2db88aea0bf18e431d80c0a0b7154c82d84c5898e13141dc88bca0b7154c25187d7117a0eec266504f8b7219d42db88bd098d183e827860f0c06343453b50558a9239d429d808f11e5394614b8e510531236e223934b0895178681590551ff219fc16491d729264ab42f088daa0ab17d47fc91cd0456179c8f384a9115d33b687e8ceca09f183c8274ff99e6a3fe419483250c06282a827c603150540ae8158fa09f6b432c7da5041a176131a815c63b0c7217d42f680c1090a19627fcc60f2b6d3fae30786030a3a296a7dac3c12acd13d633a84f52ae53ec60a385aa824704640914fa781d605ca7aac5631ea93e867d091109f4b11ac45d4fa183663cd62fa8f351ca7190c0348e529213242463f48e58ada23927cfc113004d04262a281089f030b54ac24f7da6422e927bac64d0c9603027b7d2fb170d3d6e34d80bb26593d469d889949e97189c58b4f47a6922ea279ec56124353cd62f688789e5f082492f4f2d875a1b8a795c2c9214a3c963ca82e69e3f32541928ba29e2f11fc1a894fd27b23d5a784d1e905960b9c10082090cfe16d4783c89327cd3bc6a1e8eef863650ea776c4a911113b0621291f29d7f0d7cac8855f02c24d32756c55522fd3a262a2917e9d03)) (q (ReplayFast.packedGroup 6 0x3a4c243867f119a45c44138e930c36004c05586a105923bdc74984870cfe259c30988cd22e2209a4b3c0ab0452473242cc85912cd334633f8ded074a2092528ce950a111a763c38d1880273a4c4668a5100261a74461c3d105d91a7624383bd0c262f4413782b3071205341fd401394a2230c11a88cd1d26121c055837d05ba3c2434e82ed05d2579c1048677059e0ef49d9880307a655bc4138e7f04c2187c2328cd102da051c009469d918602ac33f869d00920b94100914c8d3b02ac34e82e704e2099c33c85df1d45294675282e90cfe3a4c4668a5099a30e240718153056e458a528c6730cf2186c5288cd104b9294624381b3077a496c5288ffe9d4b233474984870236186c1c8814d08013a8e1c8814d027e141274ac14309fd0f4610082458c263bca116c22d05d219e43399106845b04fc0a685008027004c1e882f9048a08b250bd321142d3a4e055867f0722071c749916b214a3bdc16491cd027205343c284351df20984a884e939d260dee1c8838b038e1f3c1bd4e9387220e2c0558787225247a40a6813f08d211ac2804e8fa276543428047858d420c440ed8905112645dc2f4916c8df31be43c283fd08063f323c2ce9307ea3a3a37cc6f91d291c2e7f683f91fc510063c2913707f73a94385840707f610047514e99aa6e489c93191589cc33a6473083e707f23f9a74ccfe11d320fb47ef47938f263bb40134ea987f20fb47e547d58b6a1f52752c70b1d4a0ff41fa8eb69d4b3aa42018ffe9d0b0fe47af4441a2fe110483486589d07111c9008826944f25fc5138a7b14ea28c475f8a8a94a33a0c237847514a13a0e53c8471149921de34e8941111621da055d44d015539a61d991ce9cc7116c698470b8e16398c1fb83f91d75398e75983ff2029086e10d83909cc33a6c1f08e9c815723340554e5fa64201f41cd81269cb719cc7db42bb85760e42668ccd107150f4672f8f3b07a10bfe3c382fe87a3398c73041d58722185c15d40f3aa8a1322055c0ab05da20a407940ab81e602ac10290e503a9095e03e841d2041075691294290a5209941e882572222075424383bd202a400c1f092512019075613283d104ae444491294290a5201a41028201007e503c72d83c3004616ec0ea838b055e0a0c41491e89cb74054801844907c24184806425780d2097c7b48e5a844f184c13840f3815603cc8b582e720ce0b341139157264d089e05580f322d6230c833827104ce3ebc0e38613044e03041c5864125f10756405862081e702ac33f82570d560e44912884f0c5e075407995110cb205349288441285254da0eac391109e4894130852903aa0b9409f8e69118621a2734c3110cde4b4c46ac63311a9095e05582011cd2489413785292852095c7d788c3038e0e2c72b943484af21e488882569cd302ac13092250c2614a41c881c703aa0b9409f93c11cb7230c72b474b838e395a395c72b0e9502ae15680aa818f4064a188ee51fb640547df8f85034a114c03782a300ae031a1c6d01d19ae341ca0c8d5c8157396c055838d072102ae0558e5b01e6046c1c881c7057621a400e820e9cb702ac0d3c62f0c2d02ae055916b05ba0bb4833861b0366069c7d74bd997b22f72055c3910c3606cc0554d0f8c4210744014b1782960bb2391c611264d1c2e8018ffb080a3a92383c04b07851be67c58fd287a35824414838b00d242948f488c306f70adc410837a871b071c17382cd01e6046c8b590670f9e209416e81a70bfa343c1e8885b071503ce07981cb0a520752079c0f307190aee21a8b1683ab42940ea422d85f208b2122c24505760cac39486d10f763b341fc8ece818f031c37c42bd857a0be417a8f30857b3c847d54065857a1c2c03246cfa4a20eaa156d60910b9095e10291fd046a0df416e82ef214a0cac39486d11d0a027c86290b71e7e09ba009c0131d050756ad18158834f0df40e5814d230a04fca148f6b1e8a3aec7cd81a71fb607540028fc5055a3efa116c32b05761c8c72d906d1cd102ae0e5852928523aec1be82dd1fb6095c055929f045a04f49258f45222e4a847d9422d86fa0b741778ef71df24a8463440ab9fb6033412b837d05ba0a1410180ab045a3efc15182b90e261b3c393808906563c4417c813f1e8908b615a822c8007033415182b90e261b3c38380028157033412b837d05ba0bbc852832b027e1c9c3958f450e26437c05582b89f673efc17c8c689f5f4abc91285289ed34294164869f02820c42743cee51f8a3da47ed4e859d761eec7724e839d0e3a0c1f08e8481e70ba407981528027004c1fc83ed1f5d004e0098fb29d233a3c1f08e909de709bca1a838a904f209c7794f3b87f20f9c79d5327a8a20e2a990c04b009a0bb28acd22722b1346e6928d410ac635b2688cd111a354c2633b83aaa5f7117c6984d3988de335a698d3250721346e68d8d5f0ac634e2688cd111a6234e297cc0bf06f53d7e1f38f5ea5bf0ebc2614e6d8d42149409c8e6c985315b40e141098d360422612cc250aba30a296ccc6d0a2231ea96ac9d702c234fa961c2d108e61ff263ec6850d0e31f2959c24d218d4aa61a881ef0b8d4a763ce88ea8cbb1d5432e495d823e257200cc545003112963e384a48337423c94180fd03354a462a99520a51718ac5484f4183763d02822c525208949fe1908a32a4eb46640ae527398aa) (q (ReplayFast.packedGroup 6 0xf8c80440e7884a0eaa057ca170077039c05680af2b560b34102803b025e4e4c14e82770c2246544e2419f8c4618a466b403b802602bc1028eb92bce03f412a83bd01ce160cad582cd06ea47f41aa87851f4e108414286132222446c1388f8f1eba3f94050814b028200ec76b8f77033e06d2210c29d232a010c2558e6081cf02bc0738421040a0d541e68868884302bc10291fd01ce56ac8bf8355204219dc33c82570bd21084222829c88430eac155903304d109565df8de504aa108430183b3097e1d6c3d190050d4d0bb66688d1919fd039e057820501ce04bc9c9829d0c220a468ca8f1281cf47f405783552042081475c80e681e757046b540e7ab5619dc009917f0ab2109431083552bce0b3c33c820506ea0ef424383ab055611a481994a304de21dc0a7814128520af40738bbf17fa301423a8fec81cf0dd44b38f8d1fc6170c7f840af815e19fc81b80af0fda19fc35591fd014a48440098375077a208c5df80f3040219fc355854523fa0294908801315ce0d6c48a90210a3a008c2dd81732a3e0e840738ed51fc610e492240e78b3e246407340f3977e48441de83750cfe0bb417380f30cf219cc33b8fb70742246457389150a3a0a4248cc59f15c52456576862d194d208e0098ae70c5618a448a47ed815e0c4e2ec921123fa095c9678313204208042dd8bde8f0b408447980230f0910866f2851d04ab095460b835706b22ee2189c2ed05ce046c33c86730cee2cda079c2ed05ce043408d8677059a4b4c01340af815e1084104820101e6004c1ba867f0c5e0c4c12b951f0cea19dc33785bb05d24d54412916d226a01dc05b80b90bea01b42be844904664924a9d88232aea3fc2189c42101e602bc1048201062616ec412835b86b61fb2189c209040219fca8f92d320421094b0340e79cc205440a4826504be0c4c0738919133902be21080f30bb20824100867f04ae2f7c33b866f0b760ba49aa80af10492f7e95b862095c7053c730442188420b9c16686770ce619e4176811b021a03cc5ef8ae31a1d34661d783b31999343e08d8b3715cd33461d883b319592b8e00983752a3e2cdc40580a524920a44575851f0a3a18ac67942919f1a3b547f1829108721714571442181e60bb417386790ce619dc166852917be053c08d810d00260dd4a8f862f166e4b4c900880b2042294421287f5249210825efc2ed02360b9c33c86730cee176459bc67f04ae3eda079c11f05d20b3c33b8eb904120804009837501e6148c59b951f04ae397c830813d249213d40a990ab1cc113d6132957c81e70ba433b86730cf219fc27a80f2966f45f42ec4b198c4a188c6664ae5a5a621a2073cae501ce0f847f24ae587d60f947f04a17859656ac2ec49678c4618a45ef8cd906be30b24a2c62317bd24de7f68e9f07da3fa2492d3e5107d243e7b882bd17a91c2e3858e9e884316ec1d58e6108421222461c0230a8e1094a6948a5a99609ba44cc16f2409218e33b8d0e90bb11cc2a489ad004d20a68b4932b02b5200e661851b19551fee47d890f128a14344924795850644923c2c42523190cae74387130e4e0caa3a5c2611f3e0e2239ed2d311bd18662dd90630c9d17a620e86208a7b50cc29e45e399fa423c69f45d98bb2189c312862315c5176658c86290c562b922c8cbc91a8e157469642ff9792356a156c6270c5635a2055cceb259635342ae8d328027004c0558829214902ae00980ab055a004c41495e68157004c2c896090026164401f82ff0156176417486790ce6200c034838b0bc60f3c42d45e3872205140a885048bb320a4009459190ba004ea2680128a43004433b86730cf255bc28492970afa152c20d944689eb397c7db44e788ea1642247d17319f90b961d883b315b508b66a883b319e9004e91280128243148473d83991f69044e00f83c3015d004e055812122d63bdc11691c10406004c21a82bb05ca185a009c12122d608b41018013238202ac35082c91dee19fc0899151015e24cc172c2c90cfe524444c422d8156048435082c91dee42948b580130cfe08b4172839122fa053409f91510f0a0c4400f8261088345b474c40af80ee01f405780b9091d08b609080ab1dee45ac116824505cb445c8e642458c2221e2116c12105923bdc8b580ab0cfe259c88b820f0c364f0427a8fa88243091459b88a505ca185c1228391002608b422082e524020f441c5886302410f4624180d908910b963178245845a044c0098b3705ca4804731824505da0ba433b8a170892230c84d8620848b091430c84e70092407c1e844e7848a186459b80ab05ce0b3450b811b104a0f3c69883d1926e0fea172cb37045a02ac1e982e505da0ba41678a170ff6186c97d83fb09e21d2c0a942e5815608b41ea811307a2012480f8d3105ca012427383d30cfe1e5430d820f03c237b41fd43d181560f4c1e844e78cfe12ac02482e504021e4c2ec85e304dd12ae39e827087a30b9c08d8802845b2cdc055838b0722071c3ee822c848b09141e882e6848b0b341224401aa9a0e2a089cf19002702ac009916b1a3212ac49980ab1d26121c009916b214a3bdc68c8113059219fc8e685e909ce177c200411385921a8433f9177093e044c0ef87d51cd512ae16480ab0d4219fc8bb8ef722d6470410089671cd654fc00d84ab224633446df4d198156004c35082c91dee) (ReplayFast.packedGroup 6 0x24797916b0402429408682c90cfe095418988fa84ab1a6c12a43a98a16097c130915884ab044401383a90c42192414140098f7a25a400441958d36370207fd16b0f7900263de90ad001102ee2d985d280131ef41eb82c90cfe3cbc05d878720ce47a407a820101fa043427981950d3e4dfc9d48f09111623f4004834f2182095434380ff29b106563de8f2f017647a408684f301fa419c100878701ea0f5c164867f032a16ec46f93690d4e1e6481782550bb2095ca51824f08be1abc04f905d085d06563de8f2f017647a408684f320ce08043c388f30bb2065412b91d30bc711aca5144f3a0ce1e1c164867f1eb502ee3de82c9002613cc05d8229266e4904a918e568177004c27987bd1e5e0f5c05d85d9114a24644e293690d4e1e6c2f1854f12a102ee27987bd07ae26749b486a70f361d542ec80bb083e1524338866f0bf22f7a279c6410f7a3cbc1eb84f31062176448c854f12a21e6c36349518bb21d543b4898d142e189c67e8d3f25aa254250bcaed160e262c9418161075a4684206916e931b1da43aa86230c5626345788b0912a34684941840d075a45ba456c52511c920c600987bd07ae229448c85e30d8f23ac3638f4b1ac51b1e311862b163d178e2ec879b0f461d543bc86c70f8220c4a3085e29063189c4c581b108ea164a363c7a30ef21e6c3b487550de2148427b86230c5622b44c68af11612164c8d391a1250611b403f840d075a1122279c7bd0d360f5c27980bb0eb61e8c47586a70d0e2bf43138d28817717643de86c71062189c67e8d2312a202ea418c7bd10622bb405d8afa8d8f188c3158af115fe20d405dc95b01761b1a4e2cf2f059219fc8e6817104421cf40ca8675021a44624cec0131885263627b86230c56058458443158cea562a05dc41f04022f7c79782c90cfe02ec47981352af6474c7b2831489e73cbc164867f0fa613cc81049678c461484315851b15e1246648c86230c562b02493d5651cba40a248ccabf0c4e31123e0cd510c4e2c3a3dec013124e2464452469786821a5a128c5470f7906262b481890f8209449e34927914a523c313934e9233188c3159488922b18c400a49078c4618ac55a48ad89ee06c429048a5914a189c3158c96914b2b543118ad0913318a43158ae090ef4f947504823894e22b23f6cccf0c5a2c723c2cf0b1cb11c2e97a8cb88df318a43158ac68acb39cc7bc83f90ac91a96498841f29451a8e1bc83468c3319fc93c45f98042534a156c2ad14410e361c682ed1ff5170e31689b68b2307244344535a40245b401281748a4318ac3118b1089fb16f40ca44f78c4618ac4c644ef827a054a01dd17720c651ca00ac03b2b5a00eca33801489d705a42a584ad084a1502244c0bf06f110be68886231a190f66a3c8d5e874319e4984403d9632067c6b44015807600f41d0842f002a01ec05b846922b618bc1ec442f8076173433f803d07420e941d18e5b24250e8603e83a100290e9e2dd82bda58e17a201ec03b1ee600f2127c0b3016a193a0cac111016e186201ec03b242619dc2e6803d059a547c01d818f8b9a17620bac5bb2a3d00f601d94f9022e01f400a839b08ca00f405784890f4e01a40ae403d807601f400a839b00a214a4009803b242619cc08b85cd00fa00541cd83a7002211941ba9249007a39848ff87a702ea148201ec03d02a205240ca92970a110296052824e815f39fc13280ae814b4c1c1af8bbb183100ee05280ad00760b2c33f878701ea063c8bb83a3057a02940118013113210bc2a484f70a751116575862b087b10f4352443980d207240ad418f814a02b415e80a500761e1c07a8013031e10be01182cb11321524256853b05ff11ac2bf42878b220bfa12ac6a70f361d5468a8d090c4e2bd20c7c03b0f0e47f48f480f500460b2c052801304aa19bc143814f00d2050428092051132063c498823d04ff09fc2f44287802647f401d959b0f0e03d4052825523d2009444982bd00460b2c14388990a9214ec27d815b279e458473a4287857a00ec3c380f5002647f4052825523d200944498023059613ac143889887571a9c3cd87990efa1d5481784bf075633cc6768d00875718ac2e385b315dd0af6052803b0f0e03d401182cb0026106c44c42558f0e47a40128893059619fc5289205031e1aaa0dac50f19fd031e573851d08410296052803b0f0e03d401182cb002619fc3558545113102be12a93f3036a3ffc1f48ff6814b00ec84880af2b3647f405291e90f0e03d401282cb0cfe18bca6582bd075648048bb86a309de13dc137814b08720ef42108ae70a3a10bc06389270bf23322063d003018e0c7c5ec43ab857a00ec84883bd002647a41d5814f028210e412a943b288233e49f981b52a760d648938fe4887300ec8f4814100d2053c057862f0f0e03d40119067059647f4009867f1d1e226435180ba84ab0954b0243ab857a00ec3c380f5004a0b2c057862f11490af601d878701ea009416580af0c5e532c84883bd002647a4833959b23fa19fc13283ab074a48041d191770d4613bc27e84f702b642ac37c86210d5615642a1923508422b9c28e82bd0e160dfcae84421922a18a43158ada87570ef41d58e7f0d5642ac2ac9205255e14dc29a93332add0eae01283bd028614a444986ab0ab2481429b853524ce55ba12ac9071ff60fac7fa41b587ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144453748758a3a4a0a144c0130511218e314862b1551217e314862b13d90a26004828914460ca437c42898012288c14486f88b7f27dc3168a4e89630ca44f4432d865a2bea1d5c35f02c243ba188c507116d0c36a4d832906422f1a117d5b92b7500ee1d590ad0075082613d8e6680770eac34d800900761e1c1b7940520ce47a49969403257a05ac0ed811b017e497201dc6310075080674c86571cfd042634385be8077190401d40bf91e621d201dc3ab00124e941d5869b0592002433f803b0c2a237c86181db04be08bcaf980b7017e04d442f947304023a6201dc3ab0d360b24004867f1f020c44431811b0286050430a85fb11be0424101803b1d3210d442f410987561a6c1648311027e05040a1811b023e0c341b882ef00120b74837924f10d609742588109041231a47ed83851f09237e8b583aa90d7002433f913290c742941d548318a46477a414d02d2656140a3fdc65701c62082082c00902091fe64f8895b13dd1f0661f8c350a1a30e23dec649114d1ea604f873d8c4a3302395c31d181910b6216858a824b002409246c7909e20821d5c63100260eaa279c97b0c5225da1d5c00909e657ac27980090c460eaa349c31f1431199619483212ba117e631389f88b9b189c31189f68acb18a45f04521a70233fa1aac35514fe189452744f38012104420dc62317a510460048a2287572a04af88c0686ab18a4aa9432d8c5618b46584289863e095e3148a188413183c53d8a6d0a1a297a00ad1610cb1002600480150412470431782ac84130a2400a420182860ba20c7c5210f8103d607383850ac9039e7e88ea91d21005633f80150f0e0b2c1aa916b0402082407a88df01ce44bc08840e7802a0d541d580e701e9063623c905c81eb0d5400a818d0c62063c056916b041208043c3863301ea23cc2bf91d281eb06340c780150f0e03d4319839306aa45ac1048257015a45f4a14863105de10a4004823505ba15ec055852907ba4044805845508221cac19643aba2d60824165869b06de501493d84f286ab24540c6420584fa49aa0c6c0152b360eaa0bac8f30836466ca72818d2aaa1fe200ac18f1ee619941028355002a47040c785cd0bf20804104810d02ea17d415e4665823e17322fcc3550bf117362e683558c6208160c78009002619fc1d591c12b56579c15f80fd06aa40dc10291fd204211cc36386231ade341c6078d490e7a16cc34986648d8f326462389d91a82354c36391b110d51dee2a78525259e239239ec9e1189e57b460790891a911b1e6238c07289235021d5c009055909ae31f8372831f0eac0c780e70029063e318818f04d50eae00486c70c620eacad6826a88e311c477e46c7802a4704573432b8c52336a135c26b002a470419546199bf635b22fcd16b002917368528014840b081475c426b8b9a08148e08297204e18c430985cd040a09aa2e6c6310bb10eae1d5811f0b99175631e80c1090a3c522e6c0090719167e3148c62885f34ac682850d1ab10e361de94290a52121c1c643ab80123ac2195c00915cd0c4e2f88d5885cf09ec14b426b84d60a72097c60b1931002600491c1025e0a263208014825f00248e08355002a081409783cd05ce579c08d88630c8e09dc060412f8012173400491c1040a0a74148812e84ff3094613409f9aa218a46614009801218bc04f41d78796175207fc56d0a4a53fa057c54703b218cc2bf409f813e25a40578313013e039c9b480ff041208040f7800907ae05d43c391e901ea02b412b80fd0b7609fc319847b018215fc034905524a250a429483ab075a39fa0bac2090402004c0ba90a5021a095c15e951f248244e20bac0e7215a082410082ef002608d416e8261207a550c852810d04ae0af4a8f807724821fec99f957b02863dc419540af813e0c4c0738969015d039e00991e3239a10bc9208225004603d41bb40af81fe027c85693b304120804004867f051204342cf80af0f0e03d4088886900d209bc32b9251077a038c35580e703921562057c0090626167c07f8201041217e40ba86350506027c856828927660f5c32882350c3202bc32b80c703ad18661eb850b02861b1a2cfc28901fe027c104820100120894130825f0b3e18cc0868787022203d485682c90cfe1aac32c9251077a039c9b785590c32121441485e10691039e47980e68b3f03fc12f82610512043404f820904020c4c00485f9207a05d4856867f0d56196439e859f1d3105d61ed83df02e91cf635586590ab20ea4aaa89c68513429404f41d79f7e3b947e28fdb0192075c14482748d8f174caa8830a8bf341cc1e287a902e9174e73c87ec857b044415e8026885f3cbc16480130cfe478c8e692410442348218ac31525a50ea60138425113d0c4e318800881ff45ac04fc91500131ef44b480090f7a027c11482c9292645e4311851d24d902f634d837121f1027e33f87bd05920f5c00480bd0f0e419c8f48201041203fc85680f50b76237c2ec82572946093c22f809f20ba50a212acc830a2231d207fc69b06de501495e830f01d6447c3bd9177075102f605e87bd0592004c33f8f2f01fe0804217810d04aa478c39e924102210956004831304a910be85287bc84ab259c31c40bd8012142c3de82c9002619fc8568f2f22d60804852810d04aa473409c87d304be056c05e9063267e15b4a7f42558f7a) (ReplayFast.packedGroup 6 0x95a117c629131903ce06380f322d62a4c19385be81e70a2443140c7813e031c326822f013e03cc063c09f1d2e031a0f1c51f2965031e0f180c70012269c42f41e3909e2e22063c0c7013e078c326822f909e0e2c1c8864b0529078e04f80c71d2e0a5c148829c818f027c06380f38c6e1762063c5d9018e027c004862910c60da445d88450712156c39f88ec818f489444c409f813e0f5c0049375013e48945e3409fa44a031c04f80f31aaa276c28f80091752174cae08d6b251e18bc14b8ec31892359c1398d43058623ac0b0908481e7031c91280f31982147c06380f303c600245b5889d0f360a5c94786fd04e608bc61541e38bb2489406380f31982147c31780f3018e00245b592251982027c44e8799205e0c6c5ee8ab5279232c2079d225018e078c079851f0f5103ce0f1827f01e64894063809f113a1e6414e928f232a1adc114826684ff17640f1c62f01e7078c37880f283c703cc13f809f1d864894063838b03c60d3c2918d0d0f5903ce91280c7013e0024079851f17360c6c28b8bfd156a345a079d225018e027c44e862d0f462c3c3bc93f50ab6157c2b08b0715f6148c49640c7818e147c0799225018e142c04f86290a2e32bc21b93ec8de3184c9c940f381e61c8a21bc8e92646436c8a2813908ce42dc06040f3818e142c0f180f284ff142c0f1c29d232a0a5c1c8838b0576099c0c8861103c657740ac40f3818e147c31480f3018e027c912831b17b6145c2e78ab5195d03ce0048a92818f180c06380f30c522c7c9128cc7013e0a7476183910576282465f81af0322184441893eb10ae32da079c5d3018f03cc44e879b0dfa031c2ec928f052e2cdc139822fa1e6450a079c89d0f361bf4063809f244a18ac31480f3052e0a747618273232a0e2c1c8884f14120aec133834f0322376441886110f5a450ca1a938904fd03ce314889d0f3240bc04f8009244a22643178863156a4f2456e40c7813e002491293db001222743d186290ef22da47618b67215247e204fc0c7013e0f5c0049374813f027c912843d124a027c91280c70bb21ea414e928f00fe0a5c1178273086e227407944378f361e8c37886fd0eaa1de48a1834f071206bc2c98437194e235c4db44378c4a10dc4eb888f19f9027e3019225018e027c31486231005027e4929225018e176458f86290c46027c947889d195626e4616879b02061c643aa930f182f1714a2f4925818e1c8e0048b18818f48940638bc7124a1c8c2e7938917b210f42e98421113a14d43cd87990eaa40bc2e18103111e12e44ad83af092632c48f38bdf8ab63d62391d225018e2f1c4928723134f0c6c5ee862d1561031e9128bc7124a269c91294290a162f7c09c80c7053a0e448ca819102b12f7e9128eee97b310d446a49a797b24e242e79225178e249431493eb0d4e1e6c37886fd0eaa2f7c14b829d07160e44139807f069e06bc8a189a711ae308a5efc62b0c5210844c282e5111d2f6600488630e470a7415d884f0e452f1e2f6911b2a2124969128009287a24945cd8ba916d6227423787a30ef22eee93883908e4737648ca8722924b0024549829d052e0e2c1c880d90c661f9a430c527124a21825c7cb8f16332cc458c4bb9820624fa5d7c3b31621262e3168a9c8b87170c4c54a938c5618a45494ba1a7ee4f52500c62312cd26364c68a00852b1f9c14a408383f2020c7654b8f864e0d525c4c29d1bb246549934b19974a18945b548638c5618a4a638862918712844614933804642ea490c0091265240633e941e8d2b133c34a45e98b7617a200bc4a3002d21aea0d90ec8e13155c490443390d61c22198c47f1201076658c81d885e310cc19882f096f74e349c8473182061cc25bac68d26d90d1603c834496c3071c1c44b5b8c522dba59bc6232b752cc63149558965f09f483292be963f18a43118cd8884f47cc78d842693cf09f472b91248d6f40bc3d486252b76301435b8c0513ce34fa42fca9d0c5a2daa2dfc85f0b7d2c6603c807d0a7d2c4628e945695ff06bc3c94afd8a3a30ca51fca3f23cd2bbe6378b7a947f253c473c371044a53ea426c00b1022563a3f9ca3f064e2d6a3e4d023064a1f223f2c7f306521f923f9c84d064e1fca30ec54704a2437430e88e695db22f41cb48d9893e148c46c4ae38a9a07aa4dfcb6914ae264a2d1cc37170233c42d189be936b26d45b04ae18d0e1a145c48c7c95b7426464f4ad5827214940ac4ac7864e2a42560cc790652183a54bd56b0a4a098c83f49e3952a41d454b43d993c60f62523c51f148d24662508547123219ea55fc55527bd1e4e0ae8d9902a514263c980270cf20f4c2844ab583d6151c554c49f0a46545a527c13902b2444c020953083cf463c0f34a4b9e7e054a523c5171a3d28863cd87a10dfa1d0c51090fb18763134618901b188128865d78b8f16e6406c5d04a19a4664eac92e932b0615285e0e3886894130a748cc839093db352c9418d0893d346445be49e786be56424e3cf391661259e9048966938b2d8c9418b66933b44fca218a08931b0c8459749778a3e2a6a4b3ca250636283a4a8c5af039b0734434491981ee14f23e4c51f29511eee3e483888f23107c2a491f3294611ac3c846cd8d9a1eea48acf37064a2dd247eca472506292a47dc9e701ba055a472c51f1985237e68183cb19c9144601d800914c2)) (q (ReplayFast.packedGroup 6 0x260c1c7841f08223a848dd850b1395104600480610c462cf44d1841117d247ac081889d0f361c643aa82e30b8a223a1c7c6ad140a0e3a4c1c00900c2260c4c5c31b10c1260e4838061886201844c18e5513f9260e2188061130623b420f80092602262c18d831f16860d7c860850b0a363a849a8498b80c210c4004898311da4c044c5917d26a1262e28d889d0f361c643aa898b064a264e59583572181262e5968bb71336040c60b888e930701844c1800913160c8418f862b13d526361948bcc931701844c180090c5612c62588aa6930701844bbc97706360c7c94549778c5640aa49dc32106360cda030c4310f9e21d421886ad00c2395449d831b0c562a3c4bb894586be430249dc62b08621ab4030841f0c5e1f3c72a84730a921a0c5468ab3154a2abc2d982c30a3e22743cd87a30f1e1de424991d329a61b8c010800d0786467417f40618f9e073431a8060925b16cc3614925992631d44da9223190523b6390887491d316cc73848d7952a199454c48bf952a0ecc4f1489983de4a3a441c549135a2142424c54f259e1aac336866910910e3e2a786ab0cd240e477a879123e2467c1c78e5690eb152420f863510d211ec881486386ca2cba430c6230c562a7a1dac41f0769215e884936090a3107c8f983bf0cea0bc2424c27d235e3c6c91e88069007260c5578aab155a146cae5926102f247e23eacb950cca2df23e5c6172a8510c62188741801218a400986f18de20c7c93f46f1a8d62f12332c3b310e915ce3788c55076649ca248d1e9020a0b2c93544318c523ba4218862909220c6c4a2449188620c6c314888311a910c63148ee90c52214446a8b3088230b0c7f544098c220aea173c64714d103ce2b09078818f1034446405d818e03cc02e8c5d05ce002495142e7818e03cc02e9382824324fc52d405d85ce45ac20482e707ae189409080f3018e10442188683064a2e1c5cd954900b9104663d8c97191a1a1c28a86a70f461de42088631193510de2ad941288231584a09440985ce18b4312812101e61024208928f2141104609086250c5a0b9c20480f3082210c61928b190c622ea2208c1210c4a18b4173840907ae03cc1928b8716920d5c28b889d0f5a1e6c2b18755172651544308b7888130f5c07980c7135e31ec64b8ad116b218c49478c9b0c5e325428b83cb272e1e6c3cc87550ebe476c26e8c6d10c23212173c0c701e610449734121824203cc06386648243048419280f308622e6c4ca8121081218b458c8a9d251e2d243188ba906ae57141738b92881303cc09080c7064a10c45cd954923561024090832501e60ca450580c725ce0f5c2e78d131e3e4a743bb443182420c9407983291416031c97388670c5a0c449478a9c881318945d241218242002421b80f3018e28dc51143c98442524a090c0c701e610dc97383d7228a436c1e4855b0242323423794130a3e41e43bb8c9b0e8215cc2048c8508621242173d28f0a46127c2a391f712da2bdc820810f05ce202a21bc0c701e610dc332c00922d6288a21bc0c701e610dc316928f15a110de06380f316b226bc636810311a64b9c19383d7147a0c447048c8d0c4a325c2e783af192a27fc98743118272149421c82910f7a1872148ce6d0a4a19e433b83112225095e62b8c65127e3152079c6650522031c31480f304ae0f5c3e486b7086e0c944c98b6916ca06c434386a70f461de42c984750c622dba21bc0c704ae0f5c31480f3052210dc35bc7c90d6e0c944c98b7316d22d940d886832c1d1ade62d8c5718ca0ce62b090308523031c31480f3271a095c14890db0ab60ce4192899316d206c449d8b310b9e2db219cc257018e18a414880f3067210de311863118c10ce606385230f964e344428ab48523031c31480f329e60ce43568291064a18c459842919356315462d8b4f02060ecc987875b0c461e8c63090b305210ce606380f329e618a412b83d70d6e0c945b18b7316d22274549879b086e1bf43aa8b45052e20041ab827306711ade4d58c5518b62d3c6328103076654b444e40f3818e18a43ea80f30d6e0c94428886f16311ade45f886f0c463182079c6290faa149c35b825707ae03cc1928b7316ca1a0c28b86a7086e1e6443b8b45205e3d545b340f3818e18a43ea85270d6e4e3412b83d7169e315c34385170d4e1e6431186f918c24a3c60a88770b9e0b0c079922118bd1f5635b80c70c52095c1eb873f8e7e0c9462a8baf18ad1cfe5b18baf16c91c8e4d58c55169e315c5dc8c648d6f095c09080c70c521adc37883250a3a2d8a378c51d18a91ade063862904ae149409c8e6d271a0f5c35b856d21c236fc234903501fd1ade35b832516c62dcc5b391ed11391ade4d58c55169e319462c869782061a4eaaf889c8ccb45ac12b41218242451230ed4930ea2475a2b9c61d0ae63b8c34b87d4886f4a3c54942958b6a212212bc0c70cca031c12b86290d2628ca148cc650c6e317a144c62325b909fe13f831b148909fe5a9831f1665095e06380090c524e52079cc59093a315a063c0c704ae45ac5c7825722d603cc13f832716d608bc4c5427f818e095c8b58b8f018e095c11785be84af031c0798013174101762b0805c845f10d40eac3910716071c1b38633018103ce117916b01e6031c3178b8e81e7031c079822f22d607545c7422f818e004c11783270636) (q (ReplayFast.packedGroup 6 0xd4a3fdc6cf086a0c0c31f863d1042204404880690ff526be4d783b326f50e86181909302a90c0e0aa86a10012017413082652ad653ec7c0830310e61e4c4a983770c622132181c5232ad653ec86d88772559055618183a10aae02744d889c71d2e43a493781bd07060a7421a852906c248c432e819903fe05540bad0bf02ea009a4e3c3a1060600249fe891513723c5c1d0830327fa02e400489151372191430949b9a7fa26c404e8429046a0a14294903f1b4e1b346c949b184ca0d421d0c303289a0e824d7c3b3076231524cbc55502323d021ecc66d22c90e861ec93fd06050c2640c8e5686070c2491283a1060610d4114869f1f0200247298e5704ce071c4a8c8730f250c0e184830307421a7c1148f81244a10242a99277124b395c1e6899b11890e865ec861286070c2474b800907ae08bc4a8805d04c208bc309869f1f0219f474b805d040e07fc1eb8819118a1f5c72b923f038e0e24181834f216e142c8608b1e8613265c18483a107b2153c3ef86458c8a190c361464da72e4c12325c64b0c9a1b0e23c80c10d6b025478a43d9801226b21d0c99706121844004884d022608a41d08e5304cd0e8618483d70012265c308884d04521a7c321864502260e847c0891504ca21cc46287930bd2107499287e3136209cc8e18e7521ee0f6431182bf17222d2c5ae86b51765044e005811287431904184c613135e10d43188309061723b431985910b024ee2184c9970c2626bc185826104c6002457083d7122a18c4353879b0eaa1e64294928f074219c4184815b02b24614ade87071dea15ec14390010b8a3e62143cae117220a1c19285b3124a319c3618c1a87434a3c1128631074210d42d1c225044200242d1802701364a522d1d5bd0f2618cc3f1829c8617184c4d78435061657a404a8868861700244cb89150c2626bc3188ae107ae1a9c3cc902f0f361d5437e84350b4604d418589b5aa4621a24d8c27d10a245722d1c5a304ce198e03488688b4700240f781ff040e099443988c510ba1e4c2f4841d039e09cc1e883ad0cc617942d149af8012265c4d6c3d70e7f18a439f4997932e18448be86ce9357019c3fe43d9864a4e5c3cd87690c46322481883d88d9f0024426404f813604741dd804e87730ee420e86ce9347058c1d0c2d5026a56220b1c7d70cfa009c0b183b9083a49441d0499d92a60dda4cdc5530bd20ee420e8293089913162a984c4932f45f430980091f060f5c31886b78c521ada4c6c3772455262e4c58325173a2e2ca898b7c9317323c638951318fd260e2538f2c92ef34246728cf512eb158487a91090b1925ce4a2862312e62e2c5ae8b9d132e2df483a81b1075a164c745846d20fa2e524b9c325136231fc8ed8c7092a3188c3148b1f166232ac4dc8bb91965251663c8325170924ee2e385b30c46244a426c6230c5254f459840b98aae01e400f80b701722134ac64907a0ba1884049890a89d713ac1d3484d909a0f0a47cc14f02a248c2218c557236e10c243fc54b24060762436d44d00c115d632388f8882f12842ba84169087155c9448199021642fa404c809106f093ca0748098c263a0a32ec1152905183e3078327170910c620f94d48803155c20f8e7d02d2541a1c7c02526ad0d4e3148cd480c3180c1a9806106f600ec318828886f728a400492d086a7004c218917d06f60d4c18d922528790dee218837b234a45f41bd835306361a240308b810d4e1e6c3aa8431071e19945cc437b896210041a9868906f61a9c3cd831b0d1210c43118b7d169621b4427838b0cba20dc5ca857501510d4e1a991a500c2188c3158c1117b22ae23c3c41f1d410d4e1a984b1a2fa10c21a9d22508020d4c318862317f22ffc5e08be913462cf40b0841b87161cc433043538802188c21893cd0c622fc43208bc117d246d44d18b3d23b6125460581cd85862022030c43100c2073420d800912e612441a98321063e28aca858a3912ea4d64ae294850c46156c51d8a1d1d022f4a1a9c1cd0d5a018420d849106ea00244b984310f0e241c08f862b0962257443f933f10860d4a483c30d120e146c4c68a1a920f22743cd8769120e0ca4a808a150f59241e5e58bb72a0a2f323c3c41b015a10c220dc1cd00c22d5420d93010abe147c818441b839a106c2858786900719f481b47878862188c96e872109cf1644737441b913a1e6c3aa8061039a2d54218854f0c464b7423f87210cca16449a885270b5d0736218917d08360734273452d94ba29cc53c852d12f9106e3c381cd1006004c20d851b1339200e0308787039a22740098bd912761e8c3bc879b0ed21d5431588028f0f073421880ad1402072c73793b90a16156c87987ac839b00240e68ef1082355441c541cd8f0e10c400492cf1092073420847878d5a1002208c98b120d07362a7847f12a207342858105a20a4302030c43100c210444a289fd0f0e419c8f481050236214495a820e928b1044004843100c2152418a885112ed139e0098a008837271c18d8a02882310c4030838f8a920e2c355866b13860bc2030c38f00c21044004841a88230e3c0308288871f004c1c7806114010e3e21880611306104418d838f0012107c4a28ea12376142c2ad889d21821e8c1a7835f0ef20e245a58b47035e139a4a2c43100c2260c208831b071e00243118b4b23b22512208c43100c2) (ReplayFast.packedGroup 6 0xb54331815285ab022c09c837723ae214c961841d039e43ac1ce83d0845b56f44f140ef845a4a3c0aa822d074a022c07c911b01de04e416a893108320ddcabd922b21d622dc8f343a5844a09a216ac155045a446c060422d845a0f5c0aa808b002a03e414380ef040e07bc09c82d502a6097ca4982bf2586271a16ac95308c2193a116c155011600540778207027256f4971821510a61ff48ea837681df03e40aa808b002a03bc88d822d05aa0e941f7839d00ce09c21f7c8e7074a04e41458067018211a48f393170952246c7f943a5a472139451f42d5a236053c1368225129e0304234931704ef33a414e422d827224cc116815712a611844a794fe845b56f40948b4100ce1102077c08b01f25034996828702aa005409c83d703de081c311827705aa03bc116839d051601a43de428b82a6254c230932505150e7680f83c3073a479a145c82724021f8c224422d8272156c2bb923909ca28fc0348153035e4c942c6878519ea49f44e840ef83de03f40a795bd01de4c54116828b22da479a145c55b247224f42c5422d99ea08b461e828b17390b563ba87770ff61e7499c427787ae0554045801501f20a1c10381ff027239344998905118a21cc1d185e920fe4efc13b8069129d0a1e0aa808b002a53ca07cc155011600541eb805d03de53cc426863106a602f6353879b0efa1d544d840158a46436c0dc805d01f207fc4648547255a005405e41b98aa607aa07cd0db228a119c29181390d4201740ff82071192151caa38aa9265a03e41cc83a5090e0fec03488b6817b53ec12f8ed0811710d404580bd07ae4de4a94851515c21a9c3cd875502c74c0c9ad413592e20fba07cc0270fae06e205ec08b22fa06a2045c15507ae02f407c8163026a221c04e842902ee251411a82850c6257a413b83770a523f6c7728ff101920dfc15282b921a2022a0b1c0f9017a251457083d70d4e213404e8623131504d605e89ac81f304d405e894502aa0f5c31881630a520a1c20f888308e603e41388f9b00ce17141e1900281f311cc2a481ff040e4c5447984470a7a555407c428787ae2514326879b0eaa1e640aa857b20320a1c16891d5040a4cac8404163928a19343d187790c521c8c1928b65137e2dca09ac0bd128a2b841eb86a70f361e8c3aa877912e6213205ed3fd07ae0b5435b80bd026a12848e9946d10d104d61eb82d50d6e055409a804f04e209a4947822102c61f5c33784c50772053c01381712bb504d616a857b07ae1f243268799205e1e6c3b4877d0d6e2b840aa81ef03fe081c4cd87d7118a22f43fe813501f64a1c0af83ad0b8e197c2d98adb17923f74359852f06fe321a16ac6310179058e4d18163044a3e0205ec3d7017a45f435b40bd817a07b61698195844207fc0f640bd82aa065488d805d009e0b542a98417258602f406042d5832a017402787d7098a055499681b9004e462c0a78270809f019c02741b985aa04d408795f4832b1f241eb8ae10d4e1e6c3be81ef040e21340ca85530d360f5c20b92c30cf602f42d880c10b8e02541d681b915d906562a982070d364cb40b1867d05aa043c0ca42558076095419485108bcb17944adc6830d0e320c1948a6e8bcb2b04353879b0f321d54817899d0bca423c4ad8a63065231da4cecd1518ea0ca4530456d8bb643ac99d90c082ab05540d3856c910b04e41c7924b10a61ff486194928dcb2ebc9ad45a38722071c755456d82aa186a296c60f0c461714a6c86a70f361e8c3aa87690ef227b44f483270a59118e00e800b042106a63148b7a82ab05540d484630c22149409c893308721424571826500ba0a5c48593b48a1314940df83d91da2098ca4942658012081c130826529262b541ec812888c706a49128613035205541d0c2290d42149409c94fb2ad640d4281856d2ada22120d4c1a9045e06a40aa861327ae08a474b86a1027253eca498f810f4a19b4169823d0742044c1ea829d06a2026c42e90eb0a110f563098207118a142487587dd08e6070404a86e48743184c40c8e970c2608f41de944d1d2e08f4114949305a619b409c87a50d423e04991800900ba081c13288c510e614243c983d3038e118cab74303a16e2714282423da64604e4291914521b62aa485b83d50a8e08f20d4c009074253cc181815507ae06a43088631133a098413183cd06a2272c2d189ff85a255448eb45a3933a05540d482250c62168c1bb91d68b4706a44ce830304c20e8421a826306a20b542d149cba9e60f5ca1b83b315b623ac3cd8755097e03f40e78792933b055418181a90c620e84ab5899d13960a5a4ced4930cda55ac81f899c93c70ddc429499d8d420024130826529f63e04439899d0f2506a60aa813900120e84a79830307ae184c089822927820afc3368371207e1aac2a489c70c4617143ea875b0f4606a23eac7d5064a0b8425f8c70938f188c3fd879b035322740d447fb8e321d543ea832505c64484a624371845204e49e082d30cda1e943508f8129f640d41b887fb079a28fc4e2c3d501811fee10386bd0a110e868be830380120e84a79830302aa0f5c36786110ff60d4c353879b0eaa271c14e8297012218a42b9854b119e15c43f384d529f515ce4d78573064a27124e5d1c329f5271e00494f307ae1a9c3cd87550efa07bc4d8c629135e171c32f85b3096e32a21a9c6830d0a)))) (q (q (ReplayFast.packedGroup 6 0x3bc1eb801502aa0aec0f793690d4e1e6c3be8799205e1e8c3bc80bb0c46044c1d6819301f5044e2e385b303a503ee15d838f07b62cec2bd8d111d7903be835915301be113a035c04f002a118c74b80bb0aa6055415d850b20b6003c0f081dd247a0a640358621087e202205dc155002a0aec5c7404f82aa013c43c80690611013e0aa801501163a5c15d83d7009e03ec31180bb16a209c403380ef1f8e058a077cd9b077a2d6c4a4821520060b840a78f048177013c15d8d9b1d2e0f5c0f78215022602ec6b8821d2aa249ba05dc1ef26460f5c2d988eb0f361e843be877f0b8e0eb405d81390d4201a412f80c11f023fcc3d280ef082a552a05dc68507ae09bc10b80ba82c74c8c09c90b702c624c4060421d9ae227745d58d03113a0ecc36442159b360d4c4a486a7207624ea0b1c6a112663b74254802681f7055400a804f05763a5c1eb936928521a9c3d087990f461dfc81787790c4603ec13482170176074a07dc62302aa005402782bb1d2e0f5c0f7936928521a9c3d187790f3240bc3cd877d03a625dc2d983b30b8d013e04582bb1d2e0f5c55a936902c6154c93b905b0a161a9c3cd86fd0c460854027826904e20a5c3eb8149029e0544139838923160d3c1b08301004e03ec0af833d2182314210ac3d705763a5c9b4808b20b6142c353879b0efa188c3d187790f3240bc2a981ef040e074c2d985c7075a132c4cd88bc83a735c46ab89751a51058e74b8ab526d2022c1eb8163037a2afc93781190aaa2d5c0cb8097069e0d84265815f10660eb4799880b0a1642fc8dd86a70ab61eb451041639d2e2ad49b482bb07ae01740f781ff0c46058c353879b0f321df43af893b075a244c3148b1f11de32cc0c995031976230c57641638c522392091c21506ed022e11081ff04d100560aa83d7002a022c3f281230272058c29281d326b614741d98e4d20060874383804b004a0f4c482421d91f605620e9d0cb0a9a220411588c882c70054317808b07ae4de400a81230a3e058c9ad81d30f3622743208a1283a70ecc28f877d0eaa188c40084bf0cbe171c17092f082c71f9433e849f1f5218a48ce8b7a82470054317808b2a521f9400a815507ae048c42686e50a9e1a7c29380170253413ca05822b20b5048e00a83d7011654a434393790a2a1a9c3cc902f0c824f24509408b802a18bc00a869f04523e040aa808b12822064077c8c501dd022e04580150d9e0a1c184408b802a1a7c1148f8102aa0f5c045884d0aae027493b81230a5246cc81f41238aae1a7c48f91fb02464b04111408b802a1a7c1148f810b92055414283d705de1f24426808b0a5246cc094811302c504a67df823504da3e6c03381d30252087478887050e02433a0b1c2290d3e05541eb81ef040e2314445957322ee0afc9618641138d022e8be884c802b0054045852502c61f9444282af06a206a2157c0150116149449981630fca221409c815507ae2b8c9ad851d0766442c8018ff3168223fc5274163802a022c292813902aa10e40b184350cb2117ca7f87dd0b2a19b48eb4163802a022c09c85250872058c2a881bf24d2569c98d80c1044a44c4a7d4163802a022c736852502aa0f5c5718933109a153c3bd8163055e0ec416a839d21650b5628e82d487632bbc56d851d113a0e767cd86230f361d543ea42af87660b520b1c87315aa097c8c09492811700540aa808b2a860f5c39f8f830029022e570801502aa0f5c04595290a2e1a9c3cd8755109a0abc1e581630a4e005ca6f42af8fe60c941948a0c81172b8400a8155050a0f5c11a884d0852153c045807700fa1f7cac6844b0a4e0eb423682af0a2e3b9435386cd0e890abe3e688c6811721341eb808b122a0abc326879b0eaa0b54311930312110b563119340855f0054426828b8f7a0a1e24086b48117022c05ec207009d022e00a80858a4e005c5c187fd032900561eb808b002a424c05e937903524d6c04e851b010a18c4509889d0f3646f43be865f07664aa2042c01507ae022c84980bd035202749ad87e502ee05541428351071e221447c93150766021419483270dad02f600a808b050e10d405e8135910e04d411282af29f504d61a881ff1e4a04d440a847b0046497a09ac63106ee08b48eb40bd811600548498287086a53cc0aa83d7026a0d4c353879b0eaa02f40f7911b0c5215cc1d288b2826b10d411a909302ee055414283d71d5e208427a83bd026a02440424287846a022c00a909302aa0a141eb884d08520274a79903f1c9a36ac47c86cd1b2d08b6336903e8173027411680b9001a42fc9b3422d8aae02d435d810b10d502e684980b9129e0e747ab845929b904d61d889ae81df524c4d5826c802b022c1eb801526f206a40dc935b0a3603bc1d98631142622743cd877d0eaa200432f85c703de554407cd10b29f503be00a808b035206e49ad87e507664de428d815507ae188c0778a13113a1e6c3aa84bf026a040c97840ef82721a84077910b29f6524c7c08ff305a649340dc8139004e04a420e91470f7a0e748f380950516411c22440ef837204e435083d725760e3c98a88731c6a0a2c84f825f1fe5005621a808b02721a841eb828701de18c400a82d12ad60c3c10b834f218203e200ac15501de005488d886881f32b6c34288a9216500560778635011604e40aa801501f203bc3188207045a) (ReplayFast.packedGroup 6 0x18ac41a4113820a0054024800b003a0024109801f00f601e41eb86230c560d6c41688350b9e18c4969916d257220f433a90eb0a3e479c10841058012012400a862b1039013e11493c0809301240098049244a013c0248015020a044c3158e9727a22bac315801507ae22743cd876903ae50ac0ee821515322a544c08a9b2a0a2a3a10ac32713de27cc34b896e83bb0f5c00a81d72856083402e84a721823bd41a780f723ad075e44e879b0eaa18ac45f83270ff227bc081896e8227013c00a8105041a044a082c0150c56077457581dd009e012400a83d703ae4c8c0848215020a085c10e847b0cb243ac30890c1069e475ca7d8389060a071c869421d8c5218ac549842115be1a5c4c242178c56188c27b886116121a5c578410587ae22743cd801500924c8c10b89310182071c08242178c562a4c21082e503a50856084942b0c56188c10a821682134c8c0844217961a2b145938aa315ea0b0c317849716460ecc2d995c6842b4c8ca1580ef05061a843158623043a129c5748b270a9247c420f91d3066219dc33488da83af0774315804f009200541eb81d701f2085410b41d783ba18a4315804f009200541eb821d042e22743cd87552712075c17f80a915ba2a4c8ed8420843b0da43248b61114d085e57a8baf1605077631580150136077428f960a83bb005404d804f00920f5c76180f903ba08569c4889d0f361da431581d704222c1457c8abd0ac656a2108c6830e9a078642b87ac83bb18ac3118b27162a2c34581862f24a60f2c59141d793120ce44c3410986d222ec5b0894e81f33e942bc88ba809f5134024c04f002a012405fd1cd00124e82024c015009202fc3158ac713d502fe00a80f90093012400a804f021202fc093c52509cd042600a804f0136042400a83d729e6075c3158a9115922b641d9889d03a61e6a084c109002a013c04d804907ae049c0ebc631017d0556350940d0a924aac11491751f0205b2093d4f3064a18ac4c08a9b154606c4341889d26c21e8c2af8779159a129c0934109809e012400a809b07ae0424a79862b017e05545488ac90766074c3cd889d11d62b6431b8ad283a71df43aa84b7097e197c7a741558c56005404d83d7064a18c4551889d0f361d5446b840121820d5c547410981de04e429283a1087206fc822931b1da2184c0338213074a0302077c2d30791026e04d81b9233a0b4c11594928137127c29190930cfa04e4350805d249610ca027c0ef009e0554056809b215a0b2401d8009002a0f5c56086a70f361e643d18755205e1d7c3bc862b03a62b245678acb15b2488c2b08495021203f49b084df05d606bc0958cde83a70ca44fd89f113ea295c4b7415592d203ba094c4eb076903be0948915002a0f5c0778ae10d4e1e6c3aa89150c5622fc1928ac926062b2a084c3d721ea15841a794a1021104a68be804e824f0c9454d89812b9a474a077c62f01dd03e61928329066d03be00a80bf90c202ee19288a4809f005402480090df20ca42df4049802a2a4c19286f8802b10d400a867f009e40dc024409b807600244ad4049802a004c1eb8155002a42948b58203009242b404d804f01fa00ec00480bb1d1218bc248863526d202fc31486a704ae1e6c194875524b623f205fc3bd007600241eb82551e6e2bf4194835724b60ddc7f240bb802a0024311862906aa0ca4630409b802a4844027406b8406266c093404f802a004c0274049821a0124164867f1e0e2482027c435002a4294086916b0092044479582c90cfe519408f80fd007600241eb917f009e42342f2404f802a0024852811f021a45ac02481111e560b2433f9465158200ec856820301fa0f5c2ac80bf26d21a9c3d187790c52095c19484f3149a295452b8a48802b00549128015289a01ac0aa80bb009e01745a8829d052e025404d80ef1101013e027801500d602ec2318391038e03e485e94fb1ca203be32184d48177013c00a815505760f5c05d860f01de01742948e9723663e6c1eb86ab0a9214b2077c04f017601ac00a92bb071e21cc2948d3d07161a7c0aa83070b6a502a05dc06b002a055405d805d16a203bc34f829d052e0254094838902c605348c541298c861f9a077c01701dd02ee0aa806b009e0e3c23180bb01de1a7c00a81630252071c91e81dd0b6a084445e940b007e292a0b1c389029a051c9158961061d04a6035804f08c6005407cc3670c860302077c5530d3e04a205dc04f017501ae00a944d00d6058c027801500ba3a5c07c8b5102720a7414b8095013649743f394931fe624c43fe90eb079e479a035c16300d6013c00a815505760f5c0f781e10a16188c07785b311d61e6c3be85c703a60c9c1d98b7c83a70ecc52e4163842a074c035942902aa14a41eb82151f36013c00a82bb1d2e4da4353879b0f421d543bf862301de058c193823903ae2e2a10ac06b0a5250a4027815507ae0e3c1ed9315201a400c0aa80150576188c1d988de83c3118c44241d3802a013c0aa82bb06a22e3a0b1c97d141e29ac8ed8a5c80d7013c0359093228a436c0dc953f071e0172035c67d22f601ac089c67d22be017207dc217294103be5328a8480d7013c1c7801500d60e0c0de926f0aaa483c87e836107824fe48fd406b802a013c74b936902aa0aec0f783d70176154c03586a70f361e643d1877d205e1de43118113075a)) (q (ReplayFast.packedGroup 6 0x6c443a8b972ba64a0a003c181002a058c15f8313014e02bc1d985b30be21464110868b0c520cdc17780c306aa08d43ac875b0ee2171c12a81fb03e20b7c24c849b11ba2384003832e86ab4a0c447813510ea273216fc1ef05be0b841a88297053a12fc139807f0ea61d7438686f729de4c7c94789a88187074c3d887750272133c00a82ef077a23d463188f10186171c3c0875b2506223c65e89bb0a96233c2ad90af0d65030e0f782e101860a747738f2703220e1478e422180120cac5da8ca5026a27940d8888f02061d643ae87710dee171c9c3818683030c4c1d9801502c60afc05383370012356464e8bad1ae614643148cd3026a277c0d8888f0eba1d5437b87750302564c8fc815f0ab6495c6a240a782c60afc19b8313076600541b483970be216cc09c86a10012005428c862b15ce2a8456b8b2903a61a2c3d880a705a2475c1a795d50d66088458540a7958614d41618357102e029c3594337827208a49e194fb0c76206a189c1630c6202bc00a816319ee31cc15f8d0b066e0d54176835304d23414189868b0d661ed409a8779137a564c0d883f50b1d0d5600a80af02c60afc685833719ee00245bf8c730ca208d41a9828504d234142d985f10d1618a46568135137a06c418986b30f621edc3da877d0dfa1ce43bc85c7070e163c0f782df03e2379c94794ef18690cde1a794252a490c4e2ad855f27fe33ba134c2290c2222041038268857f0afc1d980af02c600541d880af02c60afc00a82ed18e60d5467b8ce7285214a42b0868d0c5e34142f883cb07390afe0b18631057d0bae1e5869120ea1d643bf85d0857f0054057816306ce0e94a1483b500120cdc15f8b9f062634740e992a707961e0c2e842bf802a02bc0b18367074a50a41da83370b6600242f88629057e32d46408b8d1a66074c985877505d6272444795930eb21d6c2ad8ceb0ee2474c249825485d750a429485571372393435542bf8be216cc24a92a720ea0bac3ac875b057e2ed219bd4291ab232746958d73263a41d43da87550eea0cda1dac61110f201a482f43a5874a0ec63188d0a874b33dc6398ce7285214a42b0868d0c5e34142f883cb0c5232b41cec36f137a06c490d834f2a4a0b448d7436f8aae02744dc827920190d9e0b183670c620054317836f072f18ac589436f86d218ac58082eb16510da63158b2086cf02bc1aac01506a718ac579433983de0f3219bcd2b085e0b946b9433182064ca20b1c163015e00543118304860f231413443058766341a180c49509650bae28c868b0796158484142e58ac242bc87a42d58eb21d6c15fc77104a909e683092c1089909be09c826d277e444c90085e284db16ec5eb42558b8e0b7c3c641638c4608ac0578009002a32845d88d5d1a0e14640b186132222074c3d882ad043a09546ba87c511ce4f3462780b91a922784941816102061d7437b92e884ab08e41a7835723ae0b4462742399ade1a2caea86b31a9208862ad93fe843b35bc6ae8d070a3214a46979003079653348064163802a35740578d070a3208ac11482ad02660dc4a49956b1aea19b41168c4f211a27849708d49092e0952099cd2f0c8241dc6ba908b0ea5030e0fd81f105be205c24c849b227a04ca057cf83015d021605e8084815f00549fe80af018608741178ae702c6211408e8ab5021e2344110806915c908869c482bd0442482c082826f04ce1d2c1a7862b131e2ca45618b012bfa2c2a082c5470209087606180af002a4ff410a821d055e043c492422384f248ca10ece9706fa09b40c988c3155202ac2bd8003032b121c13891110c26405a001c285046a17241148309090e09c40348eb51f72000c7ea4163908a002434f82290b9e184411e8f8104de035e03382131116009406b40c3815e235405793fd0186154c8c591dd02c608540c980bd0ffa065401387d703af576c0b882ff23a5058e2a991dd1f4a22ec2bc83690d36462c0b191f6818702bc9fe81d7050a005411a82ef06fa0cbc39486d10e4e1c4c2438271018644443098f0f27263f5c9498eb704be46547dd8ee1054655fa061c1931d2e08d4177837d065e1ca4368869f0b6a08f448c80ab061215ec78680c300d2022475a40af8446087411c80af055f06e4468826d09460ee2057c22327fa08ac10e8239002a09b4318810f023a2ad401280fd055e0b440578204855f230c055862918c633144dd8cdb197a30bc0d895be84e3407469c8d5c83d307a414b426d821e047445e88c50ffa55e211cd17d0c5e08aa10ec2390c62087212bc2d106de46ba10ed17d043909560b09258843b088c11c8255038a4ff40048015043a0e5c136825705a209f41a695e92656062c8ca815284db0024103928f04af18a465a8cc516e230bc6698cbd058623a210ecf331f46095c0888027101647cc4618629196a318c66289bb19b632f495385130439095e023929484ab1a7c11486111f0209a443c88c500d2462ca884239a2fa08ae00a819e844745f40eb421d83624bf210bd1d323e251b44854215802a0ab2108c0ef228a0f4c45e41dd996a0f2c66941d7802a2b9a0e2c0ef093e148c4188933149d044e5da8b9f16be2e348d18b4c820b128429e4049976a2e34a428b96802b0054024800b003a0414107916b0c561f841938812820b0124005801d002a002410981050226071402e87210c46) (q (ReplayFast.packedGroup 6 0x436c8a2852308ce15f48be887682272d7c5a68357133206c45c681130d1a158490f87b124362dfc3b486290a16245c5b88787172d044604b8631022205cc0038a1303ce025c00a821505a218bc13e91d5235e057c0b4834f27a652145f1956b2a82430c145c0250b7a0a6c213421582e6001c04b821504ef26d409c91e129f60b4c3179508842b05cc0038a1326f2025c00a8be30d1a09dc1918a31042a0b0c1ab87b10dfa43ec0af862f150e16cc3c78495093a297c0828a7484ef05cc0038be3002a044450981e726f2025c3148b7b03ee31cc2868277047253f420f8c8a84ef11b473441f7932e21a2088c173000e025c0f3937902220b4400a800726e2284c31791af03ee55ac111d0c3251d07de8d7834f23aa057c13e8be3290a43d43db8629273e2dec4288c8a82230054003817326e2284c0f39379012e07dc088862916f621d41118323184231cc6eb8c8b28be1c6ca824223948628c452f8a750362040c2af95be8223001c04b817303ce284c9bc862916f6044443a8aa8822319f400a800726e22f8c1118323184209c464584a1022109c60b09100844715843468a43146208540d883570f62486c3b4850b122e1e1c53a41f7a6f24dc450981f705c2290c518952b02c229d410bc8750351079e00a81e7296d085652191a31461079e0038173002a18ac4fc832315ad05ce0ea80968223085c77a862f0cee19bc0f34097802a0dac04b8007002a09d204bc173037a500410a8173012e016c0de8007002a188c0cf8a891aba35d46838c4f013a155c10e923103ee0b0c0cc80fd01d60b8c0af81110e2e421c3869261067e2f3c6a44097837a2afc9078383012e09c43eb822327f109c608c8007002a374c30d8fa304e2121ca738f0f05c23e5a0b9c007002a05cc13ac62326b905ce10a8007002a3a5c0b98623033e2a246ae89e11aea341c979819303ee313ca2f87170e3a421c386875b244634bc35095051a92107c253919b01ee057c3304173802a0854003867d1d2e188c0cf8a89032607dc0b984a11dea2cec3c38473231e0eec29192c3052a3e8410b4173989e0b0c2a98d7513c235746a481610abe29f438b82e301fa477430d857b1f3a3db495d817284cb0d8450c869f1221095e5798103131d09560d793ba84733d5ca7e83ad081a4c62115d2170702428a110c09501c5073624f8fa9119103ee1a780fa83830e440e0886882cb57a4048886881630b448d7825723aa0db40b280b113cd05962dd81650222231404b9298830f05845cb407f839a517c0f7829d052e01fc13981872362450a0e6c7170e3a1c3437a9143030e09cc9ce40f79dea463c07b830e831708a49e083411161026604c935282cf1a9477a816709f904ce1d982ea81ff45041e084c8800f005400380af886a18ac41d4007800e489405740c3a88a0302057c01501fe02bc3188257055902be07f8007015e002409981cd0456034c2f680c30a4a24cc284826504ee2a5a069c2d10cb211f424285e1235d030e00a80af000e03fc09981cd045608e41688221077a0bb400480c30ca20a1411a862919a632d40ee928f04fa4754af485b304aa130c10392511f86062c16280d304ea3f2a11cc629044232b2115c00701fe07340578015033e088614381d38a9e0b4413e91af0bd20db42f084790832525422341cd826603fc1688007015e002400a81cd027214948eb84390bc215ac2348500839b0d4c0e6862b0be22c820e6d4b70c562c0459083b3092a4a9c98185b305a904ce07f800704524ea49e1836d026618444e08658826704cc0038645045504ce317821481ff001c0578015026607340e982210c7e18f42ea88210d8603fc06d87e300d20ef492880f50b3d08860e980070442049c1108311000d088600a80af000e04cc0e681d304420024185823884ab143c180423987660cac314930b196a334c5b88c2f092a143c2d99514844318a4656828710d1074e09981d3002a001c145819e83a707340e98015000e0024110852504de19e430e4221876615bc24a92a720ee188c3a98bb1189e24b46b741d3815e0054af041cd876a001c0998015039a192c0cf41cd802a02bc00395e107660e843118c4f194234bc6ba835720ee1a3440f4133842a18c40048015296e00540578007042a18bc1a981330303049c573412988fe04a2099c1330c562c02099c495254e18ac9818b21039a2b0a084c6112a85001e08488d5000d035e004869f081208a42e78611048a3e0406b4109800e02bc09981090302188c00a95e1222250ac09c80091ade2ec46ae8305189e35d42d986290a32074c161868b19ae0ab43d888170472125c1a78d4924de55ec3c841818c46060210ec1bd0cb9060600a80af000e04cc084942b26461a8409c903504520c0c28595e1278200245d88d5d060a313c6ba82ad033e058c4f080f7111e3bd43a98d49210e54120b1c22902724f0433687a50d423e04458810901de50ac0de865d06a20f544404133815e0054099862302c504ce00a80af0c46357400a95e1060a04ca0b1d1110c260c1410e400782c618c400340c38c522dc2053c62919a5001e00a80af02c60afc053831300120ecc0c085b30be2001c5cf8d610d1618a4662813510ea274ca1f810305aa12f2003c1630626005415f80a7030217c42d983b3001214643148221000e2d7c5b881351332) (ReplayFast.packedGroup 6 0x1da43bc85352a0a1c2c25391e70ab6504c1988b6a81cf079c00380b5271202a405f851f07ae07dc00a8ba9163a359c68088eb26461e6c23d87190eaa4ca4987853510d20a3c1d6806901cd07de05f851f07ae22743cc902f0d620d3c50b838883cf02a404d80be818747e45c940b5815202fc28f83d70156001c6b5889d0f3240bc09c942b01de4c8c14185d9074e079c11490351162395c2da834f016a47c42b680c283cf1e548b686752af642c48f241119afa0ca41938b588153044431780bf0a3e0f5c00393690d4e1e8c0fb81e701523d1c091931d1edd02a61eb851f0d4e1e8c00380a90842174c98e832c81534e2417f80a883cf0f5c28f93690d4e1e643af800703ce08120fbcec3017e0f5c28f93690d4e1e643af800703ee081678f8f471a1a4d843d6838118f6540c64241f7817e4da428f81e787ae001c9c4944d03c31a9c3cd876903ce34340f041e79a4e276c62489171a85077653f83271749044605580bf07ae147ca6c86a70f461de40038d6b1a46328c98e941319fa45f466540bf800e354c05f81f7000e2e9c05f832303ba001c58d81f319320444253942b188e05cc67f843d03ce0b0c58d81030c5a307ca2f8ccd075a1c743bc86e282e719f42a381728223001c6b68d25022202b467f41dd817e07740fbc007174e0c8c74b8c9883d701149e741dd800e02fc11a820d174e2c6c6a081f31ada0c8c2af8c99022233fc21e81dd2856311c0c781e7a89a27620c7c103031d07762bd85291f31067e8be8ccc831f4714a8240bf831e001c54080bf000e067c2858513087a47dc6928547042207aa0cfc007015635a46b68ec319fe07740568d25094e067c16891d705e22b9a0cfc0071ada0cdc9b98c990c3214d48f3855b24362b9c0d8819f13b107760038cff015635a40568d250c5e129c9c4853523ce4c8c2b8884f018107360b68ef4817f001c5d380bf031f02ac00386311ad104460038b1b22fa18b466640bf800e2a0405f80071a820444289843d1a4a03bc8ce8ae68223001c6b6855f015635a464c811113b22b9c2ab862f1aca4dcc04b8d250236067c16891d7069e486c35981af031e1ec20cfd09301de001c6b693730c3201241d3921b004e06bc03381150f25025ea818765012d04460038d6d0abe3264ac987770ee618bc3a3902f1aca4dcca8186b31a4a0d3ca128618817f02ac177837d065e1c9436d80071ada02fc289843d1552349205fc0071a8235a4a2689d92712311c0b081710abe2b9c138862f0a6a34948a2932319fe11ec434824328b63a140348395126902ae08880ab064e001c05f418f8eaa1da43794173839a07aa055c0ab0ca2063a055c0ab0b9904ee003809b02475234636411b93b2424c67f40ab8156194400381110c4e428445241118ca20ab2055ce97015502fe3138a9c815702ac00380bf045253ec11e834f0222001c21e8651055a0f5c86040bf8ca2001c077932328560a0c05f850b087a127c13740bf817e04463138b1c817f19448888475055a176489290790bd245b433a95d88157001c23a80ab0a26189c58e8b1b0ac202be1eb9078815b4c743da93c88157189c57d40978f6a1d1c3bb82e480930034011813b0246214a00ac9db1752040c6804007800e005400e8049001645ac21a820e802b012404b801522d6226c4904015815618bc0248097002a02b40cf40ab8092025c0038015214a047c33f90370c2e17f492882ed077a3fdc31481dc812f012401d867f015e02fc852916b0416080c04b88931e56478c8e6892126fe1d4204bc1110c5e012485280fd015e00ec00380150156025c08f811b0be6181464e8d5904563412055c049017e45ac10190a501fa00ec05782c9000e00548568f2b023e02ac089c5bb022502ae08d86292a1205cc055847319b632d4656822b198902ae2bd80ab0c2e3f0411f8fdc82e7324464089b318e63084631922308e61d4c3dc8c8a817f012405f8049215a0054057811103ce00ec0fb91e901fa18ac0b941f78c562b5c4c78b1316522c04579921d1585079e856803b212218bc3158ad7131e2c4c5948b0115860d5c0d8930b03531584289921a82e72b5c5898b29160208ac579411b94f6290c5458a5f045629b2088c04902220436164867f017e4294795810d023645ac254888912410446024803b015e005485280fd023e188c08841139d820812088cd7519423574683822b1a5d02be0098049802a02bc0248113000e044431e863f018212143404113800e012491281a90092044c088854f08fe23b42c886330b5e16ac292858082230054088836a82270054a5b8111800e044402481130c522dec31787ca82270054003827502234894024c007009206cc31785fc812f2a2c2f98d728093025c318811103ce001c04b8015022605cc168804905a2475cab5862f04fa4754aa090c302d20a2a024d1d5235e057c0b4834f009105ce003817303ee09dc04b41f7802a05cc0888b5f000e284c5a683570226079c9bc80970c522dc404e81f7171a2dfc115921f01fa06bc944411382e6001c50980150222025c0f3899902260b4410b82d123ae55ac3178222842f2d7c9bc8b8d04fa46bc9cf834f0f6e43d2089c01502e6001c9bc811114262d344cc8b5f03ce025c0898b7f042a085c5cb421586ae157ca8281612aad044e00a8173000e4de40888a130226))))) (q (q (q (ReplayFast.packedGroup 6 0x25c0c083d702765024056409780062f6401f4085800600fc0428007012e326405e863f0c7a21bc0e1863710420f7436187e3090a01a41de80f4817b001c04b8e0f000e000c692868d012e00fc042862f1aca0f2c7c1808b01f6079c6a0854511da04a417683bd1c5a0bca04bd225010b001c0018d25007e354c0428097015b18c47074097800618bc0018007007e34946b280071aa6021464c8513015a025c67f8ec31a8102160038e9708120e441c58d6d254e06bc1a781a88007000c0429225000e483401e80498c4a4e0a001c00700063544691920d1ad23a5c1eb94091ad5000e0018085009102be0038d5325da3a5c6aa408b824633fa024c007090e50a41c6852907ae022c34380490d4e1e6c3aa80af1d2e048ca2a9382815f3404a2a8cce81170ef468b8ce1283232c2024c89d0f361d540248cc128aa33ca024c47101e5000e0428007000601246a88d23199648346b4851308de3a5c9378687194635ac1a78ec88093021401f8003090e265c003944d030204ec23880af00923dd47074003800e02142438003241a060409d84710116383c32080af8302184c8888175079640241ef92372376405c2ae810a81171a342b0907b0079000e00380851d2e000c6a88d23199635a46518d6b08de14540574003810a0d8c01f80071d2e0df4042808b0d3e08a49eb8f8102da04142bd80bd1a1a000c1eb94090f51022e00386132726022c10380bf1d2e001c0c981092b81064e74b81050a8e064c76288c30782132a084d1110af634348188194817f144c39e409b9aa62e9c4ec8cff020648a2042c03f013648941438235010a02fc322803e817f001c0c080fb0f7a02fa07dd179036902fe0038e0f241a05d40c0803f03a6001c17780bf0246125407d40bf974e326467f8c47092a02fa042c03f010a026e003803f013604242ab809d04f204ec0c0851313724ff429481990d3e08a42f58f810b6e0c1a0ccc007030204ec289911106de0f2c0bacf1f1ac9042e04c8d408213155c04e8e97037a49bc10e829d246206641b081ff021605d205fc3cb0bee1a34a7083570f621ecc37e87470ec6549c8a184e1222a485204dc007013604ec0c0920d08ea45f429480bf00921904084404988ea144c356868d0ac22dd483d8048817f144c3099111017e40541e58253201906067b78d2482774bb46a940bf99f602fc64a41099aaa276c6938ba91936340423a9280817f27549408ba2813700fc74b809b000e02fc34f82291f020c241e681c700d2254205fc0bf1aa2348c67e80ad1ad502fe88894290a52184c7ed8653106e405204dc09b007d02f60038d6d1aaa291c69383d70d0e078204dce970326026c34f82291f02249204dc1ed017a1f5c157918b03ae009a01fc007017e0604088809b027200fc7368525030202fc1eb8007087207044108109037e055c09d80991e8e03f428e8692821303bc09c8525024e435402e409b830202fc0038111030202fc003809b021218b49c141c38c7e1752084c0bf000e06047b785170d0e00fc0e083d7021211fc78f86a70f321d7c401812316223d241d6855b20ae36749dc93b5119610640a881eb0fc6089413341c1830202fc0038f7d0c4e026a07dc6870a2e4cc43cc875f0f421dfc1eb83cb265e138407d85d68303489401f40bf817e00fc9128007271d04a691b83df07b60e8c29d40bf807e02fc0c082ac81af153446440bf807e02fc06b80071a4a0ab40e08cff0a1e1a441e581291ada18fc31e81c30baa03042ad809305da420a094c3cb0d2233fc28781e71a8204a457341e7892a158c26e90830ec20eb4176876929323672024c0070091035e01f8947017f001c01f82ad174e34944ec80bf19fe035c0e0cd6502122b9a06bc50f0206125425c87530ebe429c2ad8ae70b224ee205fc03f10062b9a055c71928bd02a62fc8a88813742845684049869e4ea430c403f800e02fc01f8f35007e02fc00392ed007e012405f83d7000e2e6ca268845139e3554054809b264633cc21e8103113a464c349879b08f634d43aa95d720f902a601f8007009202fc5cd88451aaa51344e783d701ae345c6a78517113a1e6c3cc87550ebe540c69a8ec323b633ca024c03f0156001c6a8403f817e001c05580491efa18c401f40499d2e00fe05f8007007e1ebc01f80bf000e044405f803f000e01242df832710bd0126054803f000e02fca1580490136030c28f81c101cf0f5c44e87a30ef21e6c3b487550d42001c0738b49132a54145c984a7022b43041a780f681cf0c9c517897b031e223c4c18a708187296c1938b78813f05cc5544049800e02ac05f81dd007f02a405f851f07ae02ac003803f1e8e22743cc902f013e0cdc06180490a962f7c4674049800e0cdc78f83d70a3e3d1c44e87a30ef21e6481780e700920b448eb834f2baa026664283251725012607780490131039e9c1870b0abe504a04cc557057a045404c40c3815202fc003803f01560f5c7a3809f066e147c4ff80a9000e02fc1eb851f1e8e04ec05d84a70156027c44e87a30ef2012429a81cd23ce10dc9c140bb9ea222743d187790176552406140bb864a040c05ac6931909027e05d8ba4807f02a405a809f0c2208a42e78245007e220204fc0b50382079c00380b5271202a405f80e7013e07bc3f6851f07ae22743cd87a30842580c2e187190eaa) (ReplayFast.packedGroup 6 0x3f9a05ac003046502c6607886d180902be12b8aa0815b02b40fa4083841a25fc54089f91422020c52940ad815a07cca678aa0815b2a040f98b1a815739d40c687f4813f000c4fe409b800648b204cd415156d025e001813c8117290c51883571515021681795d480ff000c3a4407980f2303c451887500fd02068ea867723e501fe55b862b180d01e63118c0680b702cc1b940498bb64942006c02301fd001e74d83e91d39000e006800700060024024880511a60ca44ab4049802600360068003000e219c469832512ad00360068819000500369128003000e219c4a68957001a3a5c001800712ae24e44a68079275617d402489030a3623ac3cd876912b224e445a801b0016007421a944d06b61f4442e9505125101260408aa8801b000c00389390bea247428a88eb0f361e643aa902f2792256402d80f90fa202048ed8902800700340868002801b000c856800305920024003800d0076012403f90a51e5603f404d80851d12025c1eb83290116326c05a8c6c812f3a2401d89d91a4a35040898d6d0c3257f4623407f8092000c01d800d0012001c04c80fd010a025c0038003001200ec024809901fa003404d807f0cfe18b481b8ccc810b2a041eb80848137001c04d809f012f0f5c04b409f9ada349464c8cff0456354a04dca3d14ce29dc541822b14b502668528002812f0ca464d8c7b127e31b2045c32925b102165338a8302422a0203fcad113ee0ca458d404992d2000a006c0130007001c0018049244a000c0038049289a000c003804903aa000c003800d009304449c7403f8abe425c847400d807e000c0038e97013201240b9807f012e50ac0d9843d000e000c25386a10c36022c01e89d90a92107c07b84731dea073457b834100420034aa08295174e040c6dd4049800e000c01f80991d2e012404240999e6a354a042c265000e025c21e8084812f1ebc6b64085800e01fc0458085174d022e0738b8e810b3504623818f13b101fe0618cfe80933a5c554803f8006001c01f81111e6a077474b87af19ba1584341907a807f000c0038d25271e3a5c6b6809b000e35a4312819e802b077c0f44003807e000c00a804900fe43a461483d90a12524c8eb80d3115d01fe00a8049007e000c91285251cda04e41d08933087205bc093831105224752024c08500920f5c00a8003007e001c03f92ed212609a409a851f01163c7c9c188eb08de0ebc3cd87a10f461d543a18779097e102c68980fd00c62bfa042c07f0092001c01f8015000609a478f8f5125da0f5c28f88eb0f361e8c3aa8779010a4e0c85a941316b2156c86d808b075e223a042c007002a01fc02483d7007e000c13492ed0a3e18c40dc8f47011621d405d407f807e08bc00a40498092001c6a9944d002a001c00180ef007e04d4666846f02ee046c28c82691e4a05943188e0f0c324dcc76494f70ab621fc6a04049802a001c6a989d9009232640d88ba7000600fc03f8ccd010a022c21e82ed017902160038ccd08de09a40b9914521b6148c0e28d410a0e156c49980fd023a227c2c7827d0eea508c623407f800e005401f800304d2354c64c81b1174e06e4318808b087a383c081804f10ea3502027c0ad23f1012601f8003000e3a5c1c8838b271206bc1a78c47174e276404f8cff020601fa00ac04f07ae01240018015000e3df42928139074203bc21c8f1f01ae1ef40458f470a3a4cbca169030809f000c00a8049007e149409c83a101de10e406b87bd007a074c05c826e8093489400ac015010a001c0248085000e000c0279093087a00541eb8e9724de0d3c04b90c11ad5025e21e90c12b81013e00a8085000e013c024c0491ef9013e00a808500ba07bc00383d700063a5ca15809f087a2c640278c4519fa275c161848f183d013e02e81ef2b725704312889d136e329c3cd81030155005600180ef233a021401f8007087a005404b8f7d25da11d4058800725da155c09c83d71e8e41e4116855b0abe013c4678098812f027474b942b012d005600180ef233a0214003843d07ae00fc00a8f7d25da022c7a88475015e383c0aa837101323c7c24b8685266a22ac3d181030ef255242c940af81164bb405d882320f1005600180ef233a001c042843d07ae00fc74b9323285600546a88ba51ad6311467e89d70206063c44e8d3f0f3624c438c875501820ce49944015800650ac74b80ef233a001c042843d07ae1a8400a8b9b015e33cc4e781030d061a4c4558d350926045200ac00707ae50ac09c80f31752340462489db002a03d432d86850972359c3a988b1031640d4386834f1dea43ec0b08d4281eb41ec455855b0926125c8e98d4281e70f5c44e87a30ef202fe23a8bba817b4bdc85a4085810a00f205cd5a113190216001803f017a0214058c7c511ce0dc4a0680b8810b021400180bd007e08b48eb9493044a02c41bb40bd800e021400180ef233a022c5d3920d13b2040c64c8d5313b206c421e84750b264b943ba815f0eaa12e484784931dea3502056d095211d021601e8007007e3a5c0018d53174e35b48be9323285610f4042809d012f06f410e81631086129c0b34085988e33fc4ec818f1a8224c423980c1012a0f3498a88908007000c05e808507ae001c04b8181017e02b49c18517113a1e6c3aa94551f06048a05fc003007e02f41438821061502f604280070006)) (q (ReplayFast.packedGroup 6 0xec16d813703724daa036c523001619f400181150166127c07f40158c82000c08a867d016601b448086990076127c2918831002a03a416d406d8b6a16f429188d900da2f5a005c00f00164674001803b03d218c40f6803c83d345f476181e9086a15d40fa808d002107d633e8003022a07d4059c03b016507d621a917d1d8607a40fa8026822b04549fe8862822b45f484985230cfa1a6424f928f03be04542a38ee30b72437208ac0030d32191c597912710520454040401180224b6c46c41f58a46008c00d88d8830f061c5a641f3a21e0a720f4c02503d107b603080e6826f04dc99580271016020403641e98b7a09ec0f441eb804e1fdc7e741e9ab8618820f3ca4312fe06c453d40eda9761a5469940e981d22f5c07641e183c20ff41fa8eb483c33ff42018ea68037006c79941dd9672040c4d041d7834e186a0eac24d0221074e1748153059e461a0e6cab110da2ada0e2c6230387000c603401b8042006c82d911c801b47dc3df800d02dd04ce287813282ab05540018a41144a0c7c54441c180062642065c3230195049e0018126837316d413641b5886a21d20d9cf83109106a600186f0816f02dc43441a380060c320cfc0031439066e00192d08333000c774411d80064d8a085c0e10239027e085809e832b000c1bd4193800650e20c6c13b1761062e001914a805f00bc9594189800653d20c0c00329e105560098155151105d642387b10b8247ba082c109020905ce0b48b9f000621b45cd41358eaa1da409a416980064c02090c6231735037e001886d2601036e1af948481671cb43e9408380060c64607405f994204e416e800901962a2202ed15320cd016e02d8c3f0006017202dc009145a004c001805a80bb2d1c18d8bbc80b7307418e8bbc803319041ae80832b2a1514456801900ba19c434d8eeb2476016a02ec35d010656542a288ad0032117c02f85690d7e048406080df00060dcc9c584ee80b7054c06f87bc803300ec02d8083031215142b486311fb20064293958110e60174309911105da135a02dc5452372016a051ce3f07ce38d202dc56900be016c0b480032259016e2b486bf00be4df4051800300b5028e2a285690a7e020caca845f0c62107c917408383920d743de405f839619042b490e9014602ccaca84851256036c06f805f1176004c888861317a208c4106805d03fa020a051c0a300be1eea051c1cb08be565202fc569014615140b990e900be14ec21185450ad2028c0b990e900be14ec1ae86ab0cce1afc09088a7105e187c871959482e715148db8eea82d73c8c1e340fb86322e5a057c0af167d032e18e8078811f01d422a811a80f701ec04740ab8d5619b41a3408f8a92107c18a92b9256a18c431080fb0cea18d4434847b0a76023c055407b883e152435585490cd614ec03d80cb1ce901ee33585490a7601ec065c483121501ee33594d50cfa19fc8cd816b19d205cc87283430a9201ec328852b08524a3422380d9011e1964834862f0502009c1c98617046a05d40c0818b019636dc1f68db4831736446c38d891b1e363403a845100b2046a0c0c6cb0da61cec36284131c2e086471241759afe172c6f14173886a214203cc003180e000c59f862b156e01e40b98bc3059647a4089c1130d3905ce00980030aca000c01d8bd500f22694609867f114625745f58173206e30020b9c003042a058a03cc003022e484c8f482cf02e601e43844173800615920b3c11729f206fc2a890fd2305059660380030c56188c55b82bb181d058e03c8bfa82ab000c4b3413b974a03e607c813980064b7209ac497033504a624991d2822b1c4408a412780c2288a091c00317ca048c0048b77063633da091c12300062f92091ca59024e048c0098c6a824f0c645bb412380062f9418b831d16ee002452c41218ad20adc35f411d8b3a543208dc21903461c3a08ac50709fd044614686cc821b36ec355410b800621b45d040f9800621b207ac00326a2002418640a7814e000c3a480f500122a1a07ac0a701ea327205cc0030911029e07c863312be02e40538c4b0716201c13e90d7053104268d7827d0bd20d141a5410584fa0efc83293cb049e3aaa07dc16b0751029ea2689df244a03ec68280a71a8a05840018c0d1ab23afc6b9803b08362eb207dc0a71a8a000c6068f831ab23afc6b9917d19a618c43128d6e814f02e46b2895f01f221d405340f99aca188c6b740f792f2564207ac0030e5502e61b48d6480fb000c511401f803e002443d93b50b5a01f4ae48b16800f24dc05c800680fb01f41de83fa80fb0ef430b85db0401007e2d38551276a007c02e85ad0b2201ec005807d086a44aa079c00326a103be0019394803f4ed42d6801f11ee164200fc629003d02be4d2810317d5007e5d3887b003e07bc2d385450aa24ed417689d91a8233fc24b8103097a1d7438f82e300060b04603401fa76a21ec1de85a70aa216b4176801f01ea3e540778e7f232a052c14e9071015e3c0a00fc65905da0ef407982010df6007c2c840f39f9a3e4c8ca814b053a3b6c0798f0081eb4ed443d85a70aa20bb41de85ad07d203bc7e58e7f1f2246540a5829d1db23bfc079c28d05c22a82077c6590df6007c2c885ac81cf000c97340d7800609fc5c6944f17e5034e22e80c08187491c0128f86817b000c98640bb91821fba05cc40307e2) (q (ReplayFast.packedGroup 6 0x44c073411d8c5232f208dc05d1501044e089843505cd044e912800310da00ec0f1800310da00eca59811b00060474436803b0cb2044c0c0831b02450476001864110da300c08e86a70f461de42368bba8247189c0e6411d8c62444208dc6410c26000c8d287cf0d8d045e28f851919dd0456079800900ba28d2089c861153a189c09d41058a3e048a020c041023500be020802e8203010486340ff80821b72000c041000103ee020847681f3010436040e980821b7a06fc0410db1032e02090c8817711ac35e857e80eb01740018a2680bb01d415a805c80eb01d402e82350006138c0f240a180fe4994101882480ff082c92a405d814208d403f809b00fe032c02e82f9047e091c01d80bb164a09740a08f288177032c02e82f5047e091c7e4407f8196017417c823f048e3ca43ff825c80bb0174031825c80bb08d406f809b0076037c03f8e8d01960c84001805d028247a41ba8de51f59017601d80df00fe3a340658235000602ec1ba94d100b9037e427807f046a3a348a9824a80ff01fc06583210c1901fe03a801300fd03766b689d91aa63afc62340b386be0b1c34784950ac243d4286817480ff032c190831d193201d411a807f023e02cc06e8eb92522001ca52883081bb00ec0658321063a324484880031bca32944718235033e1e2c2b090f50f6a1de49fa8c6312ba182a059c003094901fe03a80cb06420c7433f807f193240dc2cf407f816601d40658321063a326463983b3007632940019441192203746f280f700fe238c43a859e81bb0b2c8f49467022502ce0658321063a04ba03ac0cb01660c8418e807516bd032e0658235000602cc04f8b3e8197032c11a800305ba01e406e80df022e53e490981bf0aa20b3c1668efb032e43f4835924303a6076206fc013024d037616e80790026519c09340cb846a02cc03c80cb0026027a065c235032601f400d807881670b7411a819300eb01d4050c23503ad01d611a809f00ea0aec2c48235013e000c18c816480eb08d404f807501420c6435c40a1846a027c0e2407f81660c84050801300fd02ce00180a117f60c9c0098b348143000c0508bcb0652032a050c321063a322a036c36500da1904082409180060c9c18d8a1e81070c6c5fb407f800603ec5fd4075831a020c0aa4073802201c61d980f280df1a3c878406dabd201ae04887bc80a304d411c8775237d0106001806b00a201041928329108200243f4406b80820c7c028c0510026000c020886d112a0c6c43240518082000c028887d10960c8400487f080a30104001831b10f90106035804111c20144438800901962032028c041062e2382021c003204d010602080511f062434036873300de22e40d9804280df01c403990f3067901b603687d900a201c403a806f0dea1db40c291a110e23a24497406da1d20146038807500de01b4497807f121a46843b786f700a222e4050803b06ca02cc43840a180da250c02888b900ea01c4497807f121a46843b687b512d60284491942b114256441a780dd10e2519c958931123d1037603a807100da250c497807f121a46843b687b512d6014445c80a1124650ac4509591069e1dbc37b806f0167061493787d88143250c03680a100ea01c4497807f121a46843b587470eae143483a931307c21372028c07500e201b4497807f121a46843b78735258a0142050c07500e201b44a1892f00fe24348d0876f0e6a156c2ae855f124625aca25803b11724b14438407f80da24bc038807500de2334438807f12d64ff43ec80a103061d9c377849d210e1c344918531258a1a642ad9417117102864a1806d125e01fc4b593fd0cfa01c403a8073035e028429990250a62124c491855b0b0e148c34c81e928961afc0b88f651ea5028603f896b119a21c43b78735258a3b1c45c407f80da250c497807100ea471c2af876d0f6a000c450868f0d5d01b64aa862b1072188c4b281b50c5223d2035c0031141014600988708083010441c404391ea18a44aa40418c56255200dc01b0076037c001886d0076018402093fd01e5010628f803b000621b431483b30082066406b93cd03164a0c3ad87a3274601fc31b862301f1006e301800310da010c0ca801b01e6037c28d8623027201843158629113a06643cd85570eaa1f7c332818b218221d403d8aba8087006c001886d0012068c28e800300c253e40f7801b10da00240d181950c060ecc44e879b0efa1d5408040418c062eba00dc00310da018400d80090f8604948d48051264201ac31481a88037000c030909310da065406f80d72812000c43685ef0bfe01fc3178138801718a40cc4007800e047c00a400780161f1c24f8523020e20c4003815d008203fc1cc90eb09fe19cc174801581de18a4008c0e7023a2e9a003c7c727fa001c06e81ce800f1f1c9fe895308c242ac4188fa31f7a041c291801b00160054001849f06f205bc2be801101fe0e6427f867305d248140778629177e001a00ad3fd232a148c00a800300164ff48ca81910142010c08f80ef00da0f1c1cc839f29a2401c291815b0a7219f400380b309f647cc0b540b3893e1eac5288673069218a45df406d8336148c73d896d02d21fd40c5855f08de07848094015a4ea20c2005d3fd0cfa127c34c8015022a190412881b90016000c059852300da03a409b41b983be16f410441378166) (ReplayFast.packedGroup 6 0xffc32b8e4e807319f41de947b007238ca01ac02300aa013401a80731c96030c71e867d0a520f9c23f83bd1c65030e22d862f07b901ce01a802300aa0fc471e929b07fa38ca01ac02300aa030c01a807307e23722039d29b07fa371a01ac0c300460154026867d006a373c039852907ce11fc1de8dc68187008c02a804d035a00d426984db000601cc70d8e3b000a030c70140738cfa14a423686a90cfa19fc335847f08fa48942d283bd034603bc07980111c5a384c6ef92df07ba41841c286030c6e14ec7c4403580aa19fc00180d71386086a011c6a90cce19f433f866b1b2a008c6bd80351b26140c26994290b52072c06b403580aa00d4026867d0a5211fc2d283bd1b1600e61c881a2806b008c6ca8055250a149422d84cf1af606b433e867f25ae00e46bf814d0f4e35e421481310dce1bb436a90cd006a362c03980e100ba0e2c0e980c11b0a0acc8b38d82806b361c33e824907324c546bb80351b0100e66c3867d0cfe06bc1c2839102a6045400883b3026a362a011cd9500aa1aa433f80391b26008c26780291af21fac09f8d7f0b52161c0b4402380aa000c6ca802322aa35e2011c0391b26000c07e802929da134401190431b1900e600186a90cfa19fc0a181471af20e440728011007248ec0cb80cb80c2375a01cc67f002219f407980e51af21aa4292801b0766375c6c580390339015606f80550196133c09b8d7b1b2600dc0a18d78826f013432c8055019604dc26780df02ba39140a180371b6d0576026865900aa032c09b84cf01be199c33583ed07f205748348a51006e36d20aece3109e203a209bcdcd250a41a41fc8dc68197015406f804d0cb21aa433e8049019635ec6c98fb10a51032e354867d133e14a42d581471b9a0fb46e44055809a04dc32c80550092032c07480df0cfa19fc0ae8d951b2605ac6c6415d8cb20124308867d0cfe05741f68e451c8e05ae29484db244a035a0aec0030d5219f471e8e3b1c2a06b429480050b5607246ff82b5046634dc012949481d338b471783ed1b15032e026865900aa012433e867f075a0804294922500e501560ae80cb00aa06b472383f91b29032e70c83f91b0d015633e86a9009a04dc32c861102564a149009069088e057417681230df60e4c01284cf046a0154328816b1b2236546c780d50856032c14f82a3016a360a065c453019603a407d8737081e18ac2af8cce82d70fe47238e4108ae05540008e0082bb013409b865902564a1437d802520d2133c3088e2f1b16384c7198453035a00046fe8155856a02d209bc04d034e196206fc6a90cce19f4335850b0b4e037c09585032851037e06f813681ab033c06a8d86826f1aa428585a7009a19f46c88155026e36da0aac6a90a16169c32c86670cfa19aca14803320d2294206fc6a90a16169c2018d951af6037c09e87eb1af104f633e81378052133ca1440df8b0a05aa044ce451b9e392c22981ad01bd01360aa813704ce19f404481831b1644741de815d1b221aa433f9315009a00941cc839b0f3e3634225925f07d233a46c98d79000600dc2678529027a06146bd84db1b29060e0ae80891b220f841fb8d8d0556365a044c15d039a022471783e7030638e41558e488113057409b81cd1c02033c0aa82350d5219f433f83bd223a076471c83f31c92184c2e481d7262a0134012839b0f3e112c92f8293168238346db82a70e0602220ecc67d026e05541cc931504cd073609b83f907da10140e68e051bfa41a46ff41cd87da07340aa823502ba075c24586130b9207642ed918883b31aa433e867f077a447498a804d278a00941cd879f0896497c14995bd1c1636d415387030dd1075e0aa813704cd07360ae8e191b0e0fe41f684051c2638548348e1e82ab01740aa81cd254a186c70f41cd80ba05540ae81cd03ae0764952861b1c91076630d848a83af01740aa815d03ad073609b81b302aa05740e681d79b22195430d8d96839b04dc0d9815502ba4a940ec861b1c9207341fc82491c6906ce0d981d71b0209046f441d7849a08da0d9cd871bd608ec6fc41378cfe075c0ef86150bf649740d98df7052e04da0d9c67f03b606ca0efc1df03ae089a0efc00303ae39920ecc15d0c36087a0ebc5e703ae05742ee821e83af075c0ae83f3080a179c71c41d782ba36441f585e71b19074e07087e6839b37dc33f829d026d06e61598d828333179c7f79246821b38547118de10f2e368a025c45b0d5206648a792ef099e012c014810c818b03340628d9e83673944106415d8cfe06cc0e68d8b02ba116c0dc8139002218041558e3482bb19fc0518e2d07e238c484e839102b90736354867d0cfe0ef43ef821b02b90716026867d0cfe08341c79197078a110c0f941b9a44a34c20d9c3ad0d52117c0d981b52b1a086a0dac67d0cfe01ca0d9c1a3244a12320d1c67d0cfe004407983b701dd028e03181930145066620383fd1c69064e0c98e771b19064e1f283f31b1506466d58da307e635da0c2c59b2a5d060e1ff83f71b2102b60568df2830318e4290417585ee2f520b8c2f728dd05ae33f816882cb19fca45415d802204ee3118138826f027c05641358096407a097c67d07f20fb4716803707361c1c6da40518abe0142093c55f092e211a092c2d71e9901aeaf4807700d5041628e8104824718c40918623022600ec09c41238076)))) (q (q (ReplayFast.packedGroup 6 0x740a883910022006c0da8149000611a400281991bfa384c6ef8dc7070a0be45ea401d80060004333867d0cfe19ac0118069003a50a40c4838b0722270c3ee81450a050076000802300d2000c33f801d003600444e1802e803b386c000802300d2019c001802b00ee00bc016801d02ca0a3c6f9402f80020e2c10d83910fba052c0a2885b1c9636e46e78469006e136c71d402d8002008c033867d0cfe06d40088e310c460ef41e18249027202742218e3b2b7a19646dc8789006e0f2c053402b9c360004011806900ce19a4333867d0cfe369c064802b053a414412f8e4d1c06015c151802d036a004471885f1203e17ac053402d886a0a1470d8001004601a402e837d0716086c1c882b90fba0514044870e8057386c00180010cfe00746f9828d154205941708391029636e200ec0010cfa19fc828879f042639341e1801d1c620fdc0da821b1c89008e02e80010cfa19fc8358ce3013e0a74a9a80ac800b000433e92fe800300140268001005e00c2000c02d0002008c1f883fd08060134015847f1c7100c601680010046142c002804d006616740ad402d8002008c1f8850b000a0134333867d0cd650a40168505006200ce32c9069006500c600080230a1600141f8802d02b2000401184070cce142c33e94290cd600141f8802d0a0a012c22e8105009a19fc02e818902b654d40de95bd259100b609e867d285219fc27c80351b69008e000804d0cfa19fc01680231af600c423f813d1af200d63f581888063008c6bd8001000a013433e83bd1b160f8c6c6802f8c5e4522011c023005b000402686591b220fa41fa8d8d20d2362a011c12b0002142c0ad8003000a1aa433e867f0b3a042ca14818928761f7c370838b05f206e2000c04d0002364c0178d8d0046362c0c983e11b2e195c6c840238002364c002867d223a008c6bd84ed012d008e33e83bd0002364c0178d8d00b2361c0118031006a110c0238bf51b220f0c06a802d00720a8c1508d830086361201ccd8f08a219a401c8621000a11ac214804d0ca24b1c158807b0fc618c48758d7f0b06068407d4039800a0f344858296805b19f402383c3077a00b411a86a90fbe4474002867f0f3e098404a809d0526360c3ee8b411b0a362417e8d78806b00c40008023005a08d46bb867d077a10a46c3804d0ca21aa432b844b07364c546c090e70542187c6c24031800219f435483bd0fbe364c0178d8d00b2361c002804d0ca219646cb843b0886120c6c78d770fba11540648d89035603fa016c5fd0c2e365a011c62f00990006002867d0002119c016802f1c3638c41de8249073241242148da7262a008c0888df2805f001402684e9006a16640248658805b00041fc803107fe0014026802d08fe00bc01ac67d09d214a2018c005009a19648298e44805b19f4176812307fe0014000804d005a00be32b8e4c805b119c2748f7a8003013433e8001077a028c01583f907ce00b2015c67d077a00aa000c00100560f9c02680a307f200b632b8e388057028c026865701d10006214867d0cfe00ac71d8e150002110c6d1802d0d9a0a1414688971bdd00b670a8235049a07146f740019c2a033433e86a90fbe001402686591c7200b429484cf09da3724017844b1c6e011c22883c3004a00c46ff82411ec2000471181a10fba03646f04031856a177405a402f8cfa14a4267812f1c7100b670a867d0d521f7c002859b1bc200b471b839b17ea1c1c98a80e31b4636d412c87dd02fe0934086402d8b0638e40268e15019a19f42148651081a114482c94950e9e0e4c043402b8cfa1aa43ef8053000a01341f683f3006200ac23f859b005a5254720839308aa00d40178df0806b00946f18e19000a0134328867f071e258c11a822100821f74713402f9c3210a486c8f62805b378c70c80050cfa0e6c5fa8707262a36940718db71be21f740bf900f1c4d00ae33e83ed07e600c421480050a5213b40158e191b9a00b4720839b17ea4c546d281d51be100b61f6804d0cb219f488e86a90fbe001420684550896011c1e18025005a386406784cf0cda185c0aa82351c02524c7b080011c4e068489387dd038e378a016c00508d60134354866b0c6e18ec2be80c100f6024ca69402b8cfa1aa43ef83ed07e600c4002852909da0134241843b088603140168e1f0322374472187dd0056115471582a5035600bc0808df7046a0712018ce451c9a00b632b804c8047096c12681b30bbe37da002c00500aa000c8e8821b0cfe19f40798055004600140188035077a00b40a3813f005338c46d9850f005100b67098e330d5219f433f8ddf034a0e140168db3028616a40c48e30805b19fc008805d000619f4016910d02ee032a01ac055000a013400191d108f6120c05b4031836a000c8e8821a800b008c02a804d0ca2199c3358035099e140c942845b00720014018805d25ae06d41be838b0722071c0e9814d01820a7c15980651b8637e46d88e07035a04c437584d880cb03340324005809a015401186670cd600d428192850072116c03980051c2501ce33e8073077900160018dc7035a00140cc8dfc80e7013402a8483006a199c3358503250a149496b845b0d5219f433f904b07324c5421d86370e0e12ac29d81530136027c0de882b00e900e622d867d1c3a017401c842900e638cc1248399262a36a40888df480e7) (ReplayFast.packedGroup 6 0xe406e800f005600ba01fc72f1e8500be0088003180e00e400680dd001e00fc21e84a7188e35b41af868f1aa600cc64c8ccd08de3b24573855b005d00fe267800d020e4f8c41f841f10ed00e60068c47002235b4603835f0d1e354c01a82c30062424c0078cff024e564424b85b10f621bf43b49143111a09cc2068620806b00e45d3400d801a255c020807b007d003601c8033193248945d3803513b2003c0218033193200446b68d53001a33fc0818391035e10f40274035802200a400b80348087011c4ec8043002235b4692868d006632641568ae700f60e2c016917d001e346c1a78d5303025214aff81792435011e01b80439a4a00cc64c8043244a003c0088d6d1aa612749e491010f62057c3b480c70101010e008800111060102008c0110c620ab4021863112ae01b2021c043244a354a021c631008600ac01e404380762e9c62382c30c62003c02189d902c200f48be8cff0e6243cc19d40438c62005c01e4041806632640188ae704fa168a01fc2ad10a200f201acd6d1aa600d46668031001e4ff4a2e8cfe8073002408d4037802e2b9a01ac5830ab615847b391c91a4900366b68f671552301c34780351da6003201ad09312ae2b9c011919c801b35b47b38d53001e255c26793fd0006301c06e803527c6003416b919c806b3334003846f2152163a019c37d002301f400480108003000417940318002481a015c001211900a6000916480430004826401b80021aaa00cc549001d002e014800b0e82002400d80610e2a059a005c02b003200a4010803101fa048c301806101ea0654192831f0a3a002c349800f0862264a018c01b00c206fc0189231001500c618f832509690066014801b00c200c4ab18029003600c400c860300c2008408a851d076606540df8629113a1e6c3aa8033086243048fa80a50c56125455d9347097500ce0778009035100c601486030042003c0158123022a1474332875b0f4622740ca402b896200a601080e7001201f2010c02910da00ac4d38020805700844368013244a5134014802b0a3e4baa015c11310da4f74436811306362ff45ee846f0056156c2b0855f17de003c253802f8b460e2c42787e7233e11942a1402b8c4a41e47fc80bc80534894010886d022600a408293dd00563fe4208402b80260084912944d00520414089886d00560c6c60480b117ce0774341860908ea41ec01f88ab0ab604a4007402b90da4baa014c86d244a0084975886d0026147c01486831d86003c2af907b017a0e447fc94ae8053044c43693dd0043004c014922510da2e9459c868900424cc43d18779017e0482014c01310da219c46a40218a3e48940b9400584fa00141a3400f801e000c014802110da2fda010c0210012000c43694b0804301740488013140d003e6a0811d000240fc0074017800240fa007c02b0051003682d8021001e005c266800d03d500a6014818a8057000c015402d800240da015c02b005a00bc4e68bfb1a8233bc1608103244a34ec3158b0b022e0ecc4478c1f0eba07bc1c886f704aa0a72017c02f005500b6015802d005f0184041402d9a8245f408e402b80522e5c0308b92805300ac00480288057004c001800900ba5272014c05d14e9008e2de8021050204948f8816e803b004c001803b059646b4002c2b70d45000600080630d5219f433f8003000a48940da801101e60074091851d032a180c030889d206206fc3d0855b0e8655842d5401d800219fc0029225013601a4033867d01e606d400186a90cce19ac00e8029037e00ac0a781410b5e16a43ee8023203e141406b80d30a1e0ad4487402b800a00a40df867f0cfa4894079801d0002026c03481b50d523bec0158149005a16ac22f8bed10b6008a016c001005605240028029037e3bec33f867d244a03cc00e809b00d206d433485990fba008c1de8bf5120d00ae0028029037e1aa40cb867f0cfa4894079801d0002026c03480030b52055c3ee923b01e2242c2b380ab217d00a6002867f0cfa4894079801d0002026c03480670006199c3358029223a407c5a0802b02a2051428280d70a1e36e471d8dcf015e136c17b8e4b0fba38a2015c67d000219fc0029225013603cc00e806900061aa40158dd7015e05f401785a90fba00b4708402f8cfe19f4002922501e60c5c00881b50a16149406b90750ea640bc9a18bb502661904053402b8cfa000433f8005244a026c033802907860e4c88e8b41203e00ac00180f3002206d42c18db11b5e36d4068838500b22f545af89b3058200bc28585250292307c06b8dad03f607c409681b70dfe03e2017c67f000a48940088e6f027500a6002867f0cfa4894079801d0002026c03481b50d52384c0148ddf070a375c6d9814f028216a43ee8022805300a4000402b800219fc33e80f3036a0ef48ca8da10056377c014c151029600a2015ce13000219fc04d80670cfa0e146eb89b31b6605ec9718dd4803b19f496792691f7a1f6a002c66925a619f400e85290002052400292850ab619fc0a88391002205a431181390036026c0348067036a142c00187dd1042066c01183c3073600bc7088dc31bb60e040158bd4805f19fc09c809b00ba000c0168bd511ba00ac6e48dc51b96023c6de402d86fe0e146ee402b8002074417b82fb04c653aa011c0031c26377c6e38e21070a05d2002c67f0002)) (q (ReplayFast.packedGroup 6 0x18404a80430126158c1d54013802645f4003400b80f6008a003c00b00ba001c005801381822f6401e400b8032011c017801300422f6400583330076000c05f802d001a05a40798189002e0ecc00e888f031e3b7c3a980d501ae40bc1548030803300bc009802117b2002c199803b000602fc016800d05ba002402e807900fe010404880d3011202841d9801b004a03dc00c806f004d00be009802117b200ec06f4021805a002c009803b001a18ac043807d15d6020c1d9801b0c5e029c2d9868b0042006401794b5102e012c2498031001e156c0af80030666026402c803f27f500be16380a280431a2c24b855f2506205ca2d8753066a021200dc40d2632032a005c02d00760034315801b010e01f4575806901060ecc005804b092a41d42b08753000640bc3af805902e243d200dc0030076004c5ec80010036005c029401b8076004c5ec800100c6016c28c8065001a0ecc03680bf01ee02c402680332431004e00680710072030c1d98045002600b402380350036019c01080030136015c1608899183d006e038800d01860114016803500ee004c0238039076600ec03a805f0136014404e80cb003611b402a807700ea0d7c347802f00663b2202fc2c3111e307c3a9800303de1c3402b90b904e60a5a01dc071007618c409c863101920b9a026c001016e01b434680b100c6016c06280d10362486c02690a3017e5184023402f8196006403a80bd00ee02cc03391f3077e19d405d802e80ab000c02b404580e2017a013c06b001e02ac013403580ee146401c402382da003a00fc0950162000c06d401b8032112a000c01b00020084a108869003e57a200dc0032bd2006ca68802104fa2154006928f1d56011401185e90fee009c8ea80eb23d20a2200dc02104fa0efc1a3834b05b23dfc05a801a803f09f41a382d906960efc0468f7f01721fda005c0970016030401a8005003e0364063401f800a01cc061801f003600640028035000601542228497058218c425c875d07161c7c1a782e3001a07e42e2807d01ee020a00fc003003e015606c8058803f00d416e801f001900d60238035001201740544035808e00d4060401f8c5602040234005a2fa00f400280c0803b007c02a4007800e00740774081862e0202051c00300b1025e00b8021018101ce06c808680d702b405c800e804301ac0148021012e006a010c021002e09f41a580010079008601080170079014628c80508043057c0398bd9002e001c05180a500420d6487f80ae80e7003400b8072815f4ff405740df80ba023c004819a80df057c03740dd806e01ec263400f8a82003a065c41f001d02e6212800e816b14dc00740ad895a003a055c4af001d025e2a5800e80f7151c0074047816a037402380b9005a025c3188061015605cc056800301264b343d886fd01960254493807a8197000408440ab808600343148017015501ee065807a81bb2f64023c04701b318ac006407b80f6025205cc00d0c5202aa03dc06f00f502d6038818c815b156c2af8561001e4eb405a407b8006024a038c6230019013608190a28043000c056401f862e070200ec0090099005631580118022011a005c02d0181001e314800c800b2f64003400180060004318917d17b25344af493fd274e4a3a000c00500022f6400a400597b200ec16580030009000613e801d002e003403d800f00022f6431780a70be216cc038801f251e07bc2e387810eb651d40059576803f2f64079400b801605ca000c029056e0004016801f17b209f414c919500420b442604021869a49ac9958152803f2f6400f800304d60dd200fc01f17b200840e780d92bd1008615b8435037600845ec80b91021008621a8820803f006c01085970b42007a039c62900e5036e18b80648017002c8e5401180160042006c00b00190356005816281a7002ca9a40d1801654ca067c00b01d9033600581e68197002c0c3405f8016017a03cc00b00f102660058098814f002c053408b8016022a054c00b015103260058858818f002c12b40c580161f0201ec00b0079030e00582ac8183002c57340bf8016379205ec00b1a5d02de0058c38816b002c5c640b180163082057c00b195902b60058be08157002c5b840a58016318a051c00b1989027e005897e8137002c4f0409780162d7a04ac00b1699024e0058b3e8123002c53d408f80162a2a044c00b101d021e0058af28107002c589408180162b5a03ec00b165101de0058d5c80eb002c6ba40738016336a036c00b18a501a60058ac280cf002c627406580162f0a031c00b186901860058bb480b3002c55b40578016303a02ac00b1365014e00589a8809f002c518404d8016294a025c00b160101260058a6c808f002c550404380162662020c00b14bd00e60058d06806f1284007403580f61242019c55b00634eb4007400b8006002a017c53b001d00ae31480ee8023000c9f4400d801a00cc9128c98801b00440068c471ada00ac692802f001e00c413889d88063354c0158d25005e003c018803527fa33fa01ac00d188e00d40088d6d0a1a063c01b89d8806300bc0078d53002235b40158d250ac2003462380331932000c60380db294e03740af87b5037a483c4a5877919fe06042168ccc805f00ac6928d53006a003462380111ada00c44ec8ec319fe3b7c1af81c2805700440068003180e) (q (ReplayFast.packedGroup 3 0x1a001c0070002004c08c80970076000c05f80050aaa003416e80290336035c00c816921ea1ec437e862921f603bc0af862b0c0e0042000c03b00120034009800b0032000400a400b800e0014009803b0012035c0cd8003066602fc00580172bfa0072005c003002600ec19980bf0012066c006800f000e00dc009959d021e002c01d8009001a032c015400f800e001400980d702d243d43d886fd0c52011c07790fb02be003a004c007000a000c067801300ba0024848811f033e023c027808b003600dc06e95a50a16033479e80908037001c00280492bfa027a007c007006e154c065800e8033004c00f4017893a) (ReplayFast.packedGroup 0 0x400180471d5a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35269 : (runProg 6 (evenMask 217) (s35269,get4 s35269 0) p35269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h54 h64 h76 h79 h88 h94 h100 h114 h117 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35269 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,Z7812,(R u1 Z5 1)⟩,⟨Z892,Z5077,Z892,Z892⟩,⟨(R u36 Z1835 36),(R Z5492 u124 124),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2678 36),Z6430,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z261,Z4326,Z261,Z261⟩,⟨(R u117 Z1067 117),(R (R Z5181 u114 114) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2071,(R Z5623 u124 124),Z2071,Z2071⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨Z458,(R Z4566 u114 114),Z458,Z458⟩,⟨Z1378,(R Z5283 u124 124),Z1378,Z1378⟩,⟨Z2237,(R Z5778 u114 114),Z2237,Z2237⟩,⟨Z3489,Z7147,Z3489,Z3489⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4921,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u28 Z1612 28),Z5381,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2453 u79 79),Z5974,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3782,Z7481,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4214,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z945,Z5095,Z945,Z945⟩,⟨(R u117 Z1909 117),(R Z5519 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6570,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z295,(R Z4363 u124 124),Z295,Z295⟩,⟨(R u7 Z1132 7),(R Z5206 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2115 121),(R Z5650 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3060 121),Z6856,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z483,(R Z4614 u124 124),Z483,Z483⟩,⟨(R u28 Z1403 28),(R Z5305 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2269,(R Z5802 u114 114),Z2269,Z2269⟩,⟨Z3575,Z7223,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R Z4960 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5402,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,Z6070,Z2493,Z2493⟩,⟨Z3862,(R Z7584 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4255,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,Z5124,Z976,Z976⟩,⟨Z1961,Z5571,Z1961,Z1961⟩,⟨(R u119 (R u117 Z2862 117) 119),Z6654,(R u119 (R u117 Z2862 117) 119),(R u119 (R u117 Z2862 117) 119)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4430,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1239 57),Z5232,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2175,(R Z5732 u114 114),Z2175,Z2175⟩,⟨Z3323,Z6917,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z574 76),(R Z4666 u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1485,Z5326,Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R (R Z5826 u114 114) u124 124),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3654,Z7285,Z3654,Z3654⟩⟩,⟨⟨Z798,Z5021,Z798,Z798⟩,⟨(R (R Z1761 u100 100) u114 114),Z5428,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u54 Z2566 54),Z6182,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z4058,Z7630,Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1000,Z5156,Z1000,Z1000⟩,⟨(R u71 Z2016 71),Z5605,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),Z6757,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4463 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1302 28),Z5261,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2213,(R Z5755 u114 114),Z2213,Z2213⟩,⟨Z3412,Z7029,Z3412,Z3412⟩⟩,⟨⟨Z609,Z4706,Z609,Z609⟩,⟨Z1580,Z5351,Z1580,Z1580⟩,⟨Z2407,(R Z5852 u124 124),Z2407,Z2407⟩,⟨Z3718,Z7379,Z3718,Z3718⟩⟩,⟨⟨(R u65 Z847 65),(R Z5054 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1819 36),(R Z5462 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u119 Z2652 119),Z6322,(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z4124,Z7771,Z4124,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4172,Z7825,(R u65 Z19 65)⟩,⟨Z904,Z5081,Z904,Z904⟩,⟨(R u36 Z1839 36),(R Z5498 u114 114),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2683 36),Z6462,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z270,Z4334,Z270,Z270⟩,⟨Z1079,(R Z5190 u124 124),Z1079,Z1079⟩,⟨(R Z2078 u100 100),Z5629,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z3022 57),Z6814,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4580,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,Z5289,Z1387,Z1387⟩,⟨Z2241,Z5787,Z2241,Z2241⟩,⟨Z3503,Z7155,Z3503,Z3503⟩⟩,⟨⟨Z679,Z4930,Z679,Z679⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z5385,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2463,Z5994,Z2463,Z2463⟩,⟨Z3823,Z7499,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,Z4224,Z35,Z35⟩,⟨Z952,Z5101,Z952,Z952⟩,⟨Z1924,Z5535,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6586,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4370,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),Z5211,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5712,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6861,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z491,(R Z4628 u114 114),Z491,Z491⟩,⟨(R u28 Z1412 28),(R Z5312 u124 124),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5808,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3585,(R Z7246 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z719 7),(R Z4977 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z5407 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),Z6090,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3868,Z7600,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4262,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5139,Z980,Z980⟩,⟨(R Z1973 u118 118),(R Z5576 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u119 (R u117 Z2866 117) 119),Z6682,(R u119 (R u117 Z2866 117) 119),(R u119 (R u117 Z2866 117) 119)⟩⟩,⟨⟨(R u7 Z337 7),Z4438,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),Z5237,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2186,(R Z5738 u114 114),Z2186,Z2186⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z581 76),Z4672,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5334 u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),(R Z5835 u124 124),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3663,Z7301,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z802 76),(R Z5027 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨Z2613,Z6206,Z2613,Z2613⟩,⟨Z4072,(R Z7703 u88 88),Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4294,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5160,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5609,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u121 Z2951 121),Z6767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4528,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5267,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z5760,Z2220,Z2220⟩,⟨Z3425,Z7046,Z3425,Z3425⟩⟩,⟨⟨Z635,(R Z4730 u124 124),Z635,Z635⟩,⟨Z1586,Z5366,Z1586,Z1586⟩,⟨Z2430,(R (R Z5860 u114 114) u124 124),Z2430,Z2430⟩,⟨Z3735,Z7392,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z854 65),Z5058,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1823 36),Z5470,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2659,Z6350,Z2659,Z2659⟩,⟨Z4131,Z7778,Z4131,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,Z7837,(R u65 Z23 65)⟩,⟨(R Z914 u114 114),(R Z5086 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1894 u53 53),Z5507,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2699,(R Z6498 u88 88),Z2699,Z2699⟩⟩,⟨⟨Z287,Z4344,Z287,Z287⟩,⟨(R u54 Z1095 54),Z5195,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2082 u100 100),(R Z5636 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3032 57),(R Z6832 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,Z4586,Z472,Z472⟩,⟨(R Z1391 u92 92),Z5295,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2245,Z5793,Z2245,Z2245⟩,⟨Z3546,Z7168,Z3546,Z3546⟩⟩,⟨⟨Z689,Z4937,Z689,Z689⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z5390,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z6010,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3837,Z7539,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4232 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,(R Z5113 u124 124),Z968,Z968⟩,⟨(R u54 Z1930 54),Z5541,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u119 (R u117 Z2853 117) 119),Z6614,(R u119 (R u117 Z2853 117) 119),(R u119 (R u117 Z2853 117) 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4386,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5216 u114 114),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2131,(R Z5719 u114 114),Z2131,Z2131⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6867,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4644 u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5317,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5815,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3593,Z7261,Z3593,Z3593⟩⟩,⟨⟨Z774,Z4988,Z774,Z774⟩,⟨(R u36 Z1724 36),(R Z5415 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2507,(R Z6126 u88 88),Z2507,Z2507⟩,⟨Z3882,Z7607,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z88,Z4272,Z88,Z88⟩,⟨(R u28 Z984 28),Z5145,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1981 7),Z5585,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6735,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),(R Z4446 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1274 121),(R Z5241 u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2194,Z5744,Z2194,Z2194⟩,⟨Z3355,Z6978,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z590 76),(R Z4684 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1554,Z5342,Z1554,Z1554⟩,⟨(R u126 Z2390 126),(R Z5840 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3696,Z7334,Z3696,Z3696⟩⟩,⟨⟨Z811,Z5039,Z811,Z811⟩,⟨Z1803,Z5438,Z1803,Z1803⟩,⟨(R Z2634 u55 55),Z6226,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨(R Z4100 u114 114),(R Z7713 u88 88),(R Z4100 u114 114),(R Z4100 u114 114)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4307 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5166 u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u36 Z2042 36),Z5614,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z6775,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4545 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1343 28),Z5274,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2224,Z5767,Z2224,Z2224⟩,⟨Z3452,Z7073,Z3452,Z3452⟩⟩,⟨⟨(R Z649 u79 79),Z4905,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1597,(R Z5371 u124 124),Z1597,Z1597⟩,⟨Z2438,Z5867,Z2438,Z2438⟩,⟨Z3756,(R Z7440 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z873,Z5064,Z873,Z873⟩,⟨(R u36 Z1827 36),Z5478,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2669 36),Z6382,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z4139,Z7792,Z4139,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4200,Z7849,(R u65 Z27 65)⟩,⟨Z938,Z5091,Z938,Z938⟩,⟨(R u117 Z1900 117),Z5512,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2717 u100 100) u124 124),(R Z6514 u88 88),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z291,Z4350,Z291,Z291⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5200,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2091 57),(R (R Z5641 u114 114) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3056 121),Z6848,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u76 Z479 76),Z4596,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1396 28),(R Z5300 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2253 36),Z5797,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3564,Z7185,Z3564,Z3564⟩⟩,⟨⟨(R Z702 u94 94),(R Z4950 u124 124),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),Z5396,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,Z6034,Z2485,Z2485⟩,⟨Z3858,Z7561,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4247 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z972 28),Z5119,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u54 Z1943 54),(R Z5557 u124 124),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u119 Z2857 119),Z6634,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4415 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5726 u114 114),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u119 Z3255 119),Z6878,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4652 u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5321 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5820,Z2336,Z2336⟩,⟨Z3619,Z7267,Z3619,Z3619⟩⟩,⟨⟨(R Z784 u12 12),Z5009,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1743,Z5421,Z1743,Z1743⟩,⟨(R u121 Z2548 121),Z6154,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3911,Z7624,Z3911,Z3911⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4280,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z988 28),Z5150,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2007 71),Z5600,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2930 u88 88) u118 118) u128 128),Z6746,(R (R (R Z2930 u88 88) u118 118) u128 128),(R (R (R Z2930 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4458,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),Z5246,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2204,Z5751,Z2204,Z2204⟩,⟨Z3382,Z7009,Z3382,Z3382⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4692 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1560,(R Z5346 u114 114),Z1560,Z1560⟩,⟨Z2396,(R Z5845 u124 124),Z2396,Z2396⟩,⟨Z3712,Z7364,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5045 u114 114) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1814 u100 100),Z5454,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2642,Z6294,Z2642,Z2642⟩,⟨(R Z4115 u124 124),(R Z7727 u88 88),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4316,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1054,Z5175,Z1054,Z1054⟩,⟨Z2058,Z5618,Z2058,Z2058⟩,⟨(R u121 Z2963 121),Z6793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4554,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1349 28),Z5278,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z5773,Z2233,Z2233⟩,⟨Z3469,Z7114,Z3469,Z3469⟩⟩,⟨⟨Z653,Z4912,Z653,Z653⟩,⟨(R Z1604 u79 79),(R Z5376 u114 114),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R Z2449 u79 79),Z5958,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3762,Z7461,Z3762,Z3762⟩⟩,⟨⟨Z882,(R Z5071 u124 124),Z882,Z882⟩,⟨(R u36 Z1831 36),Z5485,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2674 36),(R Z6406 u88 88),(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z4152,Z7804,Z4152,Z4152⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4166 u114 114),Z7813,(R u1 Z6 1)⟩,⟨Z895,Z5078,Z895,Z895⟩,⟨(R u36 Z1836 36),(R Z5494 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2680 36),Z6434,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨Z1070,(R Z5182 u114 114),Z1070,Z1070⟩,⟨Z2072,Z5624,Z2072,Z2072⟩,⟨(R u57 Z3019 57),Z6810,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z459,(R Z4568 u114 114),Z459,Z459⟩,⟨Z1379,Z5284,Z1379,Z1379⟩,⟨Z2238,Z5780,Z2238,Z2238⟩,⟨Z3498,Z7148,Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4922,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z5382,Z1614,Z1614⟩,⟨Z2454,Z5978,Z2454,Z2454⟩,⟨Z3786,Z7483,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4216,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,(R Z5096 u114 114),Z947,Z947⟩,⟨(R u117 Z1911 117),Z5532,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6574,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z296,(R Z4364 u124 124),Z296,Z296⟩,⟨(R u7 Z1135 7),Z5207,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5651,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3069 u124 124),Z6858,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z484,(R Z4615 u124 124),Z484,Z484⟩,⟨(R u28 Z1405 28),Z5306,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u76 Z2272 76),(R Z5804 u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3581,Z7224,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z713 7),Z4963,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),(R Z5403 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,Z6074,Z2495,Z2495⟩,⟨Z3863,(R Z7586 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4256,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z977,(R Z5125 u124 124),Z977,Z977⟩,⟨Z1963,(R Z5572 u114 114),Z1963,Z1963⟩,⟨(R u119 (R u117 Z2863 117) 119),Z6666,(R u119 (R u117 Z2863 117) 119),(R u119 (R u117 Z2863 117) 119)⟩⟩,⟨⟨Z334,Z4432,Z334,Z334⟩,⟨(R u57 Z1242 57),(R Z5233 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2177,Z5735,Z2177,Z2177⟩,⟨Z3325,Z6923,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z576 76),(R Z4667 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1487,Z5327,Z1487,Z1487⟩,⟨(R Z2347 u125 125),(R Z5827 u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3656,Z7287,Z3656,Z3656⟩⟩,⟨⟨Z799,Z5022,Z799,Z799⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5429 u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2576,(R Z6190 u88 88),Z2576,Z2576⟩,⟨Z4060,Z7660,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z141,(R Z4290 u114 114),Z141,Z141⟩,⟨Z1006,Z5157,Z1006,Z1006⟩,⟨(R u71 Z2018 71),(R Z5606 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),Z6759,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4464 u124 124),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5262 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2214,Z5756,Z2214,Z2214⟩,⟨Z3417,Z7031,Z3417,Z3417⟩⟩,⟨⟨Z618,(R Z4722 u124 124),Z618,Z618⟩,⟨Z1581,Z5363,Z1581,Z1581⟩,⟨Z2413,(R Z5854 u114 114),Z2413,Z2413⟩,⟨Z3719,Z7380,Z3719,Z3719⟩⟩,⟨⟨(R u65 Z849 65),Z5055,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1820 36),Z5464,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2655,Z6330,Z2655,Z2655⟩,⟨Z4126,Z7772,Z4126,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4182 u124 124),Z7827,(R u65 Z20 65)⟩,⟨Z907,(R Z5082 u114 114),Z907,Z907⟩,⟨(R u36 Z1844 36),Z5500,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2684,Z6466,Z2684,Z2684⟩⟩,⟨⟨Z271,Z4338,Z271,Z271⟩,⟨(R u54 Z1086 54),(R Z5192 u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2079 u100 100),(R Z5630 u124 124),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z3029 57),Z6815,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4582 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1388 u92 92),(R Z5290 u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2242,(R Z5788 u124 124),Z2242,Z2242⟩,⟨Z3505,Z7156,Z3505,Z3505⟩⟩,⟨⟨Z680,(R Z4931 u114 114),Z680,Z680⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z5387,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5998,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3830,(R Z7520 u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4226,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z958,Z5102,Z958,Z958⟩,⟨Z1925,(R Z5536 u114 114),Z1925,Z1925⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6594,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4372,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z5212,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z5714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z6864,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z493,Z4640,Z493,Z493⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5313,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2295,(R Z5809 u124 124),Z2295,Z2295⟩,⟨Z3586,Z7257,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z722 7),Z4980,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5409,Z1706,Z1706⟩,⟨(R Z2504 u128 128),Z6094,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3875,Z7601,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4263,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z981 28),Z5140,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1974 u118 118),(R Z5579 u124 124),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u119 Z2868 119),Z6690,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨(R u7 Z339 7),Z4440,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),Z5238,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2187,(R Z5740 u114 114),Z2187,Z2187⟩,⟨Z3351,Z6957,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z583 76),(R Z4674 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5337,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z5836,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3668,Z7303,Z3668,Z3668⟩⟩,⟨⟨(R u76 Z803 76),Z5028,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1773 36),Z5435,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2616,Z6210,Z2616,Z2616⟩,⟨Z4086,(R Z7705 u88 88),Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4296,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1019 u88 88),Z5162,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5610,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u121 Z2952 121),(R Z6768 u88 88),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4532 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u94 94),Z5270,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2221,Z5761,Z2221,Z2221⟩,⟨Z3427,Z7053,Z3427,Z3427⟩⟩,⟨⟨Z644,(R Z4731 u124 124),Z644,Z644⟩,⟨Z1588,(R Z5367 u114 114),Z1588,Z1588⟩,⟨Z2432,(R Z5861 u114 114),Z2432,Z2432⟩,⟨Z3737,Z7393,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z856 65),Z5060,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1824 36),(R Z5471 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2663,(R Z6358 u88 88),Z2663,Z2663⟩,⟨Z4132,Z7783,Z4132,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4192,Z7843,(R u65 Z24 65)⟩,⟨(R Z915 u114 114),Z5087,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1896 u53 53),(R Z5508 u124 124),(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z6502 u88 88),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z288,(R Z4346 u114 114),Z288,Z288⟩,⟨Z1108,Z5197,Z1108,Z1108⟩,⟨Z2083,Z5637,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z6834 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,Z4588,Z476,Z476⟩,⟨(R Z1392 u92 92),(R Z5296 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2247 36),(R Z5794 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3547,Z7173,Z3547,Z3547⟩⟩,⟨⟨Z691,Z4941,Z691,Z691⟩,⟨Z1659,(R Z5391 u114 114),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6014,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3840,Z7541,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4242,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,Z5116,Z969,Z969⟩,⟨Z1931,Z5542,Z1931,Z1931⟩,⟨(R u119 (R u117 Z2854 117) 119),Z6618,(R u119 (R u117 Z2854 117) 119),(R u119 (R u117 Z2854 117) 119)⟩⟩,⟨⟨(R u71 Z321 71),Z4394,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z5217,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,Z5722,Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),Z6874,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4646,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,Z5318,Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5816 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3595,Z7262,Z3595,Z3595⟩⟩,⟨⟨(R Z779 u12 12),(R Z4989 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1726 36),Z5416,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2509 57),Z6138,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3883,Z7613,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z985 28),(R Z5146 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1986 7),(R Z5586 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u54 Z2894 54),Z6740,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4448 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),Z5242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,(R Z5745 u124 124),Z2196,Z2196⟩,⟨Z3357,Z7003,Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R (R Z4686 u114 114) u124 124),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1555,Z5343,Z1555,Z1555⟩,⟨(R u126 Z2391 126),(R (R Z5841 u114 114) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z7339,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),(R Z5040 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1805,Z5440,Z1805,Z1805⟩,⟨(R Z2635 u55 55),Z6234,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z4102,(R Z7723 u88 88),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4308 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,Z5169,Z1023,Z1023⟩,⟨Z2044,(R Z5615 u124 124),Z2044,Z2044⟩,⟨(R u121 Z2957 121),Z6785,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4546 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1344 28),(R Z5275 u124 124),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2225,(R Z5768 u114 114),Z2225,Z2225⟩,⟨Z3454,Z7100,Z3454,Z3454⟩⟩,⟨⟨Z650,Z4906,Z650,Z650⟩,⟨(R Z1600 u79 79),Z5372,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2439,(R Z5868 u124 124),Z2439,Z2439⟩,⟨Z3758,Z7455,Z3758,Z3758⟩⟩,⟨⟨Z875,Z5065,Z875,Z875⟩,⟨(R u36 Z1828 36),(R Z5479 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2670,Z6386,Z2670,Z2670⟩,⟨Z4140,Z7798,Z4140,Z4140⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z5092,Z940,Z940⟩,⟨Z1902,Z5513,Z1902,Z1902⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z6518 u88 88),(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z292,Z4358,Z292,Z292⟩,⟨(R (R Z1127 u94 94) u118 118),Z5201,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2093 57),(R Z5642 u114 114),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3057 121),Z6849,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4598 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1398 28),(R (R Z5301 u114 114) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,Z5799,Z2254,Z2254⟩,⟨Z3566,Z7193,Z3566,Z3566⟩⟩,⟨⟨(R Z703 u94 94),Z4953,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5397 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,Z6038,Z2487,Z2487⟩,⟨Z3859,Z7562,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4248 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z973,Z5120,Z973,Z973⟩,⟨Z1951,Z5558,Z1951,Z1951⟩,⟨(R u119 Z2858 119),Z6638,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4416 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1205,Z5222,Z1205,Z1205⟩,⟨(R Z2160 u58 58),Z5729,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3256,Z6879,Z3256,Z3256⟩⟩,⟨⟨Z535,Z4654,Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5322,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R Z5821 u124 124),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3620,Z7273,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z795 76),(R Z5010 u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1756,Z5422,Z1756,Z1756⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6162,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3914,Z7625,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4282,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,(R Z5151 u114 114),Z989,Z989⟩,⟨(R u71 Z2010 71),Z5601,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),Z6752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4460,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1282,Z5258,Z1282,Z1282⟩,⟨Z2207,(R Z5752 u124 124),Z2207,Z2207⟩,⟨Z3385,Z7011,Z3385,Z3385⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4700,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1564,Z5347,Z1564,Z1564⟩,⟨Z2401,Z5846,Z2401,Z2401⟩,⟨Z3713,Z7366,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z5046 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1815 u100 100),Z5457,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u119 Z2645 119),(R Z6306 u88 88),(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨(R Z4116 u124 124),(R Z7728 u88 88),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4318,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5176 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2059,(R Z5619 u114 114),Z2059,Z2059⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6795 u88 88),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z436,Z4556,Z436,Z436⟩,⟨(R u28 Z1351 28),(R Z5279 u114 114),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2234,(R Z5774 u114 114),Z2234,Z2234⟩,⟨Z3470,Z7139,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z4915 u114 114),Z654,Z654⟩,⟨(R Z1605 u79 79),Z5377,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2450 u79 79),Z5962,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3763,Z7463,Z3763,Z3763⟩⟩,⟨⟨Z884,Z5072,Z884,Z884⟩,⟨(R u36 Z1832 36),(R Z5486 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2675,Z6414,Z2675,Z2675⟩,⟨Z4154,Z7808,Z4154,Z4154⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4168 u114 114),Z7815,(R u1 Z15 1)⟩,⟨Z901,Z5079,Z901,Z901⟩,⟨(R u36 Z1837 36),(R Z5496 u114 114),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2681,Z6442,Z2681,Z2681⟩⟩,⟨⟨Z268,Z4330,Z268,Z268⟩,⟨Z1076,Z5184,Z1076,Z1076⟩,⟨Z2076,(R Z5626 u114 114),Z2076,Z2076⟩,⟨(R u57 Z3020 57),Z6811,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z460,Z4570,Z460,Z460⟩,⟨Z1381,Z5285,Z1381,Z1381⟩,⟨Z2239,(R Z5781 u124 124),Z2239,Z2239⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4926,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u28 Z1623 28),Z5383,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2459,Z5982,Z2459,Z2459⟩,⟨Z3787,Z7484,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4218,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z948,Z5099,Z948,Z948⟩,⟨(R u117 Z1914 117),Z5533,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6578,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z298,Z4366,Z298,Z298⟩,⟨(R u7 Z1137 7),Z5208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2119 121),(R Z5652 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u28 Z3091 28),Z6859,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z485,(R Z4616 u124 124),Z485,Z485⟩,⟨(R u28 Z1407 28),(R Z5310 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2275 76),(R (R Z5805 u114 114) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3582,Z7225,Z3582,Z3582⟩⟩,⟨⟨(R u7 Z714 7),(R Z4964 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),(R Z5405 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6082,Z2498,Z2498⟩,⟨Z3864,Z7597,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4258,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),Z5126,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1968,(R Z5574 u114 114),Z1968,Z1968⟩,⟨(R u119 (R u117 Z2864 117) 119),Z6674,(R u119 (R u117 Z2864 117) 119),(R u119 (R u117 Z2864 117) 119)⟩⟩,⟨⟨(R u7 Z335 7),Z4434,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1244 57),Z5234,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2183,(R Z5736 u124 124),Z2183,Z2183⟩,⟨Z3326,Z6927,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z577 76),(R Z4668 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1490,Z5329,Z1490,Z1490⟩,⟨(R u126 Z2377 126),(R Z5830 u124 124),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3658,Z7288,Z3658,Z3658⟩⟩,⟨⟨Z800,(R Z5023 u114 114),Z800,Z800⟩,⟨(R Z1763 u114 114),Z5432,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u54 Z2579 54),Z6198,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z4062,Z7683,Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4291 u114 114),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1012,Z5158,Z1012,Z1012⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5607,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6761,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4466,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,Z5265,Z1322,Z1322⟩,⟨Z2216,Z5758,Z2216,Z2216⟩,⟨Z3422,Z7032,Z3422,Z3422⟩⟩,⟨⟨Z631,(R Z4723 u124 124),Z631,Z631⟩,⟨Z1583,Z5364,Z1583,Z1583⟩,⟨Z2420,(R (R Z5855 u114 114) u124 124),Z2420,Z2420⟩,⟨Z3722,Z7384,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z851 65),(R Z5056 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1821 36),Z5466,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u119 Z2657 119),Z6334,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z4128,Z7774,Z4128,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4183 u124 124),Z7828,(R u65 Z21 65)⟩,⟨(R Z912 u114 114),Z5083,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1871,(R Z5501 u124 124),Z1871,Z1871⟩,⟨(R u36 Z2685 36),Z6474,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨Z285,Z4340,Z285,Z285⟩,⟨Z1088,Z5193,Z1088,Z1088⟩,⟨Z2080,(R Z5632 u114 114),Z2080,Z2080⟩,⟨(R u57 Z3030 57),Z6816,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4583 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1389 u92 92),Z5291,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2243,(R Z5790 u114 114),Z2243,Z2243⟩,⟨Z3519,Z7164,Z3519,Z3519⟩⟩,⟨⟨Z683,Z4934,Z683,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5388 u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6002,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3833,Z7535,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4228,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z964,Z5108,Z964,Z964⟩,⟨(R u54 Z1927 54),Z5539,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6602,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4382,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5214,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5715 u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z6865,Z3211,Z3211⟩⟩,⟨⟨Z509,(R Z4642 u124 124),Z509,Z509⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5314,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5810,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z7258,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z4982,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5410 u124 124),Z1712,Z1712⟩,⟨(R Z2505 u128 128),Z6102,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3880,Z7603,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4264,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5141,Z982,Z982⟩,⟨(R Z1975 u118 118),Z5580,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u119 Z2869 119),Z6694,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u7 Z340 7),Z4442,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),Z5239,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2188,(R (R Z5741 u114 114) u124 124),Z2188,Z2188⟩,⟨Z3352,Z6974,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z585 76),(R Z4676 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5338 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z5837 u124 124),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3670,Z7304,Z3670,Z3670⟩⟩,⟨⟨Z804,(R Z5034 u124 124),Z804,Z804⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨Z2623,Z6214,Z2623,Z2623⟩,⟨Z4088,(R Z7707 u88 88),Z4088,Z4088⟩⟩⟩,⟨⟨⟨Z194,Z4304,Z194,Z194⟩,⟨(R Z1020 u92 92),(R Z5163 u124 124),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2030,(R Z5611 u114 114),Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6770,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4536,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5271 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2222,(R Z5762 u114 114),Z2222,Z2222⟩,⟨Z3428,Z7059,Z3428,Z3428⟩⟩,⟨⟨(R Z646 u79 79),(R Z4732 u124 124),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1590,Z5368,Z1590,Z1590⟩,⟨Z2433,(R (R Z5862 u114 114) u124 124),Z2433,Z2433⟩,⟨Z3739,Z7395,Z3739,Z3739⟩⟩,⟨⟨Z859,Z5062,Z859,Z859⟩,⟨(R u36 Z1825 36),Z5472,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2666,Z6370,Z2666,Z2666⟩,⟨Z4136,Z7787,Z4136,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4194,Z7844,(R u65 Z25 65)⟩,⟨(R Z916 u114 114),Z5088,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1898,Z5510,Z1898,Z1898⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z6506 u88 88),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨Z289,(R Z4347 u114 114),Z289,Z289⟩,⟨(R (R Z1123 u88 88) u94 94),Z5198,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5638 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z6835 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4590,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨Z2248,Z5795,Z2248,Z2248⟩,⟨Z3550,Z7179,Z3550,Z3550⟩⟩,⟨⟨(R Z699 u94 94),(R Z4946 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),Z5394,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,Z6018,Z2482,Z2482⟩,⟨Z3841,Z7542,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4244,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5117,Z970,Z970⟩,⟨(R u54 Z1934 54),(R Z5549 u124 124),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u119 (R u117 Z2855 117) 119),Z6622,(R u119 (R u117 Z2855 117) 119),(R u119 (R u117 Z2855 117) 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4400 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5219,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2151,(R Z5723 u124 124),Z2151,Z2151⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6875,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),Z4648,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1459,Z5319,Z1459,Z1459⟩,⟨Z2325,(R Z5817 u114 114),Z2325,Z2325⟩,⟨Z3596,Z7263,Z3596,Z3596⟩⟩,⟨⟨(R Z780 u12 12),Z4990,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1727 36),(R Z5417 u124 124),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6142,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3885,Z7614,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z986,Z5147,Z986,Z986⟩,⟨(R u7 Z1990 7),Z5598,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z6741,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z344 7),Z4450,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),Z5244,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2198,Z5746,Z2198,Z2198⟩,⟨Z3373,Z7005,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4687 u114 114) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1556,Z5344,Z1556,Z1556⟩,⟨(R u126 Z2393 126),(R Z5842 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3708,(R Z7349 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R Z5042 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1808,(R Z5441 u124 124),Z1808,Z1808⟩,⟨Z2637,Z6262,Z2637,Z2637⟩,⟨Z4112,(R Z7724 u88 88),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4310,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5170 u124 124),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u36 Z2047 36),Z5616,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2961 121),Z6786,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4547 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1346 28),Z5276,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,Z5771,Z2230,Z2230⟩,⟨Z3456,Z7102,Z3456,Z3456⟩⟩,⟨⟨(R Z651 u79 79),Z4908,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1602 u79 79),Z5373,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2441,(R Z5872 u124 124),Z2441,Z2441⟩,⟨Z3759,Z7457,Z3759,Z3759⟩⟩,⟨⟨Z877,Z5066,Z877,Z877⟩,⟨(R u36 Z1829 36),Z5480,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2671,Z6390,Z2671,Z2671⟩,⟨Z4146,Z7799,Z4146,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5093,Z941,Z941⟩,⟨(R u117 Z1903 117),Z5514,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u119 (R u117 Z2757 117) 119),(R Z6522 u88 88),(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩⟩,⟨⟨Z293,Z4360,Z293,Z293⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R Z5202 u114 114),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2095 57),(R Z5645 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z6851,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4600 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1399 28),(R Z5302 u114 114),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2256 36),(R Z5800 u124 124),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3569,Z7194,Z3569,Z3569⟩⟩,⟨⟨(R Z704 u94 94),Z4955,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),Z5400,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6042,Z2489,Z2489⟩,⟨Z3860,Z7564,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4252,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z974,(R Z5121 u114 114),Z974,Z974⟩,⟨Z1954,Z5569,Z1954,Z1954⟩,⟨(R u119 Z2859 119),Z6642,(R u119 Z2859 119),(R u119 Z2859 119)⟩⟩,⟨⟨(R u71 Z329 71),Z4418,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,Z5228,Z1207,Z1207⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5730 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u119 Z3257 119),Z6881,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z545 u79 79),Z4656,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5324,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),(R Z5823 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3649,Z7274,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z796 76),(R Z5019 u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5424,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6174,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4050,Z7627,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4284,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z990 28),Z5154,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u71 Z2012 71),(R Z5602 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6755,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4461 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1288,Z5259,Z1288,Z1288⟩,⟨Z2210,Z5753,Z2210,Z2210⟩,⟨Z3388,Z7012,Z3388,Z3388⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4702 u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1565,Z5349,Z1565,Z1565⟩,⟨Z2402,(R Z5850 u124 124),Z2402,Z2402⟩,⟨Z3715,Z7368,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1816 u100 100),(R Z5458 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u119 Z2646 119),Z6314,(R u119 Z2646 119),(R u119 Z2646 119)⟩,⟨Z4118,(R Z7730 u88 88),Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4319,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5178 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2064,Z5620,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6804,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4562,Z440,Z440⟩,⟨Z1358,Z5280,Z1358,Z1358⟩,⟨Z2235,(R Z5776 u114 114),Z2235,Z2235⟩,⟨Z3471,Z7140,Z3471,Z3471⟩⟩,⟨⟨Z657,Z4918,Z657,Z657⟩,⟨Z1606,Z5379,Z1606,Z1606⟩,⟨(R Z2451 u79 79),Z5966,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3776,Z7469,Z3776,Z3776⟩⟩,⟨⟨Z885,Z5073,Z885,Z885⟩,⟨(R u36 Z1833 36),(R Z5488 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2676 36),Z6418,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z4158,Z7809,Z4158,Z4158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4170,Z7823,(R u1 Z18 1)⟩,⟨Z902,Z5080,Z902,Z902⟩,⟨(R u36 Z1838 36),(R (R Z5497 u114 114) u124 124),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2682 36),(R Z6450 u88 88),(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨Z269,Z4332,Z269,Z269⟩,⟨Z1077,(R Z5185 u124 124),Z1077,Z1077⟩,⟨(R Z2077 u100 100),Z5627,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3021 57),Z6813,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4572,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1384,(R Z5286 u114 114),Z1384,Z1384⟩,⟨Z2240,(R Z5786 u124 124),Z2240,Z2240⟩,⟨Z3501,Z7153,Z3501,Z3501⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4928,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5384 u114 114),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2461,(R Z5986 u88 88),Z2461,Z2461⟩,⟨Z3789,(R Z7490 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4220,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z950,(R Z5100 u124 124),Z950,Z950⟩,⟨Z1919,Z5534,Z1919,Z1919⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6582,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4368,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5209,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),(R Z5711 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6860,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z486,Z4618,Z486,Z486⟩,⟨(R u28 Z1409 28),Z5311,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2281 76),(R Z5806 u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3583,(R Z7240 u88 88),Z3583,Z3583⟩⟩,⟨⟨(R u7 Z716 7),Z4968,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),(R (R Z5406 u114 114) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),Z6086,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3866,Z7598,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4260,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),Z5138,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1971 u118 118),(R (R Z5575 u114 114) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u119 (R u117 Z2865 117) 119),Z6678,(R u119 (R u117 Z2865 117) 119),(R u119 (R u117 Z2865 117) 119)⟩⟩,⟨⟨(R u7 Z336 7),Z4436,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),Z5236,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2185,Z5737,Z2185,Z2185⟩,⟨Z3328,Z6928,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z579 76),Z4670,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5333,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2380 126),Z5831,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3661,Z7298,Z3661,Z3661⟩⟩,⟨⟨(R u76 Z801 76),Z5024,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5433,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2584 u58 58),Z6202,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z4064,(R Z7701 u88 88),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4292 u114 114),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5159 u114 114),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u71 Z2021 71),Z5608,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2949 121),Z6764,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4468,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5266 u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2217,(R Z5759 u124 124),Z2217,Z2217⟩,⟨Z3424,Z7045,Z3424,Z3424⟩⟩,⟨⟨Z632,(R Z4724 u124 124),Z632,Z632⟩,⟨Z1584,Z5365,Z1584,Z1584⟩,⟨Z2428,(R Z5856 u114 114),Z2428,Z2428⟩,⟨Z3733,Z7390,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z853 65),Z5057,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1822 36),(R Z5467 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u119 Z2658 119),Z6342,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z4130,Z7777,Z4130,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4184 u124 124),Z7830,(R u65 Z22 65)⟩,⟨(R Z913 u114 114),Z5085,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1893,(R Z5506 u124 124),Z1893,Z1893⟩,⟨(R u36 Z2686 36),Z6486,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨Z286,Z4342,Z286,Z286⟩,⟨(R u54 Z1089 54),Z5194,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z2081 u100 100),Z5635,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3031 57),(R Z6831 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4584 u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1390 u92 92),(R Z5292 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2244 36),Z5791,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3545,Z7165,Z3545,Z3545⟩⟩,⟨⟨Z685,(R Z4935 u124 124),Z685,Z685⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z5389,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6006,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3835,Z7537,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4230 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R Z5109 u114 114),Z966,Z966⟩,⟨Z1928,(R Z5540 u124 124),Z1928,Z1928⟩,⟨(R u119 (R u117 Z2852 117) 119),Z6610,(R u119 (R u117 Z2852 117) 119),(R u119 (R u117 Z2852 117) 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4384,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5215,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z5718,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6866,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4643 u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5316,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5814 u124 124),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,Z7260,Z3591,Z3591⟩⟩,⟨⟨Z758,(R Z4985 u114 114),Z758,Z758⟩,⟨(R u36 Z1723 36),Z5411,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2506 u128 128),Z6110,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3881,Z7605,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z87,Z4270,Z87,Z87⟩,⟨Z983,(R Z5142 u114 114),Z983,Z983⟩,⟨(R Z1976 u118 118),(R Z5584 u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u119 Z2876 119),Z6702,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4444,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),Z5240,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R Z5742 u114 114),Z2189,Z2189⟩,⟨Z3353,Z6977,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z587 76),(R Z4682 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1553,Z5341,Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z5838 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3690,Z7328,Z3690,Z3690⟩⟩,⟨⟨(R Z808 u79 79),(R Z5036 u114 114),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1802,(R Z5437 u114 114),Z1802,Z1802⟩,⟨Z2629,Z6218,Z2629,Z2629⟩,⟨Z4096,(R Z7708 u88 88),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5164,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u36 Z2041 36),Z5612,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),Z6774,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4544,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨Z2223,(R Z5766 u124 124),Z2223,Z2223⟩,⟨Z3451,Z7064,Z3451,Z3451⟩⟩,⟨⟨(R Z647 u79 79),Z4904,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1592,Z5370,Z1592,Z1592⟩,⟨Z2435,(R Z5866 u124 124),Z2435,Z2435⟩,⟨Z3741,(R Z7437 u88 88),Z3741,Z3741⟩⟩,⟨⟨Z864,Z5063,Z864,Z864⟩,⟨(R u36 Z1826 36),(R Z5475 u114 114),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2668,Z6374,Z2668,Z2668⟩,⟨Z4138,Z7789,Z4138,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4196,Z7846,(R u65 Z26 65)⟩,⟨Z917,Z5089,Z917,Z917⟩,⟨Z1899,Z5511,Z1899,Z1899⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z6510 u88 88),(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z290,(R Z4348 u114 114),Z290,Z290⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z5199,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u57 Z2089 57),(R Z5640 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z6837 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z478 76),Z4594,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1395 28),(R Z5298 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2250 36),(R Z5796 u114 114),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3563,Z7184,Z3563,Z3563⟩⟩,⟨⟨(R Z701 u94 94),Z4949,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1669 1),(R Z5395 u124 124),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2484,Z6022,Z2484,Z2484⟩,⟨Z3854,Z7559,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4246 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5118,Z971,Z971⟩,⟨(R u54 Z1936 54),Z5550,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u119 Z2856 119),Z6630,(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4414 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5220 u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5724,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u119 Z3254 119),Z6876,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4650 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,Z5320,Z1461,Z1461⟩,⟨Z2330,Z5818,Z2330,Z2330⟩,⟨Z3613,Z7265,Z3613,Z3613⟩⟩,⟨⟨(R Z783 u12 12),(R Z5006 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,Z5418,Z1729,Z1729⟩,⟨(R u121 Z2547 121),Z6150,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3886,Z7615,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4278,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z987 28),Z5148,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),Z5599,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u119 Z2910 119),Z6743,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u71 Z361 71),Z4452,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5245 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2202,(R Z5750 u124 124),Z2202,Z2202⟩,⟨Z3375,Z7007,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z4688 u114 114) u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1557,Z5345,Z1557,Z1557⟩,⟨(R u126 Z2394 126),Z5844,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3710,Z7363,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R Z5044 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),Z5442,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2638 u55 55),Z6286,(R Z2638 u55 55),(R Z2638 u55 55)⟩,⟨(R Z4114 u124 124),(R Z7725 u88 88),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4314,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5172 u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2054,Z5617,Z2054,Z2054⟩,⟨(R u121 Z2962 121),Z6788,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4548 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1347 28),Z5277,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,(R Z5772 u124 124),Z2232,Z2232⟩,⟨Z3458,Z7104,Z3458,Z3458⟩⟩,⟨⟨Z652,Z4910,Z652,Z652⟩,⟨(R Z1603 u79 79),Z5375,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2444,Z5954,Z2444,Z2444⟩,⟨Z3760,Z7459,Z3760,Z3760⟩⟩,⟨⟨Z879,(R Z5067 u114 114),Z879,Z879⟩,⟨(R u36 Z1830 36),(R Z5482 u114 114),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2672 36),Z6394,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z4150,Z7801,Z4150,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4212,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,Z5094,Z942,Z942⟩,⟨(R u117 Z1905 117),(R Z5515 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u119 (R u117 Z2761 117) 119),(R Z6526 u88 88),(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩⟩,⟨⟨Z294,(R Z4362 u124 124),Z294,Z294⟩,⟨Z1129,Z5205,Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z5646,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z6852,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z482 76),Z4602,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1401 28),Z5304,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2259 36),Z5801,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3570,Z7220,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),Z4957,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z5401 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,(R Z6058 u88 88),Z2491,Z2491⟩,⟨Z3861,(R Z7583 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4254,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z975 28),Z5122,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1957,(R Z5570 u124 124),Z1957,Z1957⟩,⟨(R u119 Z2860 119),Z6646,(R u119 Z2860 119),(R u119 Z2860 119)⟩⟩,⟨⟨(R u71 Z332 71),Z4428,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5229 u114 114),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),Z5731,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6892,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z573 76),Z4662,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5325 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2345 u125 125),(R Z5825 u114 114),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3653,Z7275,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z797 76),Z5020,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1760 u100 100),(R Z5425 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2561 54),Z6178,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z4056,Z7628,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,(R Z5155 u124 124),Z999,Z999⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5603,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u57 Z2945 57),Z6756,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4462 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1290 28),Z5260,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,Z5754,Z2212,Z2212⟩,⟨Z3390,Z7014,Z3390,Z3390⟩⟩,⟨⟨Z599,(R Z4704 u124 124),Z599,Z599⟩,⟨Z1566,(R Z5350 u124 124),Z1566,Z1566⟩,⟨Z2404,Z5851,Z2404,Z2404⟩,⟨Z3716,Z7378,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R Z5049 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z5461,Z1817,Z1817⟩,⟨Z2649,Z6318,Z2649,Z2649⟩,⟨Z4120,Z7769,Z4120,Z4120⟩⟩⟩,⟨⟨⟨Z247,Z4320,Z247,Z247⟩,⟨(R u117 Z1064 117),(R Z5180 u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2070,Z5622,Z2070,Z2070⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6807 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z450,Z4564,Z450,Z450⟩,⟨Z1367,Z5282,Z1367,Z1367⟩,⟨Z2236,(R (R Z5777 u114 114) u124 124),Z2236,Z2236⟩,⟨Z3472,Z7145,Z3472,Z3472⟩⟩,⟨⟨Z663,(R Z4919 u124 124),Z663,Z663⟩,⟨(R u28 Z1611 28),(R Z5380 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2452 u79 79),Z5970,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3780,Z7471,Z3780,Z3780⟩⟩,⟨⟨Z891,Z5075,Z891,Z891⟩,⟨(R u36 Z1834 36),Z5491,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2677,Z6422,Z2677,Z2677⟩,⟨Z4162,Z7810,Z4162,Z4162⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35269 ok35269)
