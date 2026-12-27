import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s42447 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965106786356) (lf 90117) (lf 90117)) (node (lf 10805829787) (lf 1053944578660843560) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 128657222729814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 1044926383081701398) (lf 2023651) (lf 2023651))) (node (node (lf 112710479126669) (lf 13691191307) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663461) (lf 116559776055380) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 7010483398720960593928) (lf 16040714443) (lf 16040714443)) (node (lf 3293467) (lf 1044925284241145888) (lf 3293467) (lf 3293467))) (node (node (lf 14161191059) (lf 918833290231054360) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 1053962171652456500) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 6493929530858903093260) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424597) (lf 1044942876830105638) (lf 3424597) (lf 3424597))) (node (node (lf 84122774184073) (lf 819740898920677404) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405189058061565992) (lf 128657088217160) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 125909249589412) (lf 972862191839690772) (lf 125909249589412) (lf 125909249589412)) (node (lf 819740903148535836) (lf 1071984267817238596) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1597587) (lf 837769590141796363) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884619280) (lf 1026938374059638824) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1477224663142154308) (lf 126459138998374) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 128657490919435) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 15705342124) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912791199888) (lf 1044926382142177288) (lf 114912791199888) (lf 114912791199888)) (node (lf 3309863) (lf 7305793446681575456800) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235091) (lf 112160387170328) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 981884780365283382) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 7305631306099873546252) (lf 1794139) (lf 1794139)) (node (lf 3490145) (lf 7231916403891613597738) (lf 3490145) (lf 3490145))) (node (node (lf 50031738724379) (lf 1026937273742688284) (lf 50031738724379) (lf 50031738724379)) (node (lf 102816283967642) (lf 126451891093576) (lf 102816283967642) (lf 102816283967642)) (node (lf 128108608413863) (lf 972870987932844052) (lf 128108608413863) (lf 128108608413863)) (node (lf 94569275416616) (lf 127557845991498) (lf 94569275416616) (lf 94569275416616)))) (node (node (node (lf 1237127) (lf 128655075369014) (lf 1237127) (lf 1237127)) (node (lf 10773132748219717271556) (lf 954862088592457780) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 129207314768067) (lf 7305577260705321746440) (lf 129207314768067) (lf 129207314768067)) (node (lf 3318163) (lf 127557845565462) (lf 3318163) (lf 3318163))) (node (node (lf 1695919) (lf 126451891093515) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 1026922981701926964) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 1044942874816839688) (lf 1744981) (lf 1744981)) (node (lf 3227961) (lf 127557845647392) (lf 3227961) (lf 3227961))) (node (node (lf 47832447000599) (lf 8043744270026546003992) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148162708) (lf 981884780768084022) (lf 12148162708) (lf 12148162708)) (node (lf 6510338139) (lf 1044931879968833548) (lf 6510338139) (lf 6510338139)) (node (lf 3506553) (lf 7674737344151785357360) (lf 3506553) (lf 3506553))) (node (node (lf 8043618172539944263818) (lf 810742502201393192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564833) (lf 128658297159782) (lf 1564833) (lf 1564833)) (node (lf 128108541542568) (lf 1044943975133790228) (lf 128108541542568) (lf 128108541542568)) (lf 128654135066635))) (node (node (node (lf 92368641532038) (lf 116557292929096) (lf 92368641532038) (lf 92368641532038)) (node (lf 56628540203047) (lf 100067101835318) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 8191029983444245594120) (lf 5436465227) (lf 5436465227)) (node (lf 3244303) (lf 1044931880908357658) (lf 3244303) (lf 3244303))) (node (node (lf 14026940557) (lf 756688306724732952) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 128656552132660) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672326) (lf 5534689831825006821388) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162439) (lf 127557845680164) (lf 3162439) (lf 3162439))) (node (node (lf 7895918115861830975622) (lf 918826693429624860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855784546461073558) (lf 112162669264954) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 193520556703776) (lf 1071975467966119948) (lf 193520556703776) (lf 193520556703776)) (node (lf 810731504870522904) (lf 8781541996272953114686) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 720662262378037388) (lf 8043591156435308150824) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 1053968770869805140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411994831) (lf 7231844335302459260950) (lf 131407411994831) (lf 131407411994831)) (lf 11543511051)))) (node (node (node (node (lf 155659) (lf 963869285364187188) (lf 155659) (lf 155659)) (node (lf 10671579287) (lf 981877083783888936) (lf 10671579287) (lf 10671579287)) (node (lf 127007486173379) (lf 119854821277786) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859763) (lf 7231916392896497319958) (lf 1859763) (lf 1859763))) (node (node (lf 918820095555379338) (lf 1035944469373550603) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 26940786663433) (lf 117659287683158) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 972865489569316872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3440925) (lf 8781415878990712094752) (lf 3440925) (lf 3440925))) (node (node (lf 12013756563) (lf 810731502253277208) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 128654940831796) (lf 16040583343) (lf 16040583343)) (node (lf 8191327264458147414166) (lf 6125012663782550487052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3424599) (lf 1044943976341749798) (lf 3424599) (lf 3424599))) (node (node (lf 119307280507017) (lf 8486322014807327686684) (lf 119307280507017) (lf 119307280507017)) (node (lf 1414164371814629418) (lf 128657222451272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029808136231) (lf 7231844334202947633172) (lf 61029808136231) (lf 61029808136231)) (node (lf 963856091224653852) (lf 8191291226307494019142) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 2483101701) (lf 954863185621057590) (lf 2483101701) (lf 2483101701)) (node (lf 10805829785) (lf 1053962170847150120) (lf 10805829785) (lf 10805829785)) (node (lf 1486230763019452426) (lf 5682227753418909384712) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16577650871) (lf 1044942875756363798) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187975) (lf 15301927008) (lf 1187975) (lf 1187975)) (node (lf 792726454291169416) (lf 15704883320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 7305703361494888349704) (lf 5839167571) (lf 5839167571)) (node (lf 3260715) (lf 1044942876427452448) (lf 3260715) (lf 3260715))) (node (node (lf 99516339658901) (lf 125354526703640) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 125358017265718) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224209946) (lf 1044925282898968588) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3285391) (lf 7674737340853250474026) (lf 3285391) (lf 3285391))) (node (node (lf 85232590957989897410068490) (lf 963856090218020892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 116561923735636) (lf 4228341815) (lf 4228341815)) (node (lf 135805726941383) (lf 7305703368091958116372) (lf 135805726941383) (lf 135805726941383)) (node (lf 819747494782369803) (lf 1044957173300052048) (lf 819747494782369803) (lf 819747494782369803)))) (node (node (node (lf 40133852209157) (lf 100064887242806) (lf 40133852209157) (lf 40133852209157)) (node (lf 99517413531813) (lf 125356406571060) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058123378647646346) (lf 5682272789415183171592) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3178761) (lf 6125039693076896153626) (lf 3178761) (lf 3178761))) (node (node (lf 2214731789) (lf 774704908015468568) (lf 2214731789) (lf 2214731789)) (node (lf 8633913991695816810634) (lf 954862082686779444) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 186922681532436) (lf 1044943974328483848) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803))) (node (node (lf 84023517546408279848181766) (lf 963853891194765336) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 981884782378696758) (lf 4228309031) (lf 4228309031)) (node (lf 122610245099727) (lf 7674728317161321299980) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359103) (lf 972891880533131312) (lf 3359103) (lf 3359103))) (node (node (lf 18143888236565) (lf 954857690277511208) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 963886874932985940) (lf 4765294659) (lf 4765294659)) (node (lf 15638233256) (lf 8781587009179482718228) (lf 15638233256) (lf 15638233256)) (lf 98967590363188))) (node (node (node (lf 221195) (lf 15301926984) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 15302230088) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 6051225685288554807304) (lf 5302214727) (lf 5302214727)) (node (lf 3195157) (lf 972881983451938842) (lf 3195157) (lf 3195157))) (node (node (lf 11879587985) (lf 756688308335345688) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1026937275353301044) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 6124985642184786214924) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293511) (lf 7010555472807673069606) (lf 3293511) (lf 3293511))) (node (node (lf 1253401) (lf 756690507358601244) (lf 1253401) (lf 1253401)) (node (lf 1107989974220062870) (lf 981886981401952314) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15772459235) (lf 6272568606372032331796) (lf 15772459235) (lf 15772459235)) (node (lf 83572212432920) (lf 999917877283504190) (lf 83572212432920) (lf 83572212432920))) (node (node (lf 87971467526284) (lf 810740299956912168) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747289283) (lf 1026940576169934934) (lf 117111747289283) (lf 117111747289283)) (node (lf 1076488969238724782) (lf 8781370837496880168982) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15302230155)))) (node (node (node (node (lf 548883) (lf 125356405587979) (lf 548883) (lf 548883)) (node (lf 14966579351) (lf 92367030386728) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1035947769116541018) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991351) (lf 1044931880639922198) (lf 991351) (lf 991351))) (node (node (lf 139275) (lf 981902375571374166) (lf 139275) (lf 139275)) (node (lf 2751766537) (lf 117659287879766) (lf 2751766537) (lf 2751766537)) (node (lf 6510223439) (lf 7674584199774221926408) (lf 6510223439) (lf 6510223439)) (node (lf 3244321) (lf 972874287273082912) (lf 3244321) (lf 3244321))) (node (node (lf 29139004497941) (lf 810731503863889944) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 1053968768722321460) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 7305604284502109274124) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440987) (lf 1044949473899970598) (lf 3440987) (lf 3440987))) (node (node (lf 119307817394313) (lf 125354795139100) (lf 119307817394313) (lf 119307817394313)) (node (lf 11584834533905444192282) (lf 128657490919496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 131407277777123) (lf 1044923084412551188) (lf 131407277777123) (lf 131407277777123)) (node (lf 125354795655196) (lf 127557845958726) (lf 125354795655196) (lf 125354795655196)))) (node (node (node (lf 4630618117) (lf 981884783653765174) (lf 4630618117) (lf 4630618117)) (node (lf 10805780625) (lf 128654135525416) (lf 10805780625) (lf 10805780625)) (node (lf 120410416455883) (lf 7674476113383164837896) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449862207) (lf 1044943975268007958) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302667) (lf 15704612960) (lf 1302667) (lf 1302667)) (node (lf 1044931881915941000) (lf 7896026217641687826484) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14698586323) (lf 7231979435594699227144) (lf 14698586323) (lf 14698586323)) (node (lf 3309873) (lf 8191246169420499304480) (lf 3309873) (lf 3309873))) (node (node (lf 810733705035423890) (lf 112160387366936) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12282388627) (lf 954863183003811894) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 7453250294686092181516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391859) (lf 1071975469979385898) (lf 3391859) (lf 3391859))) (node (node (lf 120407060603027) (lf 125354795335708) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 117661435363414) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 972881983049285652) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 92368305455144) (lf 130857454731374) (lf 92368305455144) (lf 92368305455144)))) (node (node (node (lf 79790579942186610048679940) (lf 954865381221548043) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 98967590600869) (lf 100067101442102) (lf 98967590600869) (lf 98967590600869)) (node (lf 112713566560397) (lf 6272568599774962565128) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293449) (lf 7305631313796454940698) (lf 3293449) (lf 3293449))) (node (node (lf 3288473609) (lf 702645112806801432) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 125356405751860) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551708356) (lf 8191291192222633558024) (lf 118761551708356) (lf 118761551708356)) (node (lf 3162431) (lf 972874287541518372) (lf 3162431) (lf 3162431))) (node (node (lf 118207768879251) (lf 981868289704280088) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 128658162761782) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610177982622) (lf 8781541968785162420236) (lf 122610177982622) (lf 122610177982622)) (node (lf 3473791) (lf 127557845778480) (lf 3473791) (lf 3473791))) (node (node (lf 10477894764999764770828) (lf 125355869667368) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13624713411) (lf 981901273442500692) (lf 13624713411) (lf 13624713411)) (node (lf 129207851638955) (lf 1044957169273520148) (lf 129207851638955) (lf 129207851638955)) (lf 13691617291))) (node (node (node (lf 1269899) (lf 15704612936) (lf 1269899) (lf 1269899)) (node (lf 127005875314855) (lf 116561924161620) (lf 127005875314855) (lf 127005875314855)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (node (lf 3227927) (lf 972886381498515482) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 112161730002968) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8043744285419708792884) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 7231790286609372577804) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162443) (lf 7674701309857208188966) (lf 3162443) (lf 3162443))) (node (node (lf 18143619768329) (lf 94568469954588) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691323417) (lf 1035930176930496570) (lf 3691323417) (lf 3691323417)) (node (lf 15772442819) (lf 972859992816402452) (lf 15772442819) (lf 15772442819)) (node (lf 1035911486239457304) (lf 1044943978355015748) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 4228128799) (lf 7896026211044618059816) (lf 4228128799) (lf 4228128799)) (node (lf 116561924366530) (lf 1035945568885276758) (lf 116561924366530) (lf 116561924366530)) (node (lf 909393) (lf 7453223278585886048278) (lf 909393) (lf 909393)) (lf 11543830648)))) (node (node (node (node (lf 1204359) (lf 128654941184052) (lf 1204359) (lf 1204359)) (node (lf 18143888220177) (lf 112161461305384) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453701) (lf 15301804128) (lf 44535120453701) (lf 44535120453701)) (node (lf 974951) (lf 972881983183503382) (lf 974951) (lf 974951))) (node (node (lf 253963) (lf 1035945568885194763) (lf 253963) (lf 253963)) (node (lf 128104447402149) (lf 15302230112) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396644407632502259728) (lf 7231871349203642138632) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162407) (lf 7305766425083811184672) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 819738701508034584) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390276241) (lf 1053944579600367670) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311374647448) (lf 6272613637970259607564) (lf 119311374647448) (lf 119311374647448)) (node (lf 3342687) (lf 1071975469710950438) (lf 3342687) (lf 3342687))) (node (node (lf 972861642219094152) (lf 125358017052700) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 102816351084699) (lf 126459138850888) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777095) (lf 972868788909555732) (lf 131407277777095) (lf 131407277777095)) (node (lf 85770967646236) (lf 8191291228506517274698) (lf 85770967646236) (lf 85770967646236)))) (node (node (node (lf 188423) (lf 125356539822091) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 128654135722024) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 5682263782215928414216) (lf 129207314784459) (lf 129207314784459)) (node (lf 210014103650366) (lf 8191291199919214952470) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1433735) (lf 15705342091) (lf 1433735) (lf 1433735)) (node (lf 1342104577880973322) (lf 8486322028001467220020) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14430134467) (lf 1044939576281907208) (lf 14430134467) (lf 14430134467)) (node (lf 3522869) (lf 8191291205416773091360) (lf 3522869) (lf 3522869))) (node (node (lf 954862087519273109) (lf 1026937273474252824) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3557072917) (lf 954863184614424630) (lf 3557072917) (lf 3557072917)) (node (lf 120410617757850) (lf 7231916387398939181068) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408249) (lf 7305793455477668479024) (lf 3408249) (lf 3408249))) (node (node (lf 120409073901723) (lf 128658162548764) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309471) (lf 13691191392) (lf 105015911309471) (lf 105015911309471)) (node (lf 9076870068535266164902) (lf 8191237155624174780436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 92368037216296))) (node (node (node (lf 79791760605869320014209030) (lf 128655343837242) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1368103) (lf 981884785868357686) (lf 1368103) (lf 1368103)) (node (lf 114362968260748) (lf 7305586267904576503816) (lf 114362968260748) (lf 114362968260748)) (node (lf 3244301) (lf 972868789312208922) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 6862945483724127797272) (lf 5436219409) (lf 5436219409)) (node (lf 96768634470564) (lf 954875283268862004) (lf 96768634470564) (lf 96768634470564)) (node (lf 118761551593620) (lf 127557845450760) (lf 118761551593620) (lf 118761551593620)) (node (lf 3350935) (lf 972886382169604132) (lf 3350935) (lf 3350935))) (node (node (lf 100615985488019) (lf 128658162515992) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642742935) (lf 125356808405050) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 1044949472155140108) (lf 53332689952801) (lf 53332689952801)) (node (lf 702645114081869848) (lf 7674728344649111994430) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 88521223397525) (lf 810740296735686696) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161600707) (lf 128657088315476) (lf 14161600707) (lf 14161600707)) (node (lf 129207784521898) (lf 972862191973908502) (lf 129207784521898) (lf 129207784521898)) (lf 117659288035414))) (node (node (node (lf 9887580933094851559428) (lf 126457528238091) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1035927981128999046) (lf 15302492332) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14966989007) (lf 1044919785072312328) (lf 14966989007) (lf 14966989007)) (node (lf 3162395) (lf 8781587012478017601562) (lf 3162395) (lf 3162395))) (node (node (lf 5570224147) (lf 128654404419608) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 963869284357554228) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 972858892767887372) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244369) (lf 8781505954281794551846) (lf 3244369) (lf 3244369))) (node (node (lf 2214797333) (lf 1026919681556381724) (lf 2214797333) (lf 2214797333)) (node (lf 8120606761) (lf 126457528238152) (lf 8120606761) (lf 8120606761)) (node (lf 128108474179749) (lf 6272586620770541846548) (lf 128108474179749) (lf 128108474179749)) (node (lf 756690508365234204) (lf 1044949475913236548) (lf 756690508365234204) (lf 756690508365234204))) (node (node (lf 6375596059) (lf 1053942379637555240) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 128658163023958) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 7010510428015306260502) (lf 974931) (lf 974931)) (lf 819754091852234763))))) (node (node (node (node (node (lf 155653) (lf 98965375221812) (lf 155653) (lf 155653)) (node (lf 10805829783) (lf 112161460912168) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 125358956085338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023635) (lf 6494019608349008805910) (lf 2023635) (lf 2023635))) (node (node (lf 112711552868493) (lf 116557293027412) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751782949) (lf 128657088938068) (lf 2751782949) (lf 2751782949)) (node (lf 14966972615) (lf 7231844327605877866504) (lf 14966972615) (lf 14966972615)) (node (lf 3326235) (lf 972868789714862112) (lf 3326235) (lf 3326235))) (node (node (lf 10403111059) (lf 7822230218754297856024) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 981883682867068980) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 972859992279531532) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490133) (lf 7674737338654227218470) (lf 3490133) (lf 3490133))) (node (node (lf 119307280507029) (lf 8043600157037493141532) (lf 119307280507029) (lf 119307280507029)) (node (lf 1405189058061467672) (lf 116556286296136) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 127558718357668) (lf 6125039689778361270292) (lf 127558718357668) (lf 127558718357668)) (node (lf 819740903416971292) (lf 7674755370644922777670) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 106662426919046) (lf 100064618414134) (lf 106662426919046) (lf 106662426919046)) (node (lf 10625756950164750401552) (lf 963862687287787560) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1477220814650114056) (lf 15705342072) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7986667575) (lf 7674728322658879438870) (lf 7986667575) (lf 7986667575))) (node (node (lf 647215) (lf 119855828107354) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 15302230136) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027440272) (lf 7674611221371986198536) (lf 14027440272) (lf 14027440272)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247))) (node (node (lf 99516339626131) (lf 954846689523990552) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 125356539969590) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 7674638261661448142890) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 50031738740763) (lf 50031738740763)) (node (lf 855786745484361882) (lf 15704457288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 131407143526599) (lf 8781415872393642328084) (lf 131407143526599) (lf 131407143526599)) (node (lf 810740300963545128) (lf 999917878491463760) (lf 810740300963545128) (lf 810740300963545128)))) (node (node (node (lf 1368199) (lf 128655074705419) (lf 1368199) (lf 1368199)) (node (lf 1315079681179164706) (lf 963869287847215156) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8043708269824413548682) (lf 7674512142180183867400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3350935) (lf 1071975468637208598) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 126453166309478) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167055019) (lf 1053944579466149940) (lf 129205167055019) (lf 129205167055019)) (node (lf 186922681647172) (lf 7674737322161552801800) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277113) (lf 1071975469308297248) (lf 3277113) (lf 3277113))) (node (node (lf 84022336846697872777953286) (lf 963853889584152600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 99517749035156) (lf 1026940574022451254) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510338135) (lf 8781442889593360089100) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 972886382974910512) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 819749701456150568) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1450145) (lf 126457528385638) (lf 1450145) (lf 1450145)) (node (lf 128108541542568) (lf 8781541973183208931348) (lf 128108541542568) (lf 128108541542568)) (lf 128654135877672))) (node (node (node (lf 92369178402950) (lf 117656804573256) (lf 92369178402950) (lf 92369178402950)) (node (lf 88858040197222780681601030) (lf 102266125090874) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 1044917586049024008) (lf 5436465223) (lf 5436465223)) (node (lf 3260687) (lf 7231979445490303877146) (lf 3260687) (lf 3260687))) (node (node (lf 10805715081) (lf 1026913084218081304) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 112162266611764) (lf 3288719403) (lf 3288719403)) (node (lf 12618104422856248672278) (lf 5682263784414951669772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211591) (lf 1071975469576732708) (lf 3211591) (lf 3211591))) (node (node (lf 7896026202252887867526) (lf 756690505747988508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107989974220161190) (lf 954865383637680186) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1859683) (lf 1044957168736649228) (lf 1859683) (lf 1859683)) (node (lf 819738704125280280) (lf 972891881472655422) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 87971467575444) (lf 810740298346299432) (lf 87971467575444) (lf 87971467575444)) (node (lf 1613893) (lf 1035944470581657684) (lf 1613893) (lf 1613893)) (node (lf 131407411994799) (lf 7674566193072293806102) (lf 131407411994799) (lf 131407411994799)) (lf 11543863392)))) (node (node (node (node (lf 286731) (lf 981883683873701940) (lf 286731) (lf 286731)) (node (lf 12819095707) (lf 92365419773992) (lf 12819095707) (lf 12819095707)) (node (lf 127008023044291) (lf 1035953273251348570) (lf 127008023044291) (lf 127008023044291)) (node (lf 1728691) (lf 7305703369191469744150) (lf 1728691) (lf 1728691))) (node (node (lf 918828891648401546) (lf 128657088217099) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2751782921) (lf 125358688272470) (lf 2751782921) (lf 2751782921)) (node (lf 1712209) (lf 1044923083607244808) (lf 1712209) (lf 1712209)) (node (lf 3522845) (lf 7010555469509138186272) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 1026919681287946264) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 98964100350004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061571222) (lf 6272586616372495335436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490135) (lf 972888581327110182) (lf 3490135) (lf 3490135))) (node (node (lf 88520954912905) (lf 819740902141902876) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414164371814629402) (lf 117655797940296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219142) (lf 7305631310497920057364) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 981870490002604060) (lf 1044949476047454278) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 4630585349) (lf 954863185889493046) (lf 4630585349) (lf 4630585349)) (node (lf 88521223381137) (lf 981877085797302312) (lf 88521223381137) (lf 88521223381137)) (node (lf 1486237360290619402) (lf 5903588682303826657288) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 135805122822326) (lf 7674737329858134196246) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1302673) (lf 126452897726560) (lf 1302673) (lf 1302673)) (node (lf 1044931881915957412) (lf 819754093060210740) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 6107603027) (lf 7674638242969750470664) (lf 6107603027) (lf 6107603027)) (node (lf 3178801) (lf 8781532972581023940640) (lf 3178801) (lf 3178801))) (node (node (lf 117108525703317) (lf 1035911484024619032) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550840499) (lf 128656552149046) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 1044926382410612748) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457393) (lf 972891880130478122) (lf 3457393) (lf 3457393))) (node (node (lf 102815008792731) (lf 981870487116922908) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 981902380201885782) (lf 4228341791) (lf 4228341791)) (node (lf 135805726941351) (lf 972874286467776532) (lf 135805726941351) (lf 135805726941351)) (node (lf 819747500486737960) (lf 8781650092559614853200) (lf 819747500486737960) (lf 819747500486737960)))) (node (node (node (lf 40133852274697) (lf 102263910105146) (lf 40133852274697) (lf 40133852274697)) (node (lf 125905692598437) (lf 1035926881885274164) (lf 125905692598437) (lf 125905692598437)) (node (lf 8634058124478159274122) (lf 5903633718300100444168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3211529) (lf 6272613645666841002010) (lf 3211529) (lf 3211529))) (node (node (lf 3288473613) (lf 918820096091324440) (lf 3288473613) (lf 3288473613)) (node (lf 1053944578930204810) (lf 963869282075738164) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 119311307530437) (lf 7674755336560062316552) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440955) (lf 7674593222366639472676) (lf 3440955) (lf 3440955))) (node (node (lf 84023517546408279781031942) (lf 981868288093667352) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 125356540166198) (lf 4228309015) (lf 4228309015)) (node (lf 122610245099679) (lf 8781532961585907662860) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 8191291214212866113584) (lf 3383707) (lf 3383707))) (node (node (lf 18143888236557) (lf 963864889532268584) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8486466160781729382484) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 999917874464931860) (lf 131407411962059) (lf 131407411962059)) (lf 100067101958198))) (node (node (node (lf 352267) (lf 15301959752) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 126455380754504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 6125012661583527231496) (lf 6375989323) (lf 6375989323)) (node (lf 3227925) (lf 8191210137324945391642) (lf 3227925) (lf 3227925))) (node (node (lf 14027071633) (lf 810742501127651352) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748119) (lf 6272559594774731063308) (lf 119311441748119) (lf 119311441748119)) (node (lf 3342663) (lf 7674638259462424887334) (lf 3342663) (lf 3342663))) (node (node (lf 18143619768341) (lf 810742501396086812) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421737) (lf 102262635233338) (lf 3691421737) (lf 3691421737)) (node (lf 15369789635) (lf 6493929535256949604372) (lf 15369789635) (lf 15369789635)) (node (lf 963853892201398296) (lf 127557845893182) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 1302559) (lf 819747495990444072) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 8486484176279750525014) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407344681134) (lf 6125057705276382412822) (lf 131407344681134) (lf 131407344681134)) (lf 126455380754443)))) (node (node (node (node (lf 548899) (lf 1035926879402246196) (lf 548899) (lf 548899)) (node (lf 14966841503) (lf 112161461108776) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575395639430) (lf 128657491165274) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121147495) (lf 8781442895090918227990) (lf 8121147495) (lf 8121147495))) (node (node (lf 253969) (lf 117656804655190) (lf 253969) (lf 253969)) (node (lf 3288670217) (lf 1035947772606201946) (lf 3288670217) (lf 3288670217)) (node (lf 6510223433) (lf 972867688592605192) (lf 6510223433) (lf 6510223433)) (node (lf 3277089) (lf 1044931881311010848) (lf 3277089) (lf 3277089))) (node (node (lf 46731190542357) (lf 819738699897421848) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 1035926878395613236) (lf 11879702701) (lf 11879702701)) (node (lf 119311441764505) (lf 7674539165976971395084) (lf 119311441764505) (lf 119311441764505)) (node (lf 3490139) (lf 8781587019075087368230) (lf 3490139) (lf 3490139))) (node (node (lf 720660063086346376) (lf 85769960620060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 119854821228616) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608643271) (lf 8781370836397368541204) (lf 128108608643271) (lf 128108608643271)) (node (lf 1035913685262712860) (lf 1071975471858434118) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 2483200005) (lf 100064618610742) (lf 2483200005) (lf 2483200005)) (node (lf 725166411895472272) (lf 92367030583336) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509478091) (lf 972854494452875272) (lf 129206509478091) (lf 129206509478091)) (node (lf 210014640652382) (lf 8781541974282720559126) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1433739) (lf 9060679776) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 14295916739) (lf 7305766411889671651336) (lf 14295916739) (lf 14295916739)) (node (lf 3375413) (lf 1044943975939096608) (lf 3375413) (lf 3375413))) (node (node (lf 954848893111279762) (lf 125358017019928) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824083) (lf 1026937275487518774) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244874) (lf 7674611223571009454092) (lf 122060489244874) (lf 122060489244874)) (node (lf 3424627) (lf 1071984266072408106) (lf 3424627) (lf 3424627))) (node (node (lf 120409073885339) (lf 1035913683048071196) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 119860458422362) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 1044939577087213588) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 112161461461032) (lf 1071984269562069086) (lf 112161461461032) (lf 112161461461032)))) (node (node (node (lf 79791760533807327459983364) (lf 963872583899070522) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125355869667493) (lf 112162401255478) (lf 125355869667493) (lf 125355869667493)) (node (lf 114912724033677) (lf 6493929528659879837704) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326217) (lf 972865490777276442) (lf 3326217) (lf 3326217))) (node (node (lf 5435957257) (lf 774711505085333528) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 1035926877187407924) (lf 95119232770189) (lf 95119232770189)) (node (lf 118761551708308) (lf 1044949471886704648) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244351) (lf 1044931881579446308) (lf 3244351) (lf 3244351))) (node (node (lf 100615985504407) (lf 125354526900248) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015642841255) (lf 125356540362806) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177917086) (lf 7674755338759085572108) (lf 122610177917086) (lf 122610177917086)) (node (lf 3506559) (lf 1071975470382039088) (lf 3506559) (lf 3506559))) (node (node (lf 1279039888305635348) (lf 128654404550696) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 1053962173799940180) (lf 14161584323) (lf 14161584323)) (node (lf 130857656139978) (lf 1071984264596013076) (lf 130857656139978) (lf 130857656139978)) (lf 116559776374868))) (node (node (node (lf 1400971) (lf 9060679752) (lf 1400971) (lf 1400971)) (node (lf 127005875364007) (lf 117661435789398) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449862223) (lf 7674539163777948139528) (lf 7449862223) (lf 7449862223)) (node (lf 3277079) (lf 8191246166121964421146) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 954857689203769368) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 963869282746941492) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195211) (lf 972881984257245222) (lf 3195211) (lf 3195211))) (node (node (lf 2214797335) (lf 6715425576528734748700) (lf 2214797335) (lf 2214797335)) (node (lf 8120623145) (lf 128655343681594) (lf 8120623145) (lf 8120623145)) (node (lf 1053968771944571074) (lf 1044917586854330388) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 1035911484024225803) (lf 1044946177378304068) (lf 1035911484024225803) (lf 1035911484024225803))) (node (node (lf 6375612447) (lf 8043600163634562908200) (lf 6375612447) (lf 6375612447)) (node (lf 125358017388738) (lf 128657222533206) (lf 125358017388738) (lf 125358017388738)) (node (lf 7449747505) (lf 7674584207470803320854) (lf 7449747505) (lf 7449747505)) (lf 11543707659)))) (node (node (node (node (lf 1597575) (lf 98965107179572) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 1026937274547994664) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 128658296324192) (lf 40136939708425) (lf 40136939708425)) (node (lf 974935) (lf 8191210135125922136086) (lf 974935) (lf 974935))) (node (node (lf 385035) (lf 117656804851798) (lf 385035) (lf 385035)) (node (lf 97318121824393) (lf 126455380754528) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027440332) (lf 7305658325498614562824) (lf 14027440332) (lf 14027440332)) (node (lf 3211559) (lf 7674701306558673305632) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 1026920780799590424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686289) (lf 112162400436278) (lf 11879686289) (lf 11879686289)) (node (lf 119311374647448) (lf 6493974566855176880140) (lf 119311374647448) (lf 119311374647448)) (node (lf 3375457) (lf 1044957170481479718) (lf 3375457) (lf 3375457))) (node (node (lf 972865490711134344) (lf 128656551936028) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155454634) (lf 15705342024) (lf 104466155454634) (lf 104466155454634)) (node (lf 131407277777063) (lf 1044926382947483668) (lf 131407277777063) (lf 131407277777063)) (node (lf 85769960259595) (lf 1044949476315889738) (lf 85769960259595) (lf 85769960259595)))) (node (node (node (lf 319495) (lf 125356540518454) (lf 319495) (lf 319495)) (node (lf 3422871587) (lf 819754099771097140) (lf 3422871587) (lf 3422871587)) (node (lf 120410416439491) (lf 5903624711100845686792) (lf 120410416439491) (lf 120410416439491)) (node (lf 3187075) (lf 1044949472826228758) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 15301804043) (lf 1695879) (lf 1695879)) (node (lf 10994520702000933650442) (lf 1053942380442861620) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430134419) (lf 8781505937789120135176) (lf 14430134419) (lf 14430134419)) (node (lf 3424567) (lf 1044949473497317408) (lf 3424567) (lf 3424567))) (node (node (lf 1237015) (lf 8486457120597125791768) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 8043744286519220420662) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999919527894007962) (lf 7305703363693911605260) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424633) (lf 7674728336952530599984) (lf 3424633) (lf 3424633))) (node (node (lf 120409073868947) (lf 125354795532316) (lf 120409073868947) (lf 120409073868947)) (node (lf 860289795624386718) (lf 126459139686502) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9076870067985174806694) (lf 8781532965983954173972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 125355600961576))) (node (node (node (lf 92919001391241) (lf 102263642062906) (lf 92919001391241) (lf 92919001391241)) (node (lf 30239724216359) (lf 100067101638710) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713499443340) (lf 7453160220494521352200) (lf 112713499443340) (lf 112713499443340)) (node (lf 3260685) (lf 1044926383350136858) (lf 3260685) (lf 3260685))) (node (node (lf 9731940489) (lf 756688305114120216) (lf 9731940489) (lf 9731940489)) (node (lf 96768634470540) (lf 981896881033134132) (lf 96768634470540) (lf 96768634470540)) (node (lf 1761367) (lf 1071975467697684488) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 1044943976207532068) (lf 3547567) (lf 3547567))) (node (node (lf 118209782145171) (lf 125354527096856) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 102262635036730) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818512) (lf 8781587004781436207116) (lf 193520556818512) (lf 193520556818512)) (node (lf 756688309341978648) (lf 7674737351848366751806) (lf 756688309341978648) (lf 756688309341978648))) (node (node (lf 88521223397517) (lf 918833291304796200) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235342531) (lf 116556286394452) (lf 15235342531) (lf 15235342531)) (node (lf 1071985919098699946) (lf 8781343815899115896854) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 119858310889483))) (node (node (node (lf 9887580933094851559428) (lf 15705145355) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8486322024707362447494) (lf 126457528811622) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040730831) (lf 8781343808202534502408) (lf 16040730831) (lf 16040730831)) (node (lf 3195163) (lf 999917874867585050) (lf 3195163) (lf 3195163))) (node (node (lf 10134659219) (lf 94568201519128) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 981883681256456244) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 8191020978444014092300) (lf 122609976631447) (lf 122609976631447)) (node (lf 3342673) (lf 7305793449980110340134) (lf 3342673) (lf 3342673))) (node (node (lf 1677893641) (lf 8486313007608072929308) (lf 1677893641) (lf 1677893641)) (node (lf 8120606745) (lf 15705145416) (lf 8120606745) (lf 8120606745)) (node (lf 127558718603460) (lf 7010456383720266088468) (lf 127558718603460) (lf 127558718603460)) (node (lf 94568470110236) (lf 999917877686157380) (lf 94568470110236) (lf 94568470110236))) (node (node (lf 4228112407) (lf 819747499211669544) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 125358687846486) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 7674593214670058078230) (lf 811091) (lf 811091)) (lf 819754097556504628))))) (node (node (node (node (node (lf 286725) (lf 112162266054667) (lf 286725) (lf 286725)) (node (lf 12819112095) (lf 954855485617012776) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 1035947767908532314) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 8781415873493153955862) (lf 2023603) (lf 2023603))) (node (node (lf 112711552966797) (lf 125358553751636) (lf 112711552966797) (lf 112711552966797)) (node (lf 22542605918217) (lf 116559776251988) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 7305631303900850290696) (lf 16040714439) (lf 16040714439)) (node (lf 3375389) (lf 1044926383752790048) (lf 3375389) (lf 3375389))) (node (node (lf 12013723795) (lf 7896017195049270280216) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 125356405948468) (lf 12819226791) (lf 12819226791)) (node (lf 135804116066455) (lf 1044917586317459468) (lf 135804116066455) (lf 135804116066455)) (node (lf 3539285) (lf 972886382303821862) (lf 3539285) (lf 3539285))) (node (node (lf 88520954929289) (lf 819740900531290140) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 981902372551442504) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 6272613642368306118676) (lf 1892455) (lf 1892455)) (node (lf 837755296490422283) (lf 8191264204709729747014) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 872488965) (lf 100064886849590) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 1026940573082927144) (lf 88521357631641) (lf 88521357631641)) (node (lf 1477224663142137864) (lf 128658296471654) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781975) (lf 972885281718435862) (lf 16577781975) (lf 16577781975))) (node (node (lf 81605370723245044590002182) (lf 119854821228555) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104447385737) (lf 128658296897638) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027423888) (lf 1044928581165465608) (lf 14027423888) (lf 14027423888)) (node (lf 3162411) (lf 972885282389524512) (lf 3162411) (lf 3162411))) (node (node (lf 117108525670547) (lf 963853888912949272) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 128655074852918) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 972865489837752332) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3539297) (lf 972874287944171562) (lf 3539297) (lf 3539297))) (node (node (lf 85231410240267290920763402) (lf 954848890963263516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 125358554316884) (lf 1564735) (lf 1564735)) (node (lf 131407143526567) (lf 7010555462912068419604) (lf 131407143526567) (lf 131407143526567)) (node (lf 810740301231980584) (lf 127557846040656) (lf 810740301231980584) (lf 810740301231980584)))) (node (node (node (lf 1630343) (lf 100064618807350) (lf 1630343) (lf 1630343)) (node (lf 1315073083908046852) (lf 981883686356729908) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8634004080183119200394) (lf 972858892499451912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3482023) (lf 1044957169407737878) (lf 3482023) (lf 3482023))) (node (node (lf 1187857) (lf 15704457227) (lf 1187857) (lf 1187857)) (node (lf 837765199746654346) (lf 837768494790950964) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 186922681647124) (lf 972886380290555912) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309881) (lf 1044957170078826528) (lf 3309881) (lf 3309881))) (node (node (lf 84023517438318590189256710) (lf 1026938372985896984) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148048020) (lf 8486484158687564480566) (lf 12148048020) (lf 12148048020)) (node (lf 6376087639) (lf 972881982512414732) (lf 6376087639) (lf 6376087639)) (node (lf 3219847) (lf 1044943977012838448) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539877081226) (lf 94569274867752) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12752126112) (lf 15705145464) (lf 12752126112) (lf 12752126112)) (node (lf 128108541542568) (lf 972891878654083092) (lf 128108541542568) (lf 128108541542568)) (lf 92368037412904))) (node (node (node (lf 1138699) (lf 119856096297032) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 117659287601224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 8781325793804024987656) (lf 6376005711) (lf 6376005711)) (node (lf 3293455) (lf 7305766421785276301338) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 8486258962213521129496) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 7896161325630509187124) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419007622332438) (lf 5903624713299868942348) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227975) (lf 1071984265669754916) (lf 3227975) (lf 3227975))) (node (node (lf 7896026205551489900678) (lf 1026913084486516764) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1107989974220161174) (lf 963872582892437562) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6913024035) (lf 1071984264059142156) (lf 6913024035) (lf 6913024035)) (node (lf 819738704393715736) (lf 1044949475510583358) (lf 819738704393715736) (lf 819738704393715736))) (node (node (lf 87971467575436) (lf 1026919682361688104) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734143692805) (lf 128657088512084) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407344877774) (lf 972865490508840982) (lf 131407344877774) (lf 131407344877774)) (lf 15302230151)))) (node (node (node (node (lf 548875) (lf 981883684142137396) (lf 548875) (lf 548875)) (node (lf 14966579355) (lf 125355600445480) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 128658163056730) (lf 127008023109831) (lf 127008023109831)) (node (lf 135255098540210) (lf 7674638250666331865110) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7527046286980976582794) (lf 116557293224020) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288670245) (lf 1035945573582946390) (lf 3288670245) (lf 3288670245)) (node (lf 53331750412361) (lf 6125057697579801018376) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178785) (lf 7231916398394055458848) (lf 3178785) (lf 3178785))) (node (node (lf 7748434236364146507923) (lf 8486313005409049673752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 128658162745396) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 7010456379322219577356) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359067) (lf 972891879862042662) (lf 3359067) (lf 3359067))) (node (node (lf 119307817394325) (lf 837755300651417628) (lf 119307817394325) (lf 119307817394325)) (node (lf 1414164371814563866) (lf 119853210615880) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400242012121219110) (lf 7674566191972782178324) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 85768349646859) (lf 8781587036667273412678) (lf 85768349646859) (lf 85768349646859)))) (node (node (node (lf 1409392645) (lf 963870384875814966) (lf 1409392645) (lf 1409392645)) (node (lf 10805813401) (lf 125355600642088) (lf 10805813401) (lf 10805813401)) (node (lf 12175256455500754599946) (lf 7231754255613330292744) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 25233924214) (lf 972886381230080022) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433745) (lf 126450683084811) (lf 1433745) (lf 1433745)) (node (lf 1044928033423917192) (lf 918834391621746740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6107619411) (lf 972874285662470152) (lf 6107619411) (lf 6107619411)) (node (lf 3211569) (lf 7674737335355692335136) (lf 3211569) (lf 3211569))) (node (node (lf 117110136316053) (lf 128653061586968) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 112162400829494) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 6494019602851450667020) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 999917875941326890) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 1026940572277620764) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 117661435166806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143297191) (lf 1044931880505704468) (lf 131407143297191) (lf 131407143297191)) (node (lf 92368037019688) (lf 1071984268622544976) (lf 92368037019688) (lf 92368037019688)))) (node (node (node (lf 40134926016521) (lf 112162668757003) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229469349) (lf 128654941454388) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912724082885) (lf 6051207670890045292552) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227913) (lf 7010483408616565243930) (lf 3227913) (lf 3227913))) (node (node (lf 5435957261) (lf 1026906487148216344) (lf 5435957261) (lf 5435957261)) (node (lf 1053944579064422538) (lf 981883680853655604) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 117112149942421) (lf 1044946173351772168) (lf 117112149942421) (lf 117112149942421)) (node (lf 3506491) (lf 972868789983297572) (lf 3506491) (lf 3506491))) (node (node (lf 87421443301523) (lf 1026940572009185304) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691307031) (lf 128655075049526) (lf 3691307031) (lf 3691307031)) (node (lf 122610177982670) (lf 7674737324360576057356) (lf 122610177982670) (lf 122610177982670)) (node (lf 3408255) (lf 1044949474571059248) (lf 3408255) (lf 3408255))) (node (node (lf 15944730714125) (lf 981879288041783336) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1053959974776651860) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 127557845549076) (lf 131407411962027) (lf 131407411962027)) (lf 100067101990966))) (node (node (node (lf 614411) (lf 126452897726536) (lf 614411) (lf 614411)) (node (lf 100617059377319) (lf 15704883272) (lf 100617059377319) (lf 100617059377319)) (node (lf 7449731147) (lf 6272586614173472079880) (lf 7449731147) (lf 7449731147)) (node (lf 3162391) (lf 972885281986871322) (lf 3162391) (lf 3162391))) (node (node (lf 14027202705) (lf 819749700382408728) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 1053958873117524020) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 6493920523659648335884) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457353) (lf 972874287675736102) (lf 3457353) (lf 3457353))) (node (node (lf 13745439023113) (lf 954857689472204828) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421721) (lf 128658162794554) (lf 3691421721) (lf 3691421721)) (node (lf 15772475619) (lf 7305586274501646270484) (lf 15772475619) (lf 15772475619)) (node (lf 981868290710913048) (lf 1071975471321563198) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 2214846491) (lf 918834390816440360) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 981902374564741206) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407076245678) (lf 7010501420816051503126) (lf 131407076245678) (lf 131407076245678)) (lf 15704883335)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035926877187244043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 125358017151016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442438) (lf 126459138850912) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121147479) (lf 7305766419586253045782) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 125358687969366) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 128657491591258) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750363153) (lf 1044925282630533128) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195173) (lf 8781442900588476366880) (lf 3195173) (lf 3195173))) (node (node (lf 46732801155093) (lf 918834389742698520) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 128654941028404) (lf 11879702697) (lf 11879702697)) (node (lf 14564376788) (lf 972862191302819852) (lf 14564376788) (lf 14564376788)) (node (lf 3539291) (lf 999917875672891430) (lf 3539291) (lf 3539291))) (node (node (lf 7969714099905612644488) (lf 963882480913006620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911276699) (lf 15301607496) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643239) (lf 972867689397911572) (lf 128108608643239) (lf 128108608643239)) (node (lf 1035913683047514123) (lf 1044957172628963398) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 4630683653) (lf 100064887046198) (lf 4630683653) (lf 4630683653)) (node (lf 2617548835) (lf 128658162647080) (lf 2617548835) (lf 2617548835)) (node (lf 120410282221763) (lf 1044912088490803208) (lf 120410282221763) (lf 120410282221763)) (node (lf 210014640652350) (lf 7674755344256643710998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1695883) (lf 8053850123) (lf 1695883) (lf 1695883)) (node (lf 10994520702000933650442) (lf 819754094670823476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916691) (lf 7674701293364533772296) (lf 14295916691) (lf 14295916691)) (node (lf 3391797) (lf 8781541979780278698016) (lf 3391797) (lf 3391797))) (node (node (lf 954862087250813074) (lf 112160387563544) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 837769598330101906) (lf 8486457137089800208438) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 122060489244826) (lf 8781415867995595816972) (lf 122060489244826) (lf 122060489244826)) (node (lf 3252619) (lf 972881984928333872) (lf 3252619) (lf 3252619))) (node (node (lf 102815008776339) (lf 128653330219036) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292335) (lf 119860458618970) (lf 12819292335) (lf 12819292335)) (node (lf 8781695141208057757862) (lf 7305793440084505690132) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 954855489039663144))) (node (node (node (lf 79791760605864921497911300) (lf 1035930175722176523) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125356406538405) (lf 954863188104085558) (lf 125356406538405) (lf 125356406538405)) (node (lf 114362968260804) (lf 7010438362724686807048) (lf 114362968260804) (lf 114362968260804)) (node (lf 3178765) (lf 8781370839695903424538) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 6641584554839210524696) (lf 3288604689) (lf 3288604689)) (node (lf 97318390243469) (lf 128654940635188) (lf 97318390243469) (lf 97318390243469)) (node (lf 972894631594852500) (lf 8781587002582412951560) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277119) (lf 1044939578160955428) (lf 3277119) (lf 3277119))) (node (node (lf 118208171548823) (lf 128653061783576) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642841239) (lf 1035927977907241014) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609909481630) (lf 972891878117212172) (lf 122609909481630) (lf 122609909481630)) (node (lf 3539327) (lf 1071984266475061296) (lf 3539327) (lf 3539327))) (node (node (lf 1279038238836817932) (lf 94569275260968) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 125358553432148) (lf 15235326147) (lf 15235326147)) (node (lf 130857656139946) (lf 5903651740395191353366) (lf 130857656139946) (lf 130857656139946)) (lf 116559776407636))) (node (node (node (lf 1663115) (lf 9329115208) (lf 1663115) (lf 1663115)) (node (lf 819750800968704134) (lf 119860459044954) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448523) (lf 972862191034384392) (lf 14027448523) (lf 14027448523)) (node (lf 3293463) (lf 972891879056736282) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 94568201322520) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 1026938374864945204) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 7453151215494289850380) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244363) (lf 8191210143922015158310) (lf 3244363) (lf 3244363))) (node (node (lf 1677910025) (lf 8043591149838238384156) (lf 1677910025) (lf 1677910025)) (node (lf 8120623129) (lf 119860458373192) (lf 8120623129) (lf 8120623129)) (node (lf 128108474425541) (lf 8781325800401094754324) (lf 128108474425541) (lf 128108474425541)) (node (lf 128653062135832) (lf 972891881875308612) (lf 128653062135832) (lf 128653062135832))) (node (node (lf 2080595991) (lf 819747497601056808) (lf 2080595991) (lf 2080595991)) (node (lf 125358554259650) (lf 117655798022230) (lf 125358554259650) (lf 125358554259650)) (node (lf 663601) (lf 1044925283570057238) (lf 663601) (lf 663601)) (lf 11543863416)))) (node (node (node (node (lf 1204363) (lf 98964099989515) (lf 1204363) (lf 1204363)) (node (lf 10625473221738958618640) (lf 954855488033030184) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 44535120453641) (lf 126451891093600) (lf 44535120453641) (lf 44535120453641)) (node (lf 974903) (lf 1044939577221431318) (lf 974903) (lf 974903))) (node (node (lf 385031) (lf 119856096346202) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 15704883296) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912791199888) (lf 7674593206973476683784) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227943) (lf 972881983854592032) (lf 3227943) (lf 3227943))) (node (node (lf 86321931657363) (lf 1053942378563813400) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879653521) (lf 954863182198407222) (lf 11879653521) (lf 11879653521)) (node (lf 14564376728) (lf 7010483400919983849484) (lf 14564376728) (lf 14564376728)) (node (lf 3408225) (lf 1071984265803972646) (lf 3408225) (lf 3408225))) (node (node (lf 972865490711117960) (lf 112160655999004) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454618) (lf 15301804104) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805324288199) (lf 8781397857995132813332) (lf 135805324288199) (lf 135805324288199)) (node (lf 85771236081692) (lf 8781587038866296668234) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 6644097059) (lf 98967589814324) (lf 6644097059) (lf 6644097059)) (node (lf 129206509461699) (lf 6272559592575707807752) (lf 129206509461699) (lf 129206509461699)) (node (lf 3195139) (lf 8781587010278994346006) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 15301959800) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 819754096281436212) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 972885280778911752) (lf 14698569923) (lf 14698569923)) (node (lf 3178809) (lf 8781587015776552484896) (lf 3178809) (lf 3178809))) (node (node (lf 30238650343447) (lf 1053958871238475800) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 1053959972763385910) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7674638245168773726220) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 972885283463266352) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 1035913684256079900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819243169) (lf 15705342156) (lf 12819243169) (lf 12819243169)) (node (lf 128108608659625) (lf 7674737328758622568468) (lf 128108608659625) (lf 128108608659625)) (lf 125355600994344))) (node (node (node (lf 756688309946753158) (lf 102262634921995) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 56628003282983) (lf 125356540788790) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968211596) (lf 7674521149379438624776) (lf 114362968211596) (lf 114362968211596)) (node (lf 3162383) (lf 6494019610548032061466) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 7822176175558769311768) (lf 10805715085) (lf 10805715085)) (node (lf 95119165653132) (lf 112162266415156) (lf 95119165653132) (lf 95119165653132)) (node (lf 47834326425623) (lf 1044957168468213768) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195205) (lf 972891879727824932) (lf 3195205) (lf 3195205))) (node (node (lf 118209782210711) (lf 128653061980184) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 125358017298490) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556818464) (lf 999917873928060940) (lf 193520556818464) (lf 193520556818464)) (node (lf 94568201642008) (lf 972886383914434622) (lf 94568201642008) (lf 94568201642008))) (node (node (lf 86322065875085) (lf 7822230227550390878248) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 128658163007572) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 6125039690877872898070) (lf 1957999) (lf 1957999)) (lf 119858311290970))) (node (node (node (lf 1206973497100812292) (lf 15705145483) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1035927981531652230) (lf 15705145516) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893198023) (lf 6051252706886319079432) (lf 13893198023) (lf 13893198023)) (node (lf 3244315) (lf 127557845598234) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 6715425574329711493144) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1026940573888233524) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 1044916486805815308) (lf 118211661586583) (lf 118211661586583)) (node (lf 3375445) (lf 7674728331454972461094) (lf 3375445) (lf 3375445))) (node (node (lf 2214797321) (lf 1053941279320604700) (lf 2214797321) (lf 2214797321)) (node (lf 8120508441) (lf 13691191368) (lf 8120508441) (lf 8120508441)) (node (lf 127558718603428) (lf 7231817312605183361044) (lf 127558718603428) (lf 127558718603428)) (node (lf 810733703893778460) (lf 127557845942340) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 6375596055) (lf 837761894499958824) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 1053968771004022870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 679987) (lf 972868789043773462) (lf 679987) (lf 679987)) (lf 837768495797583924))))) (node (node (node (node (node (lf 548869) (lf 954862086109429812) (lf 548869) (lf 548869)) (node (lf 14966595743) (lf 963862685005971496) (lf 14966595743) (lf 14966595743)) (node (lf 118211393151171) (lf 128657490968666) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859795) (lf 7010555464011580047382) (lf 1859795) (lf 1859795))) (node (node (lf 774704907479523466) (lf 1035944471588290644) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288670247) (lf 981902378054402134) (lf 3288670247) (lf 3288670247)) (node (lf 16040845519) (lf 7674566185375712411656) (lf 16040845519) (lf 16040845519)) (node (lf 3391773) (lf 6494019613846566944800) (lf 3391773) (lf 3391773))) (node (node (lf 14161207443) (lf 8043591147639215128600) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1035926877187604532) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571270) (lf 8781325796003048243212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063))) (node (node (lf 119307817394327) (lf 1026920781068025884) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 117654187327560) (lf 34638576050203) (lf 34638576050203)) (node (lf 56631493189671) (lf 7010483405318030360596) (lf 56631493189671) (lf 56631493189671)) (node (lf 85771235688476) (lf 972891882009526342) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 1409359877) (lf 112162400952374) (lf 1409359877) (lf 1409359877)) (node (lf 10805829789) (lf 8486484150990983086120) (lf 10805829789) (lf 10805829789)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 8191237156723686408214) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187979) (lf 119856096542810) (lf 1187979) (lf 1187979)) (node (lf 128104984289417) (lf 126455380901990) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728595) (lf 7231916385199915925512) (lf 1728595) (lf 1728595)) (node (lf 3195179) (lf 8191237162221244547104) (lf 3195179) (lf 3195179))) (node (node (lf 117110136283283) (lf 83569326751768) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 100063611781174) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275482) (lf 8781370831999322030092) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457383) (lf 7674728333653995716650) (lf 3457383) (lf 3457383))) (node (node (lf 85232590831888008332066826) (lf 963856088607408156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 128657089200212) (lf 34638576148511) (lf 34638576148511)) (node (lf 127008828350631) (lf 7231916391796985692180) (lf 127008828350631) (lf 127008828350631)) (node (lf 819747500218302504) (lf 1071975472529522768) (lf 819747500218302504) (lf 819747500218302504)))) (node (node (node (lf 1122313) (lf 100063611633675) (lf 1122313) (lf 1122313)) (node (lf 1315079681179164676) (lf 98967590010932) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 8634058124478226456714) (lf 1044916486537379848) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3514795) (lf 1071984264730230806) (lf 3514795) (lf 3514795))) (node (node (lf 1140957193) (lf 15704612984) (lf 1140957193) (lf 1140957193)) (node (lf 1053937981860438154) (lf 112162266218548) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1531270608053633044) (lf 8191246156226359771144) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035))) (node (node (lf 84023517546404981246148614) (lf 1053959970750119960) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 1053962171786674230) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 1044939576550342668) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3416479) (lf 972888581998198832) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 112161730134056) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 8043744303011894837332) (lf 1597507) (lf 1597507)) (node (lf 15638249640) (lf 1044949472692011028) (lf 15638249640) (lf 15638249640)) (lf 92368305848360))) (node (node (node (lf 106507) (lf 9328918600) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 11543511112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (node (lf 3326223) (lf 7674701303260138422298) (lf 3326223) (lf 3326223))) (node (node (lf 14026940553) (lf 1053934681982304280) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 954862083492184116) (lf 4228259887) (lf 4228259887)) (node (lf 122610110882003) (lf 6051198665889813790732) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260743) (lf 1044928583178731558) (lf 3260743) (lf 3260743))) (node (node (lf 7896026205551422750854) (lf 1053934682250739740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 1026940574290886714) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15504023779) (lf 5903633724897170210836) (lf 15504023779) (lf 15504023779)) (node (lf 83571943997464) (lf 8781587032269226901566) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 86321998758028) (lf 8486313014205142695976) (lf 86321998758028) (lf 86321998758028)) (node (lf 1459205866317692932) (lf 981902372954128470) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407344877742) (lf 1044923084546768918) (lf 131407344877742) (lf 131407344877742)) (lf 15302230027)))) (node (node (node (node (lf 286739) (lf 98965106982964) (lf 286739) (lf 286739)) (node (lf 12819095703) (lf 128654135328808) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 125358956281946) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023543) (lf 972874286601994262) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453707914) (lf 116556286296075) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26940786647049) (lf 128657223155798) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465225) (lf 7010501413119470108680) (lf 5436465225) (lf 5436465225)) (node (lf 3211553) (lf 7305703374689027883040) (lf 3211553) (lf 3211553))) (node (node (lf 1220629) (lf 1053941279052169240) (lf 1220629) (lf 1220629)) (node (lf 1369121227842846736) (lf 125356406145076) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061472918) (lf 7231817308207136849932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391835) (lf 8191291208715307974694) (lf 3391835) (lf 3391835))) (node (node (lf 119307280490633) (lf 85768350007324) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414162721943142426) (lf 125358956036168) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400242012120989734) (lf 972865490374623252) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 85771235885084) (lf 999917877820375110) (lf 85771235885084) (lf 85771235885084)))) (node (node (node (lf 2483134469) (lf 981884783385329718) (lf 2483134469) (lf 2483134469)) (node (lf 10805813393) (lf 1035920280117837864) (lf 10805813393) (lf 10805813393)) (node (lf 113813212455107) (lf 7305541231908302716936) (lf 113813212455107) (lf 113813212455107)) (node (lf 7986864223) (lf 8191246163922941165590) (lf 7986864223) (lf 7986864223))) (node (node (lf 1695889) (lf 15704580192) (lf 1695889) (lf 1695889)) (node (lf 1044931881915957384) (lf 7822239241346715402292) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14430150867) (lf 1044931879700398088) (lf 14430150867) (lf 14430150867)) (node (lf 3244337) (lf 972886381901168672) (lf 3244337) (lf 3244337))) (node (node (lf 117110136348821) (lf 83570937364504) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 8043735279319965663286) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 7231889365801174908940) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359091) (lf 127557845729322) (lf 3359091) (lf 3359091))) (node (node (lf 102814874558611) (lf 8486484144393913319452) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 125358688534614) (lf 12819325111) (lf 12819325111)) (node (lf 135805189808295) (lf 8781442893991406600212) (lf 135805189808295) (lf 135805189808295)) (node (lf 92363808899083) (lf 127558248759390) (lf 92363808899083) (lf 92363808899083)))) (node (node (node (lf 40134926082057) (lf 954865384644313146) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 98967590207540) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 6124994647185017716744) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260681) (lf 7231844337501482516506) (lf 3260681) (lf 3260681))) (node (node (lf 2214731785) (lf 8486204919017992585240) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 98962489540660) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 972891877848776712) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522875) (lf 1044926384021225508) (lf 3522875) (lf 3522875))) (node (node (lf 100615582834835) (lf 8486484142194890063896) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638307581975) (lf 100063611977782) (lf 34638307581975) (lf 34638307581975)) (node (lf 1004422578034032798) (lf 972886380558991372) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3441023) (lf 999917876343980080) (lf 3441023) (lf 3441023))) (node (node (lf 18143888187405) (lf 94569275064360) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 963886876543598676) (lf 13356277955) (lf 13356277955)) (node (lf 131407411765419) (lf 1071975468502990868) (lf 131407411765419) (lf 131407411765419)) (lf 11543830600))) (node (node (node (lf 1155211) (lf 126450682888203) (lf 1155211) (lf 1155211)) (node (lf 127005338443943) (lf 11543707720) (lf 127005338443943) (lf 127005338443943)) (node (lf 6375989319) (lf 7010456377123196321800) (lf 6375989319) (lf 6375989319)) (node (lf 3211543) (lf 8191237158922709663770) (lf 3211543) (lf 3211543))) (node (node (lf 7674638256168252833928) (lf 94568201125912) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 954862085102796852) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 7010429357724455305228) (lf 135804653084887) (lf 135804653084887)) (node (lf 3490121) (lf 1044931881713664038) (lf 3490121) (lf 3490121))) (node (node (lf 1677910037) (lf 94568469757980) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 125356808798266) (lf 8120623157) (lf 8120623157)) (node (lf 15504007363) (lf 7674521155976508391444) (lf 15504007363) (lf 15504007363)) (node (lf 83571944194072) (lf 972886384317087812) (lf 83571944194072) (lf 83571944194072))) (node (node (lf 2214846487) (lf 7822239234749645635624) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 125358687649878) (lf 125908377247941) (lf 125908377247941)) (node (lf 1076488969238724782) (lf 7305649325995941199894) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 15704883339)))) (node (node (node (node (lf 1138823) (lf 128654941151284) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 128656552034344) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 15705342048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121147447) (lf 7674701301061115166742) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1035945571099918422) (lf 647185) (lf 647185)) (node (lf 92919941079177) (lf 119858311135322) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416017) (lf 7010510420318724866056) (lf 5436416017) (lf 5436416017)) (node (lf 3309861) (lf 7231979448788838760480) (lf 3309861) (lf 3309861))) (node (node (lf 46731190509573) (lf 8043600154838469885976) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879686313) (lf 837769592691966006) (lf 11879686313) (lf 11879686313)) (node (lf 119311374647448) (lf 6125039685380314759180) (lf 119311374647448) (lf 119311374647448)) (node (lf 3318163) (lf 127557845696550) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134356) (lf 112160655802396) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 8053850184) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805726957799) (lf 1044925283435839508) (lf 135805726957799) (lf 135805726957799)) (node (lf 128653329661963) (lf 1071984267951456326) (lf 128653329661963) (lf 128653329661963)))) (node (node (node (lf 73735) (lf 125356540485686) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 125355600838696) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 5534689829625983565832) (lf 129206375243971) (lf 129206375243971)) (node (lf 210014640521278) (lf 972891878788300822) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302663) (lf 126459138850827) (lf 1302663) (lf 1302663)) (node (lf 1342097980609806346) (lf 1026920782678638644) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698602707) (lf 972881982243979272) (lf 14698602707) (lf 14698602707)) (node (lf 3506485) (lf 972891879459389472) (lf 3506485) (lf 3506485))) (node (node (lf 954862087519248530) (lf 8043735262827291246616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1482805) (lf 1053958873251741750) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 7010555458514021908492) (lf 122060489179290) (lf 122060489179290)) (node (lf 3375481) (lf 1044939578966261808) (lf 3375481) (lf 3375481))) (node (node (lf 120407194820755) (lf 85769960816668) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292319) (lf 15302492256) (lf 12819292319) (lf 12819292319)) (node (lf 9076843046387410583718) (lf 7674728321559367811092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 963862688294420520))) (node (node (node (lf 79791760605869319544422404) (lf 128655343173643) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125356406571173) (lf 963870387358842934) (lf 125356406571173) (lf 125356406571173)) (node (lf 936861435992506508) (lf 7231799291609604079624) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3195149) (lf 972867689800564762) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 6715371531134182948888) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 98964100153396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112082825364) (lf 999917873659625480) (lf 117112082825364) (lf 117112082825364)) (node (lf 3309887) (lf 7674737337554715590692) (lf 3309887) (lf 3309887))) (node (node (lf 118209782161559) (lf 83570937561112) (lf 118209782161559) (lf 118209782161559)) (node (lf 100617327796375) (lf 128655075246134) (lf 100617327796375) (lf 100617327796375)) (node (lf 1004422578034032798) (lf 8191291194421656813580) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 9060286475) (lf 7305793463174249873470) (lf 9060286475) (lf 9060286475))) (node (node (lf 1279039888305586188) (lf 6715425583125804515368) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 1035944469373648980) (lf 13624729795) (lf 13624729795)) (node (lf 130857655943338) (lf 6125012669280108625942) (lf 130857655943338) (lf 130857655943338)) (lf 117659288002646))) (node (node (node (lf 1155085) (lf 15302492299) (lf 1155085) (lf 1155085)) (node (lf 1035923583082487942) (lf 13691617376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14027448519) (lf 8191047997842755108872) (lf 14027448519) (lf 14027448519)) (node (lf 3326231) (lf 1044949473094664218) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 125355869536280) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 1053959972629168180) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 7674512144379207122956) (lf 135804250415255) (lf 135804250415255)) (node (lf 3342667) (lf 1044939578295173158) (lf 3342667) (lf 3342667))) (node (node (lf 18143619751945) (lf 810733701276532764) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557105689) (lf 15302492232) (lf 3557105689) (lf 3557105689)) (node (lf 128108474425509) (lf 6125012668180596998164) (lf 128108474425509) (lf 128108474425509)) (node (lf 83571944390680) (lf 8191291225207982391364) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 4228112411) (lf 1026920781873332264) (lf 4228112411) (lf 4228112411)) (node (lf 125358554316997) (lf 1035953272982913110) (lf 125358554316997) (lf 125358554316997)) (node (lf 202317522141232) (lf 6494001593950499291158) (lf 202317522141232) (lf 202317522141232)) (lf 819754097288069172)))) (node (node (node (node (lf 1597579) (lf 98965375615028) (lf 1597579) (lf 1597579)) (node (lf 10625756950164884652056) (lf 8043744278822639026216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120437257) (lf 15704457312) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798679) (lf 8781505945485701529622) (lf 7986798679) (lf 7986798679))) (node (node (lf 385055) (lf 1035947767908483083) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 11543707744) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912791199888) (lf 972868788104249352) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260711) (lf 1044939577892519968) (lf 3260711) (lf 3260711))) (node (node (lf 99516071190675) (lf 819738703118647320) (lf 99516071190675) (lf 99516071190675)) (node (lf 797232803100295312) (lf 963870381587365942) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564360344) (lf 7231844329804901122060) (lf 14564360344) (lf 14564360344)) (node (lf 3440993) (lf 7010555475006696325162) (lf 3440993) (lf 3440993))) (node (node (lf 1269787) (lf 954848889352650780) (lf 1269787) (lf 1269787)) (node (lf 104466155389082) (lf 128658296324168) (lf 104466155389082) (lf 104466155389082)) (node (lf 135805324288167) (lf 6494019607249497178132) (lf 135805324288167) (lf 135805324288167)) (node (lf 94569275383848) (lf 999917878088810570) (lf 94569275383848) (lf 94569275383848)))) (node (node (node (lf 1122439) (lf 1035927976698888203) (lf 1122439) (lf 1122439)) (node (lf 1351717) (lf 112162267037748) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 7231790284410349322248) (lf 129207314800843) (lf 129207314800843)) (node (lf 3252619) (lf 999917874599149590) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 126452897874022) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 837768493180338228) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698569875) (lf 8191237149027105013768) (lf 14698569875) (lf 14698569875)) (node (lf 3211577) (lf 999917875270238240) (lf 3211577) (lf 3211577))) (node (node (lf 47830836387863) (lf 954846691940007960) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148162724) (lf 963870383869182006) (lf 12148162724) (lf 12148162724)) (node (lf 53332690034775) (lf 972874285930905612) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473785) (lf 1044942877501194288) (lf 3473785) (lf 3473785))) (node (node (lf 8043492070650799079562) (lf 128653330415644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564849) (lf 15302492280) (lf 1564849) (lf 1564849)) (node (lf 15638249700) (lf 972886381095862292) (lf 15638249700) (lf 15638249700)) (lf 1035920282600914984))) (node (node (node (lf 83572548509830) (lf 13691347016) (lf 83572548509830) (lf 83572548509830)) (node (lf 56628540153895) (lf 128655075672118) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 972859992011096072) (lf 1695823) (lf 1695823)) (node (lf 3211535) (lf 972874286870429722) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 7895963151853741735960) (lf 11879456909) (lf 11879456909)) (node (lf 96768634421388) (lf 125358017249332) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232641372183) (lf 1071984263790706696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227973) (lf 1044949473765752868) (lf 3227973) (lf 3227973))) (node (node (lf 6715326495144419672198) (lf 756690504137375772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 128656552181818) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457250336) (lf 127557845483532) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 94568201674776) (lf 1044943977952362558) (lf 94568201674776) (lf 94568201674776))) (node (node (lf 88521223348365) (lf 7896017203845363302440) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 125358553628756) (lf 15235375299) (lf 15235375299)) (node (lf 909415) (lf 6493974572352735019030) (lf 909415) (lf 909415)) (lf 11543830624))) (node (node (node (lf 95118293082253) (lf 13691314296) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384489) (lf 13691617400) (lf 1384489) (lf 1384489)) (node (lf 14966972619) (lf 6125039683181291503624) (lf 14966972619) (lf 14966972619)) (node (lf 3277083) (lf 1071975468905644058) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 810731500642664472) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 8486484157588052852788) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 8781316788803793485836) (lf 135804653068487) (lf 135804653068487)) (node (lf 3391829) (lf 972885282792177702) (lf 3391829) (lf 3391829))) (node (node (lf 88520954929301) (lf 810733702887145500) (lf 88520954929301) (lf 88520954929301)) (node (lf 1405152774043533336) (lf 1035944469373550664) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1044961022799544484) (lf 7305604288900155785236) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 810733704162213916) (lf 1044957172494745668) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 6375858207) (lf 1026922980896620584) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 1035945570093285462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1666396739890462770) (lf 8191102048734865047574) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 837768490630152203))))))
set_option maxRecDepth 524288 in
private def p42447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc0be828b00a2001413150afa15e029289ec2eb20ed44ee0769136a2731b8c379c7450de544de03982f70185111e03a8446a26b0d241355133851644c601b80a50cba1d0c3248055000a445a858c0a521620512372c0a50cba19843a187350c921b94029800707f944be1ac83ba889701d4225512d80860be4061512983ee01a4894512b869e1a82894c0f7224f0d3c86a511fa23e112a892c02500f944862308037079a4482891c037224310741ff511da23a029288fc01b0185420684080a4a23b198486c80548ccf199c052511b806e05c40a246f9a1b21be231fc0370c7d44060b89100a23319740525117a0f2099288ac1750d411cc63a387310bfd444e01b828500520142888c387075942260b880cf05120b94350c037217a1c5c3508263001e001484450bd806e194433a90bca15f42bc13446d58e521b52846c0a5211a088233ed0b30cf9443e020821109e2058236fc7350dbd1bae36c86ea8d331a64052510d85a6094232fc65f0149442e86d821c80f300dc063807900a6442686c8658a20f03dc0a15105895a14fc29350f3808643ca15ac06b0569440e3a686c98e8e1b22880c037019e07bc10e814321ff42cc34850fd807e039403050fb8b42105287cc61121ef1504830408780de037c16a8086a1eb14440c3850680bb02ac05b805c8c8f191c38150f385f209d2252c4a50ab943c616a81e8a1df1d34387c7470e1d1cee39e873a8ccb199405250118e161c8c3a946ff8e8e1bfa352c6a520220c3a876c61b0a8618da875c20b0775017e01f805ea1d30c9c1d4838aa153037485447498e961d2482950e7830a018a872c47b0185438e2438552a133036c32146a7814a426435350e18e861a9286fc2390b1209aa86ec7350d39436e34890d98e6a193286bc1710439435601c80a52162052a363c74b0d8d434e05f83ba8caf1d1432b50c780d600ec11c90c7056e1a6c868c7450d4d42be857869ca15700ec86346998cba1d0c32a464380de021a320c6eb014a190c333463b8d321a8431d86410c921ba485550cf8cc2029231fc0a50cba198431d863f0c921b94855d0ab00a9433605283ff0cc2432e39a86e4a1931a8438b86e8a18f08e4132405f82d2017a862c3cd09be1012861c17520e9430607b90aca17f00e4068829302ea029432e86610c7618fc3248671217b01440018142a17701e418786570e8a1ab285cc075216f11d406150b5a1620292856d0ad014942ce39a8670a16319c4857c7350cc142b6331900502851ac632086b0a157001c1ff50a980de077c043466d8e8619b2853c0390052033c0b8907580a2029483a86488cff1ca433f50a58dc21a32842d0850d31428e0fa8142a14300fc02f509f8e861a6284ec03f00b919ee3a2867a8dc31d0c370509b814a19ec84cc7450cbd425e03582e301aa4242840d0810cc9425601d828704c60874849c6990e861a32848c21d211f0294846d0750d19070603881c0a11703ec0af46738ce61ca434f508982860144843c66d210b1d0c3244669843a046c34787450cd1420e06a86aaa103098c83fc6410d4141f61828366a0f7035c10e50798d4202943208664838b01c40e250778472098a0e2c10303891aae18780a50d5641d63a1865ca0e702ac838c0ad077541be021830504e9018e01f80628e57010c18282768c8b1914395506d8c2218d4835cfc10c5941a62a0855aa0cf039418f5065849a0cfa831c0710389418624990268c8f191c3a0505f80b6066a82ec21b0ab9416e0ab8366a0b3020422e50578c2618b282ac1a103a5414e30886368d6b1d1c35a50518252413a30fc61f07f61382827c3290681413638084c4a097187431b50498252411e1958340a08b156c37f87470e39410e09581e2a08312bc289903f8256134a81ec32b207704b41a04f8d8bbe0fec7c647338e6617fa344c6890e031cf4380503982121832386c74b0e1940de386874b0e6d1c1e3a58706a06b0b1c1cf5033845e02040f250318c460504271502f86020b12816c2ff058d40ae1f78454a05310e422a50278c5a40962ad84a58e761cf438f449b893602bc25250238952130a810c02107e1407e1ce83a1203b01cc18082c6a037140427c810ca03300fc07282a100b9405e01f82a500c5143e1eb850ea02b01d423e83d70895404e2c9860ca0231d0c355500f815602bc2a946d18e861b42806c0af017e08ca805c045082218942075009807e038c0c5805ea00f1b9c802c7290ce5400e20890018b2616743064fff86560cfa7fec2070aa53fee05a80bb00453fe6022847d081d3fde24380c29feb1804303850a9fe7081c2a74ff180420f4c1ea8137067a18327f7c0e3040606141194fed81c600fc0c8805e9fd7063428f4fe981f604ca7f3c47909453f9601f80e5054201827f1c03f054a01827f0c11f00453f7e17e85ec8a1f01d423e84428a13143c30185089fbb11e425180ab0aa53f6e10382329fb3142c28486251fad3f3603a83d11f993f5e23b8551808a0f3c208454d8aa202fc2a64fd588ee128a7e9c03f01ce01827e8c20708f2154a7e7c03f01ce017a7e6c44d08ea110a7e5c477081d3f2625c84bb00453f1e305860304e20d9a7e2c60b0c06082410583649f8716b47dc4fc18e6e3efe3a587489f7b042c0df4fbb896612d40114fb985fe09f27dbc53f095a14927dac4931771) (ReplayFast.packedGroup 6 0xe426f8735200e052a32ac02d0072032490d87330cda195290dc1cf00f5486617383aca42f15b42e9521585ce484e33286d707594846015841b07fe483e8a28052a41b1524905c4b70a65482610481030379481e2968fbca40b02bc056918d0ada17aa901c34b02854806084832b0379479607291e4a3ff07ec1a78142a3fb057c0b384f10339420607e820103b206f203ec0cd006201f27ccc1bd0382042c2994f8580d200ec17881f721013e0e7c2846508de3e0a7c2cf9908c63e128fdc02101fe040420b85a38b4616a430651f9869e45d28fbc3db07b218328fac6eb07f90aee03582ed070e0aea883c34f220e19cc13151f388aa022a8f8c28b227947be86f83f0a3db11dc20851eb88f617b28f4c4af09a1479e38c87110a4947961538060a3c712ac29251e1a1ba098a8efc2352226421413151dd890a10428edc329067d47660c790a0a3af120c20b51d585460c7a8e9c041041e030a8e8c025083e014c8e7d10900f54736108815ea39715a42bd51c985fa0c7a8e3c349227945460209150a38b0e1c0fb81a4a3870ecc06151c18bb218242b4834104a9196e32d807aa37f0bec10991488cb3084c32c51bd826604e407f833ea37717b42f591b98ada17628dbc0e5214146d607d8166a367161420851b182c2008420751afa1be0fd28d6c0250396442a8d5c48723193fde1e7840e8cd70d741aa860c8cb30c247fb411b80f6046c3358658a35315b42db51a7869a428c8d2c67304d11be637c8498a34711e42aa51a18906103a8cfc585231945e68bc913ca33b0d34851519b864a0e228ccc501081d465e23b849ca32b0f3c276840ea3270f3c1f851918de2199c32486eb00aa001c1fe518f89be052a8c6c3090bd9462e26d854ea3130f3c20b518789fa400a8c2c3850775460e05583baa30312142a8517f87920ffa8bec20f22f703ec0af51798d3e1b0c1bf5177820a0d0412b5157a27a19cc851514d8af20fd28a0c66d214544fe06d8060a25307b432dc65b0d260872892d0d900b1448e0f681c9004e442a88dc3cf07e91a9603586a4a23305ec028511781d608ca352c2370d49437e1ea83d30c19431e02890872145431638b855aa15f032c01790aea17705c4851436982c218a41b1436186c218141b4465d8086197284ac0d521291a9617186a4a15f019c85d467180ce19c2853c03b222d422601d90aea0070114801474b819e44fa320c4690c8118ee01e863a8e8f07bc853474580da45023a1c2f122511cf601e90de8e6b11ac862407980ce01e2399c1ef22ad198602286608e5f01148a6472d83de446a394c1ef21111c9e23191228e47019c892472185d6431a02ac03700a9014601b805080af00dc02b4053806e014a02cc03700b1069603481a484c700ec131407d80ce01f215bc06b056d069e03481a6835301a40d44401807a10021ffc03d07fd10a6036842887fb00f41fe4405807a1012201c03d0805099e01d826684d700ec135426580760992134c03b04d1052e01c814a828b00e40a241478072051a0a4c0390291050e01c8142885701b4215407b80ce01ea216c06d08591c6639e87328e131cf438446bb8e7a1aea343c7470d0d1b0639a86c08cd71cd433546f18e86446236dc7430de11b3e36d86ce8d731b6c35c468b8db61a2a38bc7230e411c4e39187128e171c8c38547038e461c0a377c7230ddd1bee39687268ddb1cb437645ff8e9617fa36cc6d90e311b7636c86fa8d8b1c5c36246978e2e1a5a361c7290d851a4e3948692802b1d1400a46958e8a1b7231ec7450d2917fe39785fe802b18f400a510b819e00dc8855175870e07dc17683aca27b00ec89e50a381ee00e485150fb88ee43ea816c073205940be039902e9f9701147e5517381ce3f528b8c0eb1fcd110e03a8442811f01bc047408b80de022a7e1c0431f8509d60218274888b01d4222444980ea112213ec04304f909e6021827884ef010c13b427b808609ea166c07305990b1e03982c6859301cc16442c580e60b12165c07305951046022841082bf01040af4165808205920b3c04102cd02260378088811b01bc04641638082058a0b0c04102c13ef60388fbc837f01c40df41bd80e206f20e1c0710385104e0228412882b011420a440f808a103a7fcc3d71ff145be0738fe29f73010c7dc516d81b642828b5c56b07c1442e8858050a117080c020817f211545a62b880228c9b193439a86af061d459e2b485d8a2cb0104101818502bd458e173916181aa0c3a352c6a5056d457e1a4869ca1ff07dc88390ff0439441e0fb803b069e441a8aec0190042104215cc06b0571105e0228416a0ef0a2483b46d3a1661b4a88ac5530aaa444625b85388daf1c5c36b507781a2445234ec2f1007607dc888869d20ed456e0fa86a1869a1a8234ec69d0e6a1b4a8acc1fb0d412a1e2a18a868def1b6437b46798caa1d0c33c515781e605ac0a1515580e208348a44061807e01828a9c0fd0045454610180c2a29f121c89646a7829e043215dc6a7057544d601d91348cc7038c85040a58cc602928a6c0ed229711dc061514981da2eae23c80c28d33137c5d546718d3201f2330c2a700c1197601b80a5006e197433087430e6a19243388051028609fc1a38274a28f01ac86a51458dc21922320c03700da190489050fb808643ea8a1d0ff044145061e6842ca27f)) (q (ReplayFast.packedGroup 6 0x1cc43e916710ed1e2e12482dc8f0701bc038882b0f051dfe3bf87fb06f21eaa3bfc36f06e61e9208bc77f003a02c40af811702ce13d428992ef10b202d405980a700ea01bc1dd84a308b21e2c41a90f910491e2e05380b5094622c430b878b21ee1e1a3c5c01f07e2068442f80710752399c73184191cc91dfe00e80b102be045c0b38187030646b49778859016a02cc053806f00e220c43c5889d10ca0ea41dd84a31056124c7334117816200740b391ad25de2164059877f022e1e2c1dd80b1003a059c8d68831075201bc406883f9b6207346a2482ba5ce361c0e68d1c8f0734347264117816200740b3877f24c64bbc42c815f02d201bc03892f522ca1e0c0d0883f1056360468a8c750232045c0638f6906fe014497bc6c50ca13da6059807104fe0a2c13a8e58907f1e0c30b832703420ea41c5883f0d951e0e3c1878f016a02c403a8071078244547b452f581621dfc9778859016a02cc03a807125ee0eec88a92f50f1e3da61d485411ed14bde3c192f5834201bc0388d811ca6073c68a477f816202cc1dd877e9cd7128c22c477f8efe22c605a80b300ea01cc8dd85d711611dfe00e80b102be0604845810f02ce46b497788590efe04b47358783105620c4979c1a10956131437e870d1d3b15042934e6ba35a01bc0388e6b07521e2c7348e9d039635128d6c07500e24442735c169075201bc40681a31d3a351465b8373235920360388e688eff01d400e80b125de21640b380b500e204dc257853925e61fec406877f034244541d485411cd54bce03a8071016200740b392ef026e12bc29c92f310b14426012805322121c8a979c075016a02c4038836f0f0620c488a81a10a8239ea978c22d03c94bbe037807125da422c0f352ed80de4bae03881e4a5d301bc03881e690b302d4059807500e646ec2eb88589af702d405384a29a1b35ec0e78d0ca5cf07240e58cee9a4b073469252e585fe09da971d08702854b8617c829504ed4b7e0ab84af09a2142c28684830aa14b767db853f0e1e1c742ae52db853209da250c5550156128289cc469079a101489c842ca5b30f4c25783f0a5af11b41e6858908094b562c48402a5a703dc85852d180da11ac37852cf85e207fc86752cd81be0b4404552cb84160e5c0de52c98c3218d2963c0e9040a030a962c0e92587081c06152c1890a105295fc2f7059e0b1295dc021254a3eec0994cafa57632bc1458eeea57b038c84e52bb850e0a4c65052b98e921cda95bc4b909fe0f6c30652b180824ac292ac4b724a94ad695580c300e20e82907d20f07f94ace8778526a563011428452af81d6037467b514588c610748a284029b3b0b941748d9ca55b16b413e52ab80e60c0406152a981e603dc67150b1807242c2953c1f5034a19f40a252a58ade4a8e313860ca54302bc05685eaa53f0c6c04182da856f0b8c11b82b6a53b08240818166a53713b494cc483082922de23e88b6a16b07bc85a8148a52f0e5c817529581be022a949c3af065e0e6a7e0cfc10c6d4a4604281e8a51f121c7ef528d869637f2945c4a909894a162549284a5131574943c7170ea54a1687684c525071c043a7528182520d0293fc4b70a6949f607e81bca4f70e9487652798d0e1c7293bc6070af5230625884d0916f0f5c20848ad810a0b7a44fc44f09352226228887987a20fc20e8c1d1118121563048580902b12c426941d183a222da3f5cfbf24ed1e5619583a08a5712c426b41d183a222b21c7c24f0685074643c87eb00da226439c870f00d207442958889245e227c3a087170dfe1b24343806b102a1e540429279248e21542fe838e902b01a403381d5023220541278344a4f302140d981e6a4cf18442b484390a66499c2e952778bba18ca295c52b09ae0fbc43c527587de135a939c15724e318a4288526f86524962936c62906c949ae25784d4a4d309341a252678bba14f431952658c0e15ec1e983f0a4c712bc26952618366497e21c8538a4bb14f4829525b87de160292cc62902ae0d92927c2c1074107460e888aca48b15a42e941d18c220744437c71f107f1cec31641d1821e21bc0e88889107e493c44f855b0a7a226439c86870d921bfc26285fd2489494e21c8532a48b01a4033806b03aa0e3c922879491331844316483fa49e227c25384b7098a22643b9c6ff0a861a2a0e8c86f03a212c4295889f0e1e1c962a0868b8e3a156a0e8c86f021e01a403381d124a61e5410d8773025a20540ea868b0e4a156c1b7853d0a8620fc44c92578c52055c289850aa4ab06cc29a41d190de043c034806703a21a2c392856083a307443ca9253825e04ac40a837b0ee549462a085288a5701a403684a7096214ac44f524f80d201b4917904d895641343885245a48a14d2437c49310dd493612491daa49715ac01152498916156a923c4c50986043c1f181e908ba085c2458560a48b06cc42a5243896214ca920c12f068548fe08c81d4a47b0b042ea523b8ad215f291cc2c1073548de195839aa46b0c941c75233825e0d12918c32707520e42917c4ab0a5548b6180839721d548ae01d86e9219641fc867800b04c948a6036846d0de1489e03780dd0185489681980c300de0792735cf991cd5488e32b86e29a7b034c06380d11a7948861ff9145a28a015269bc2e905ea34da90fc483040213e4296854ea43b081c0758baaa437) (q (ReplayFast.packedGroup 6 0x20fe41f8e689a2b34546928e52988b359c62f816f18894e669cc86290c4e4a629ccc4830c1a47dc20784110b4e4e627b8c41d1ee12e7e2ef8b9ea73f189c2b385b0a73b0e84167901ea737336499ad3351f214e66314850106cd473e01291cea72f41b43bb452d821614b29cac67302914e4e11a82f104c54e4606d8088a71f03ec0c08132a71b0a8c167938b8af2094a9c4c4b10a694e1e106927ca0d718448358632a70b0f3c7e55383879610b29c0c59923b94dfe17883492111473e06391cf00a14df60be80cf00a14dee23f852f0aa54de62b884370ba5179e03a804106be0d5c30683df004517962f280c10bcd4dde16082d8a6eb0a7417c8276a6e719f40d453718c7a1a6a9b7cc4502ea35c29b6c6ad061d4b9e2c492e6a68701049a1841b083a388a9b5c41919a14da60ed8088a6cf14f499e53658956130a9b1c4a70a213a8611a8ea0a6c31a6c132535f838e4b2a9aec5210a9d4d6e29781bea6b307bc06a90b0a6af073c32dc0c90cb534560e781c91a294d5602080450a1202ec05b88150aa54d4e0fe935189be05127b8cf71083e3e2a9a7c1fb0b7100560358239002919e601a8678a69b15ec9a5c60709ad4d2628f851d268f12bc26b4c879906321c20c8c84a68b011401f8cc9198210646695343808200fc62b93418832317299fc34f0e51162e2ef858aa67b011402086070c021442377c6ef08414cee30586050a214ce6068828905ca1bc485886490006014299bc41b1ef94cd620e8fa4a5bf08e485350ab85d642aa8efc28523bd3a8e31492de8d5b18f43564ea185024bda2ffcea1083a3a8a11ec7390dfe132211dc23d047617fa999c6e721964014867800902894cc62b3857ca65f181c300850c8ddf1bbc3a0532d8b92171c2b38580a2571bcc34d45b985e244aa2dac5b90c0216d28a6c1ef1c91394600d914c9a4314cc0df4d119a2239440e68d209a23073c0e48d10a65719b40a15275895e49d2994c6110c654b4e21c85d298770d3c17890b49873021422e4c2b83ea4b4a614cc291876309c0e58c38985330a461581cd18cd30a60e781c918514c9e2498832a64b004c00292208d2b00ac02983e70d2a192a30fc4a90c3d31060228c41083a107c6da4c41808a00fc61fcc41083230fa987c041007e4c3a991c6490dc20ff2990c41d19b94c7e0228041007e331c0ba8e2ea63b0454264531b89261dba908c3c924214c66140828519594c4605d80b7008a01042aa93110aa54c5e0228041095e143298ac2331b1d4c4e01f8cd6a62312dc286530f9ace4c3c0bc8c3782e630da987c0411ace00fc986cc4b02de30ea6b3c17d02f605d46b3530b84d619cc0a55309808a010c0208e2f069a3c1a818d2ff20614c1e127885590aa0cfa982c04300820ca41b34de3808200fc6f18c5d02e6321a6f1c17d02ea378a981c04500864c062b385b6a5ff1c1c38d52fd9e1e0d3471c52fb817602a425152f98c9e1b9c20e83fd000e014a90cc1f124314bde17290a68d4305d435052f58c760992978c10901fe078a735c2cd065e0e7233cc0cd03f20734291807b0cf239aa977c23525cf0bcc13251b98036007c7dd84d48dbf1b7c37a51659ff61042897c5a125b542462f0856d0b613da6182912e9df302bc05685ee9deb1144773c3d108853b1e0f890909cd703d40e681a68a5b14b48314e678a4606a2732c1f501ee052a731c1fb01e605bc9014e4d8972392e1ef860c9c3702a40538dd587a2008a0bfc17f02c1361e175826a9af307ec0a549a18862483249ccd791272233408a89a09273044408c89389af3242c4bc811315d135160208161003a030a68ec4af1a3318a43064d0d82ae18a425b8533116e144263ac2052555312604581e4916310e422d487990f215ea44ec569057e175242cc6290a0d20ee21984588f8f0cb409383428a4b150429247bd810a0b6a3bfc07500e646e22e0c75f0f7a170441a877f109222743e347bd80ea01cc42c883b0f86459c3de483b8ebe0dcc3bf883510752166059827510b202c40398071118621243e3825f1dce396c1c383bb1ded20ae094882a913b0dac40f487d862e0b6a43bc06f00e60b7241ac06f00e6093c16e483184920b5a415c06f00e208b40f0475f8ebe2162412c34b1d8d203638384e28ff70d3477c47e9816a029c03a806f1cd51d7e3af87f48fc701d403885368fab386c1a68ef48f9b37540be8c488f93175c2ec856d0bd91e86037807125e11e761f984d68f07182419f475f8f9a185c3af87d506de0dcc3e487a10f061e7408787dd898a1f66381877a8f3b49a43f4477b8e8218b23afc7cd0ef60dd43af477b80de01c43ce877b0256079a3cec3510fba06843ce87150fc60d443ee91050fb20dbc25785130f9204b4269479d86a21f740d086cf21d11e0e03a8071094e12ac29c87dc8e0b01cc3fd8705039607346c247058ff601bc0398ceb03923462365c4ab09890d4603a807106a11ae635c870486a312c429c4117816602c442c92ef022e20341dd83508d7700940284351803a02c40af813b00e21e744248327104a0e2c36586bb0f06422c0c083c518de18741a8828b0f8e0c5c3fa478380e20074058815f0f06061c7344825803a02c40b381a1104916462c8860c904b46b4453480d822e21641d488488ff701bc03980711a16392c0e78d788f574bdc1bf47a580ea) (ReplayFast.packedGroup 6 0x4cf2a56d4ad14f9536618683c4a9af08140f154d585ee531e06f831ea95b52b4a6394d50a3a1342a6ac60b0966407c0ee9444a95b04ac11684d703d2078c303808124b615ec7f194ad253a064aa69c39d073e01cca6554d180e201cc1cf54cfa996008c0d7901ea99b02bc2a754cb8666008aa64c56b289a01bca225443a02a111ca218510a98f4d2426c5445a88a116aa62c45b2987038425154bd85ee0b1aa5cc3e1004551bea3784b1036614e49e3847f2972135c1a881250a7a52f455454c1908a52fe1b68776a97b29f4a5dc435004602e444c90350e6e0e943a454b987de0f4422254b7a83a306a7dbc53f287e3edaa37d4a128dd430601c90c0a8df2aa4a37836f14be52b422d8a7ca8ff04aca3f54b58e762262a59c3af27895136303856b289a135aa58c56722c952be23d84a2a59b4b341e254ada8d64a4c1d781db29570b1c17b83c4a9530ccc30654a78b6e16cca52c485081d51be03a946f08fe4dec2a9949f817a084c81a546f866e1fb281bc3af252618a4a374be18a8250fca0a47ed94fa22bc03a843528be1fb401148af915e2aa25e9cbd3293e2f82457c8af153a2a0c81b8a94a947124c5d154a187de29f2457c8af155152462a1905c915f2a84a4893c728be29f403a8435115e12c41f784d109ae18440988a6d0a2641842a18a8e915f22bc0115491a9222aa2a4fc541283952465509491088e03041639293293b0dbc595549187de0dbca4e84d1292216042bd825105460a6452f832f075e34741b083c5030e1472a4ed43100ea3eeaa48c3ef09ae50c430483df203e112c07e80bf08ea52440df549b82be144293dcfbf24f52fa62a08be8a93304ac28e549781be190aa4ac5450a822fd2a49c6250a39524603a802307a211740ee84d6a91f0dec48d548d86de0de44fb548b865e34725f7c54517dd5226304839aa90f42a422e54858c4a1832a41c95b0a262fea812d0251131515ea2b862ca9030dd4485547f845a07a281bc427206d51a61d7827128d151f64f28373156d51ee2a18632a8f30dbc59854138e2e1c2c381861b0952150ca0953d183664f4429a860b203a0e72a3bc32f28eb189c1b354738a621832a38c36f16a151be81693c4a8db0dbc52f4e4b87ba392aa35c32f075e0e72a34c6272789519e12582d8a8cb0f7c2b95463a4e221640ab851ea8c30ac49c882dea8bf12fc0dd8534a8bb0cbc952545b87ae11f422254598c22186461053c1a7821422a2bc7390e1e3edaa2ac4750945514e05682cca8a318942dd544f862e0aaa4c8c1a1132151360928022a8972c54a158b10a8930de44fc5447a50e156aa22c44b08ea1172437c86f0ab9454e03a84d109a60f448a94be98a862fa2a21c0bf02bd510601082cd0182112aa1fc70f0d1550f60108134a87708fca1c5431803650c2a1cc31705bd50de25c8022a86b15ec2c0824b0b8d50ce9fe84c2a86302ec22552478e721d0437f8717248d50be25180eb03c950b63128506a857177c836542986ca509e1048103037d50962a093faa84703ac2515421890217aa826d04d2829507e18b824b05bd507630c85df0c65506e2498ad4a833177c5f0541785e21a825e3c5410a862f1aa0ac4ab0a4940de2558525206e2262a09c4c309c210642ad541180460ccca07c4bb0c1950361b98ab4a817145428f8157032550262a28bf0a80f12ec0ad9270a80b307c2a08c12a8071c3438d53a7a74e066aa00c31b05bd4ffe2a1855ca7fb1c0c3a08898a7f7418456a53f9a2064fde2ef92c896970dbc5a550b5807242d25e6cbe517c24f8c5e653f5859e0f129f9c37311f94fc61b7837b06f2235a9f7c21707894fb60308192a7d70bfc16653e981fa04da7c6c4931f194f9e08c93e5911a0dbc41453e38bbe4f862a1906aa5f30c0c2f551fd842247f215dc1f70575456e145915aa2ef03ec8bb40578836015a2c5c6190b154b3e06992f88d430a2c350521b80764b3a250c4790941451606991449d47144c75151fb83fa486a883c2f1220d446624291faa0ef0b9483b464181a61902692c6151a493dc62458f70804f009c88c40158076005296ad3371f21399e0fc8e66819b11c496a407b819a01ea8cbc0ed232d4b1e17d92c6a7bf081c2aa52a781ee4a9a8eac0ed23a9480e0fd9202a3a303348e8512382ee448a9eec4690e891cf6177873c8e6b00f439a4079804a01e29edc29704a14e0e2309382a6f708349bd535b841a4d6a0bfc20302fd3da61078f68a55b0c1c956473380721cca330c0e50cc11c8e06387228a5b083429653d98b2a4dd2903c20d240d3ca617f82c49e4f3ca4793841b19454f5e1e884d6a7ab162497a53d3836614da9e8c1b3279f14d430583a0a79b01a40359234a797121c9e4c303018546562419194a78f06cc9c453c5865e0d8a9e1c6150c594f0642c908aa77f0be413d46e58dca0004006920ea77b0d349d153bb86c221129dcd32504cd4ede30485b6a76b034497a4057879200ac145834d00ae1924370909f07fe028c13453b1869a05d414580f3004e4ec40a1809f01264ece134908500a14ec6013828b0cea401483f864f04d2025488c53afa10e014a9d6c60b06cd4eae195839ca7530a5487953a782ca46d40ce53a589020c0c2e785e8a5eb4c9497a405782ea015a9d1c2350506098a9d0c4871cd3084c2a94d878472361a692c4a909c9)))) (q (q (ReplayFast.packedGroup 6 0x9d2185c0af0aa9005e00b830b036641625ecc0bf09392a56818855a8e0311fc223430b952a0c2c00b832b278e1c045ec84ab206d1c0630885410e0241845c0430ba78e2f945d18c13183e0c2c5e252a38972183281bc8990e721bfc951430b802e0cac1859037084e4cf42bc8ffea67b150422a901f091641360cf855b2806131a81bd03720994ad6249855a8e031504255832b0e021c443a784c720a6067c1d293aa8e031c04951430b8a820cac95a901f033e131c388870f0e021c749b2855b07c6107c245857b268a0c2a951d03709894166195901e8ee71dcc8115037821e0d0281ad04526c940ce11681969d3b150ca0e4bd387c64d925e6d4df15a92bb623f84448fb318543ec9022949b122c29e855a928f159c2bf493d8a7a4ca200bc01714991fb6a1f8524802f1fb400b949d155122be25585268fdb4a4c816946b035e06ac1d793c506c218a40b0822d29551d262b392a2898f12ac74e430b8ad6533a11ec3eb0b01005e3a4903306161fa411e9255096e26842a5853d0a7210d400b83b101862aa400c94ba847b1fa4263874928d60c2c9e388af0fda24f41f183eb002e0f040f1810f1552184411e862c927b1fa44579033179a4f1c2c08947203e0a8c305860529962bb481a83c5017a0304116893d0aa6147c80a850695db0ec41d980c3085e536a3f6c7ed155122be5e6857b07d6407c00b94cb077e52623f6c5bd17a62bb2263c4c71551191e30e8634898f1d245e687e904a216041f5857d0b8e0c2c31288af094e005c1e081e3021e0f8c3f688990c8e131a3f6c749278e1fb457648afa95253923f6d46b115d1d2618593c700e206cc0d581af267a1fb42bd83eb1ff6533c2258553008202a495884a30a3e1d2422c48afa78e41623f6c1b306164f1c99e88af0fda0f8ca2585bd206e527c57694791551527e5548bd328f3184431687390dfe4d9454a4bd38c2218b439b8fbf17a651e2a25c8af00e20c2c99e87ed07d606bca4f53d191322aa259ac37914151fb60d980710b0209441518947078a533c0ed91590fd922be9e383a5115e0f8ca7385bd28960ebc1d281b3166a2aa4308862d0e721bfc1b7936527a12cd6542836f28562cd2a73c8af07d60c2c99e81af00e2527e2e3862529c941661bc89ef86de27ba457c3b1074a0c2c99e81ab036601c4a4f85bd128e533c25c90591fba536ca2581b3115d536e82c845b07c202048a55059a0b2115421780c2a67b06bc0d581b300e215ac7fd933d299d527e1288580a8630dbc4fa53d1a8562d125e6c609203d005e1cf801729b51d2603881dd03b6064c01f94ce86170c2c0d993c727a2527c29e8555016a03042188483090e539c81a853907c60e9425386030c0e182c1d0902d0b7651aca18810f179a1d24a254bcd97ca307c26386fd1f7e43b48258b3e8e930dbc5a68bcd098e1d2437e549f8162527aa73c47908621152a18d3c7061606cc0f181e72862222429c860b29430f041ce52b9a5722262a18c30b0366079c04081e325d20f0449e839f086a536a47ec47f0aa90c2e9e3830b0a2a23f41f594e92862006401f8041294150c61f594e9286201c405880b3016a4892a18c3eb299d23f69e3830b0a2a0fac974943129b64a4c47e54c9807e01040cd48fda5d22c24578854d299253ac11383c102ca539c47e54eb9b9607a475f845302f23e8c24988fe802f01c400b94d2a9d308b41e081d9026a0064a6954a1833604d2a18d4a106160faca1854e39f4a3b042ac8faea8634f1c28a94c925d2533ca6d80a9017650c425194e308b24c3c0ed83c1073d539e021902d29960e6aa72c0231ff6010c02280b90bd616eaa71d4cf298253861b78762a99308b40f1929d032d528618583eb065e4a4c95a94daa8df103c2da5445808200fc0cc52b580e2407a8acc0eb20b10c2e9e3851506165114010856b0af61604a508251026a0a64a71816311fb15345848af11b963c5471f816f069a23f24aac2f1069e05b40689158928f02a4a7047ed927a532422e430b8a9a5284a2280210ad616042bd825105320a9415185bd278e04d400f89550a2a0c2c11783c10fda24f622d845503b6128c060903486170084a7181630bca006c0f481e3078a3114040819f03560c2c1d892b5085e115424589470c2224f24a3c95128de252249ec62d0e8224b44a39413127925562a694a1278e511400f80210ad604d42bd858104a216f414c82a3054a17944aa94e30c56183418581e3078240d406084150fda0f82185c01b003e06ac1ca8399078a0c2c11781db018610bc22d54e3a8d60ebc0d5816106c1255601085150c160f7480f845b0356076c0b08954a9c302eca1884a308a925566228954a9b70b1c05c94cea9434f1c28a822d288a15ac2bd858104a20a8c15283c5033a066c1d783b323695116a22806f0102528422a84a30176533aa50d44500de50c4a675499807e010c15753c7a9424f1aa37d1050a7e50faa26c4d12932135a9e3d46f289a12c41a893c70366135c29e8539024a04bca6d8a7ca9bf2c54a6ec61120c1536e80f8435299652ec40d54ad865604bc1a04af18a861504578544d94fa52b425784d729ba51342bd925b28de04bc12885bd29b55376854822f08b61174a2294c9885e128aa26d4c9002e5132a6dc2a3078a0e94a25544d895e135c092856b289a3fec05b933d8aa6) (q (ReplayFast.packedGroup 6 0x1ee629e92b88edf1dbc3dc8833101e010c01f87df11260ab23efc7df11561dbc3dc85bd115120ce3ef88ab1166011402180412bf220cc31383612bee0e942dd95fb8bba41b2afcc36f116505ae0b6816b191557de02180412be3182430083668fbf1f7c419804300820d841d2942b11651f7eaf8876f0f72010c01f82a9062e1f7aaf8c8b30ede1ee41b7880f112709344544883845a04da3b7c8b304fe57c4455861306f20df41b9880f0ede20cc194903b0682553c441810f112657d625487dcabe71bfc81155f186f20dcc40788332bdf189c98255eda6961602af5d23d05825222af4c3031cd5579e2d6951aabcb413c12a5077869a41daaaec53d2ab9578e042845a82ff03ec0bf4c3b807630ea856c039215948560f89214a3830b3c8e0509585ca4252999c039266557861a49392a193162496b90c904d1577e20f802b00a5577634f864f259f01440028264a41f05c4967841d200a1cb40088003241d30ae0348c2aabb7156c9438636abb30c6c18980c2abaf408409955d584920cfaae9c1672ba30cb41a055cf81d64392ae6c2491ffd1a262558113098a1a2482a55cb85fa4b12ae4c3150789571e16f82dd06260b32481c90306f60df44ee490392060de446e55c58a82412aa00c07f2801570e05e80bf0bd557062ea8f290b7556feab5831eab7b01bc03a845aab7701c403a8538ab734b5466c55b7916e47b422a55b582b656ce286954d0a1556c60ad8366ab5f5484a9655ad829e0d9aad5c6030c0a0432ad4c60520b1569e1f7857aab03532c011811d035e12ecac055a581b6022aad1c56b2b430fb42bd559f9baa14e2acec3cf0af555de055822b2aed566e2c1857d0ad60fc2accc6090c020d92a76c61129d9565e016959583e2196aac9c5ab0c1956462998539241a0834061558f8c4e16daa9bc6271f7654daac6c4b1096a418aac5c20120c556260f4954183ca03f409a4c098662418a5e3d495178e30228d6d1ad2a82008aac3c4f323ed561601181af29a5560e25c83e0ab03054408652a38c524a8aabdc1e903ca048cabd557f86524a92abec3ed0966135aa07c625281d55ee0388022aaf301c403983a0aaef418c0f24dd580ea3752abac213073955cea908d18aae344448d18536aadf15ac1f5857aaadb16d4a7a8ff8a9f706c4a7d4d19896e3462a37d4f528dd55ae17b82fd0ba955a617b82c497b302ac5ec55678412058203dc03100f555961b8837715794dbe9b7817b02de317aab1c2090206057aab0c20b20c5557e71e85591bd155762358f82aab70c04166555987ba110aaabc041041e041ca1b8166aaab04bc26b95538c160d02aa8d15b2a5a50daa66c0ab299953b630d94ecaa9f055c82d872b24d923f647e8538aa9b120c208554b89be30aaaa4d06303c5551e21a8454aa8b1104922515b865234627a0c17522b50da61b483609e7732ac79d841b1e81550e25d810caa8312fc0d8954115db2bb429c55418a6614d422281b11ff554fe061953d8a9606b429a553b940a4a14505552f80465494a9755398c4e54dea90860caa6b0f3ca92553386ce54c6083860caa5f048c1a0552d8c52503a3c1c7830af954ae2be86090ad60d0ca94c1230045549e2b482510af9549619680229f83184444c83a51f81548ea91819302aa418a27bc4f709d618320cac14f0329548e0a88192aa430cc4011551f88f21272a8ecc6309be3322a8dc30704ed4ce67978f6b070e39f25f6c03b26712f1e2a18bec92972f1c4a54c75830e31d41b042258a9a08942aa551983b6040c0c94225835a08940f155178c5212ec198860c93eb27cc2a089f4aa2b3eec011812509a5544e31c92c91822150460e551182aa0852a87c08508b154360ab8360a89704a41a24bd18c160d8a5e4c51f24e614524a5cbc90a8a2f424a1d44b129615144a14a1f8a86150450f46e5807a1b92a85c3f1026a0ca486f5509835a14e2a83d1030c71541607f81010c19540e198836280f3336403c8d5eaa0315043f654ff80fe0792a7dc4bf0a6953e61438f14a79f124c5ba53038ad20b042ea85d900ea53dc98194f903664f3c1cf865929fe21faa7cd4fb26070b042b485d90baa1204a7b94f90c0a01d404287bd086e0b74a658fdf260615e4251845ca9ff17740d993cf29fb14f483554fb858215a42ec85d5090253dc03a84430036470c1cf81ab01860c4c16d81db0789470e1d891c2a9f301d41d0839b035606cc1d880c30036110c1df87bca9ef01fc18d82daa9cb0074a7254f58c4a16ca711c2c7246d38867118c57083a3882a79c36b29e30db447451cd8a1a473428354efa53a078aa76c61917fd53ae1e78412a9d3428415754e794a60dbc51f54e5826a4ba2a6fc0cf08d24842959c61b0a8a12b49598632a9b70dbc5824017802e2a82a47c1b328d55206a40948f156d52061b79480a99f2d0c1b78afca8871c04a2154bb8c4a1834a55c56f004540461f484d68bfb404427145278bfa149a406c80d0e6d416e314905aa95312e42b79484a93f12e495250ef8a82131c877904a92a315044a8549d8c2e1fdaa4cc36f167951e630d84ad0a8a4acc31b4bad8a8a2eb288fc075223d4a269448636950f1504543544b8a82150c4a0543f84be1632a01c47f0a9d4f1e2408e4b08954d1686f83f2a67b47dc20b50598a1614342418552a06f04d40f15031860e) (ReplayFast.packedGroup 6 0x1e4c2a187890086010478347938ede0dbc30a85430eda418441147898a864ae23b6c5431f81069611d81a501f21db440447798ada48f23b6c0bb016e155402180410a2a14741b7882d06c20d9cafc83a50c1614d445592b8847708ec44d45878926378a11dc1a5047605a428e44dd86da211211dc1a5017602dc2aa80f90ede010c02087770476043c982881b09ba21141b08367074a182c19790ed250a216c3a6888d2bf21b240958535263e1e640d088a289bb186c087803f2612137444684cf10e6203caed841d083232fa26ec80f250908ee3bb80bb016e15543b78043008200fc0c98217107a157438d8fbf21da0e9440793ba834b02ec05b85550ede010401f81a5033208ec9b787768477010401f8199008a010c9b788a926263e3c78a8e3f1b9637fc9d841a58032069409a8137008200fc2c341a581f21e4c45581a51012226c448810f0086010401f836f06f620b43b58361296604ac0cd83a510a61e2410b905320aa1a1c3a641a58f2622ac05d80b70aaa03e4021804100324c4c0d288a304761ddc0958799037e137478a8e7b069a068442294b310b513760208e3e847705d471f41a58ffa4c4c30d80b7008a010c02080191f1e3c5471f8dff09ba37e40d281c7026206fc0b48e7b214619d483f8379234e099c04a8005218d069630d80431e2a010471f80451f1e13746fc8dff0ffa4c4c05c80b7003208ec09881bf02d239ec0fa80f7214619bc33a867b20fe06946c383851e5a0de483b82c50ef20c5c7a7423b8c36010c78a80411c7e01147c784dd1bf24c4c095823b02e207bc1bc91010006442a11dc61b0ede010c78a80411c7e01147c784dd1bf24c4c75f81d903be39ec6ae80c704760dec3b64e1f85e20eb211dc61b25ba1574234871b1f7e08ec31b83791f091ff6989861b0086010440d880b095a3c5471f8df90fee1ff43be812b1c3d1ff640580b70032071c0df8e7b034251ac3fe4793817602dc2aa80450086010400c84b10a6a57f4789861b26261e4c40d8f8f1e2a38fc26e8df90fee40fcafc8130a07f010471f903f03b249e43b04793a62612c429a876f00821e4c86d8799207e076471f877724f305c475f50db8032071c098804300823c5471f834d2bf221123c9d3130c3612c429a819f021e01140218041007e00647c78f151c7e13746fc8793038e04c40cd821703a649e42ae479380863c540228f8f1bfe12c429a80b70082006486d903f037a1e4ca3b8780a1b7010471f8019026207640ee8ebf1aba05c40f7802506f2442a789c4b11012226c86d8789207e3c4a86dc4b1101214d400c81c721b604c2afec4b1017602dc2aa85350ede00642a188092bfa071c09890db113557f625885430f1240fc454837b10794bf62ea82b324693c4e1bd876a9067109c2e940f981f24bf4789883306f20dbc7e095fd0c553f067e094e0a1b757e486d55fd8f4e011402195fd0b6a57fe2ee906aabfb16f441b55f9816e010401f801929c20ebc0de955f845a04ac0c954e1808601041b0510583424412a5fc36f06f61d8a98fc32507154bf607c92fd260b150c3b752fd9e2620cc1b7882d008601041b083a501f2189c44b942b1065436e1b7882c9ffb1fdc7bccfc106c13c4e3b780f91012150c05d80b70aaa20cc021804125723c1e1d2880f06c21fda70fc1750ec137fe2c4906a9bf3203c829834d0bf920ce419881a9adb033c10e90db00a522ce20d8f7891571dbc2a18541112122a62a1876a9127011402180411c3e37e42c48e14906703e4419483d8a86226a419c0bb016e15543b780a90086010444d88730a8620cc1fd88bf0c4e2114251849325f920ce2a1931f0a8601140218041007e4c247178cc71e0e2114145836107060e941d786bd21da216c336909f0e9a428c89e86c92469203e0218041094b0d2c1a48dfe81f302ec0218041007e18a431280f9094a206c422836b06da1f143bb851303364ac47fe88c107860abc15485790b7d129607c86250c52203c3b78041007e0dbc1bd883d094a1d8a407c76f008200fc409880f094b144c958853d0336085c2529056901f1fdc1ba876081f3010401f801901f2203c4198761026a4dba419c041007e0064419480f81f2224c4548629008200fc407819b29c1203e3148041007e006440794e091530dec449c0f90c5221144499445297d224e020803f003204dc09a8587845a066a07cc6250c52183c3b780bb017202a402184ef01f222fc43985870bda128c2ef84931e25161e40d884506da1ddc44680b9016e01140208019069a0d242c38e2f1c2a15041dd88a324aa1e6409b81191ad9161e446881b108a0c8c05c80b7008200fc00c85870b1218d43a687530dfe1cc438b84ab1146224c0c9810f026e132492a841b07763152449c217045a15843cc84191107046426440f98c4a18a407c87f70ede204c020803f00320dd43b0880120ae1d0438b8883026e064c10b84930ac1220e3b7881320ae1cdc7df83750ec202ec05c80a9008208b42f684a30bbe50aca0e834b2abd03e63b786250c5202ec05c80a9008200fc1b7837b107a20a43b1882320ae1ce439b87410dfe3efc38b8883038e08b40c985ed264e128c08785df283a557c66a8561098a03e488048839052010401f8019026e1e040c98119042e13242b083e3188120ce0cd880f910606623efc6292609))) (q (ReplayFast.packedGroup 6 0x232646488f312da04544b548f38222044c52048c991e6232408c88eaad4716b49604de182fa05d46f056a185ce37fab4fc17102915a761018160ad3703cc856569983be04dab4bc1570a2944260639108ad2b0a2c02c5693868e1cf2767c235220d268e0a6810c92f70f441fa47d59d9e0a4465044a5894a1f52467c8cf134604544bd530d8aa65a1c0615283821206f26b3d28326c905e66b3817926195a4620e841919815a3e1fa83d108b15a3643c83f6a5d312bca424d85825e4ba26c0c24d23e135fe68a8d8091731dfc45c4c3d87de56f243ec0b301620eec43e470580de01c40f080730e0a30f26b4c6050c1216c23c5c79500de01cc3c5875e8eb309c4157470580e61c146c28d6902e21d6268bc1cd1a2d34466888d7ead1701bc03982daa76f18149db5689814e0182b43c07500e214dc05a9685816201d40389114ad07133c1fa487d80de01cca68887d0ebd1e5603980710f2932160b98c84ad03008419a567f8492512a9a5c3ef2696496ab3ec021097a30de29c8c370a6559ee116812b252159e60d88022acef008c0dd94d2888715a401082c1066648f48b383a1090206ec221567580e601d48b3567385824ddcb38c2dd2cdf037c044566d84920b62b35d43f1ffd59a62dd8ff90ba5599e1a69142accb15640f98220acc70c242ea56618a7a494ab2fc4330ba559762dd85beacb7124c565540d86f25032b2cc52f1fe5595e11a828504cd595689f8fe505b5594e1bc88e2aca30b04949564fa53a52cc904564d8c920142b25c0d32bbd59264d2811512fd591e116819c9627046458956458ada1752a1fc2c104a51886310943e86330c6416f56438b7641bc1a9860cac8313b47fc563faa0a008ab1ec36306ce083ca998d1d02c158ee25884d3270f14e49c38532ac73092c2be563787de1342ad7d5af0045572e24395caa7a710e49e95635890e11fc90b5575841a55d2356c037007200f462c424181a20b8c11b8029051e0c3c3568240ac670b9c8575631ac0e0a3c326562f895e495e31481570a19409e2a093288dbf185429f90268bfb12a430d90ed0a8617f21f3c3cb08521b7c1f34389895e495a193c3a9064e0e22b16c2c1073e0e6c304810926b61762b15c4872c3958a607e81010a69589e1a49622ac4b01cc18195ce9a13073c0e48d08ac470bc41344bd18c062f42b10c625132e008a9eac29706b241ba777c47127a93b4e18182cc9c9f11dc20a4d1f9a3e0a0c1468eee9a3f3b4c1438ece9a1f343c0e681c91a3d343e68781cf1c9d35fe6bf8cf29aef35dc67451a98bd646a42f655c9853657f26c1c0e71f96007c0618061076a57226c0ccf91b02072c6c74d7f9b16072c6bf4d779aee072c6c156078052581ab0fc02900a5587618485eaac3705cc0be8c5eac330a24aee5617803e0fcab0ac0f70289584e10583971f3137066e3841d1b8158460f68d6cac1f07bc0b88d6cac1b166c13b560b85c60c3ab04c57904ad581e1478050ac0b0e949f75603804a014a58fc6170c2a2c7ab00c327071530de10681bc82f305e410b8d67186d57f61ac83c49a1701ac0348d0a802b0bac00a55f999da339c3528ceaaacf00841f9555f80420cd486f514383de450aa8fc1ef02e6450e8a18142a8ef01ac17186aa9bd70d246f553fd8af609529ddc9090a8624129dac47508b54d8617f8274a62703ec02e815ea613040cab35305a01207949c752f98156428296ec47d07ae105a964d22b07fe49e60068013214d47c62b391f0802b00549b051e1a2da0aa2772c0fb02c5374e183827a936b14d429c847f07a2470ca6949b382ae066a4d5c12d06891e364cb878c934f5494011811f0681267e195860c932f15bc20585b6931f12a44c2d3fd098925de194954e92c704bc827478f8c161814285475184e20d82210c4210ea2258a3c6d52120b51d464d8824b12dd1bbe7dd84d0884310844d845fb8566466a2c6c4ab0fb9162e1b08fef07891596114848f876e0f12210c963136e18443c7876f24f21084247857d0ac618242b385690ad641944d985e512ee3b941b78339130a374c01180fb06ce0d9412c83a50b1a4b2437d8750891f26dc24785691369123e4b185bd1366263c93c8581091e265c1f186110f1e1dbc92d83eb133e50ac31687390e7e1bfc37d93650b1616344d583fb0692269cab98984891f0f8c4b185bd1366263c3088565136a18b439c873f0e6e1bfc7df86fb132e123c96e925b133e4d944d5858f896e499a247c9630b7a26cc4c786110b1e123c272c6ef0c59123e4b185bd1366263c3c6848f092e50ac83582f10692478490d442192c649e44db86110c0a1804832857d0b0225dc2de83e306de0dec4c789b3130a18a44d383fb285618b4835873f0e6e07fc37686fb0e0e1084211858b0b1e125c2dc85fb09c94b761fd89a6a4f3177c4da89b30ad247c62de857ca31f09348ed511d888214ca86dc22d078942de06c84650d55089609590410449415602094d30206008a81fc2e527693f0616182bd002d3c4e100807101d642da783c201037937fe01b911c9bf30944823902e97570d348f848ab81ce00fc1098baa912301cc17f80c290a711a41e683fc907b040c9ad480f83fa463a404c0e72a3d1ff62e792f8889f038422780888f2715a42ea4789808200fcaaf423b81a201520d2c1a5047602ec05b85550ede) (q (ReplayFast.packedGroup 6 0x5c7e24182132556031401c806d08c2199c37b8cf9232a33c4b6cc3cb08514f1e26d82f3278e33f48b793bd19cd4f1e34f9005069a0522892c00f04c9367601f80e5018535b61a383592db233823a5c74b19f633e40c38ce503e6427c34e834702d200dc0628d6d19de0d64674828b00b2193c3498d9d0de2002c1314d9d83e6031405780ab015244ec67b8559044135b60f986d10d3a055c0a7834702d200dc06280ab1ada5c7c3788ced05e20bd40768ce919fe33dc9e3855919ea088424c86911b3a44926b6c0690136000467183ad1ada5c8e1c29721838e06f23a5d72119f2061c84f841d07f633dc0768ced05261d2c1e2572199f61a7401b80c52e42107467b92af01da3394b918ced03e633d403692d12e3e0b94b838ceeae475c8420d841d19e233dc226849aae43055c34e823119ca07cc0b480c5015e02ac05486e52e4233dc076913b2bfa33a2b90c559170d367613f82911b3a33f29c1c04701d2064c34e815702d203b467b80c5015e12647fb8cf3224210743758cfd0ca60164b0f827f1b3b339c36ec5792bc912660768cf701d2339406280af015633c4aef841f0c92194c36d86dd2706126429085590a9e33ea3a5c34706b21d2c6748d9d04d15c7e0f882e70de151ce6768293042e011c077819d02d20314056937d2c0e001467396b70af24bdc67482992bca09d29e3c35919de0c1c1ab835f0d3a053c0a9804102d20d1c03a84810186031467c818719ca1b5467585cf1df24f1c73585a528e51b560f8806b05da029476386d5038e45d41d68ce3070a06f277cc5cf1df14ece03582ed219d1a7634e8c27012e028c22f815702d20d1c9d98cf708c611842338cf319ea33fc7fb92dd19e216142d695df19d21924145909f04d14ece34e8c27012e028c22f815702a605a484a8cf308de155467d5095868e3fdc727840f19e2161431391f700560d5c674828b27651a760c4869c8e970d64674815702a601040b4818703125c646728c2719f61d2c237846b21291d2e67d81f30516033c23d913b068e1d2cb8f8cf4a2770b941758ced227633aa3a5c06d03e6033c01d92d10cca192483f874aae3f11ec184834700ea030c0768ced05ca5c76b26971b8b0a17b2b8cc47b0aa91a760ab81852e3233dc34e8cef06aa0d74b8d8cf308e222ac1848cfeae3747dc7e5571982ae5c5e2318461212b33cc6c1cff919e91a7634e80e703391a760ce8ce502ae053c0a9804102d20d1c050845f1b0633cc234846f08e233d467d8cff00ea030c183830305fa33a46758ced04720a1c84a869d038e4d6c6715715852633b4b89d3d919f95c460c3910eae1f437c011570d80860144015802321be33c2b7fc169221e33e2b7ac03d08c201b406b96f5233e33e467d91e519da5bf4b8490cf0de2437434696ff09265bdab84c1eb03de07b46708ce3031213c40818160adeb035c10b83cd007a118403691e519da5bf4b7a86f5219e07bc0f68ce12e12338ab85ccf90312443ab84c461085a14840f49426ae0f0d646745705890e17aab80c21102c15bd623083cd21960ffc2c2970119f65bd42f980ad015e17b467f5703a35633fab80c461061a0f3486583ff0b0a085c2f98cff23560f12b7fc46100da405c673806304fe0a7c2f98ce919fe57847508cef0b0a46aa8cfc06d19fa479467696fd2dc2339406b8463007a07cc2ac86650de241fc346919f2dee02bc85056fd85c20b941748ce919fe0a7cb06519fadc233942ac81f300da33f48f28ced01ae118c34696f700c6405c13f829f0be6339c6748cff046a578497b919f19dd5bee1728463007a03640578487090233ec67a806d2dba33940f985590de21a34b7cd0a12def05a411056f590a6137c85096f3ad763382b50d6e1007a33b406c828f0052015432486e1213e5a8467482e5046a5b4c1318cff068e121c2408cfb19ea4b4442981fd03f2136c670929d19c55a86b708ced01b20a3c01480550c921b8422f96f30b0a5afc67f8487090233ec67a806d10a6136c26f8ce119f2061c13e930906b2338c67781f72d415bce8908cf509025baab78c16719c15bbe14b8276915711bc4558cfaaddb003c13156eb8be633fab74d37b03cd5b9e2f98cf6adcb034c02a56e3877a33bab70c41d2dbf309cb6ecfed19f15b6e14d8060adb305cc85152df80d64b7ab5bc1eb03e607bc67d96b719c157760be95dd0d261a8410e8ce1038e59341a48cef2db201ac0348ceb19c6040c96556d98de2429c324800526f95b5e035806d19d633d423a92aaac9b09a4844909f00025932b6ad16f19f90a06140828919fa339c61385f322de33dab69c0d905e60a24b68c41d1ddd22ae234846319ea33dc03a88aaad9f07fc0fb8cfb0a5e338ab66d07719c15b2e2cc8cfc907b085c0f781ed19c2338c0f4883cad9346ac67781f726f6338ab63c23102bd5b1667783c119c95b0e1478ce6ad830a5c12956bf8be633b2b5cc20f2d720594b5ec4f119f15ae6b5c8c272d77062467c56b9841e107467c8cf72d6f13c48d156b59fca0a0c67356b38c6233bab58c4f519f15abe2c483c908e21012b56c5012d5718c467d45918b2e1642b54c07f03d13dd6b548cbd083a3dd2b54c4190836333ab53c133209d544e31a86112a255a961478ee0a1af13cc274860c948332240ba8de492db033c86b496baa4249b2479c6290a15) (ReplayFast.packedGroup 6 0x33f47f1910719cd0806bb28cf708c6013467496dd0402081c1028c2719c633ec67780d309be1d0abc1c46f19e611cc2358cff19ea0f5c9c05771859e4752843d08700b11b76102820f19ca05c4670404d809a1b7467296dd04065e0c61346dd809a1b7410b9771184e0a6c0b98ce1041e0f12bb8c17d009b1b740269754aecb02fc05584a2809b0134b6fc0d501a24d46b6f8ce4809b5e64336804d0d5e4364bc98c2726a25d946795351adba0c349a883c4aecb1b74bc597950b5a33fcbb29770af2b02f413e404d861a5e2c36e804d2f2a5e74679978f056216847dc960b19d55e76bcc866d009a4d4467782e7061d5e6eba58cfaa6a307ac107820b04263384954935119f55e6632497932f2a309abcbc2e322c15e56ba486dcaf271b7467e829d053233b4673979181a2581abc5c6dd2f165e3e14c8cfcaf171b74673978b2ea95e3614e8cfcaf175e2c6138029068e013406880510c9219b4bb9978d19dd5dce102820f04163394bb98ce0af1b03441739630af171b74b6e829b091d5dd620a8cf28dbb1b74bba8c268dbb1b741018ce502fa5e2c36e820319ca033c02680bd00a2193c34982750dba080c672821119f601340f5815d02a6237c2a18220af171b7405e80b7016200ac678827704ea189c1ab81592e1d5e1e2d08276aef305d4613576782e6339236ec0ab00c25d9c67086dd19f15d9e672820519de081c67d97872e951b7636e978719fd1b766138171019e07acbbf97792f1600040018029215a339c17482ef0dba33b4bb38ceaaf1705c40269779019e07acbc5805100124b8abc5d785006e01340f580cf2ef2431c83a8ce305ea082c6775789a13a309a026c27f015601340b4909d2f0a309a026c27f01560184026577784fe5dd60558060aeb711c467f404d817a309c67e804d25b65d6a026ccfd0b3633fc026977199c2083c1089770809b33f42cd8cff0b4233cc2388c272eee013467d8213040e5dd4672404d99e6137c67f858503d60d1c0a486770dd65dec202804d001a004485682f5076e33babc3c0bd2e4e09dabc2c17d19ca080cbc1c17519c15e060be8ce4aeff11c4239846d19e633ecb208cf4aef7137c2015765aef60814672976502e25d24613577d8c9219b4901577b99de5dec67282072d555dee10b8cfd053a0f12bb2d749042633ec239820b19c601a495481eb017e02f461380cf2ef6552cbb28cf2aef70ba4baa5779868e5dde05e8274aeeb09fc613975b0dbb33f461380cf017a5da489792db19e616142cd8cff08e2484436e8cf0aee742ec6715771ad5633babb7d2e107895db6167831eaed754b42075769842e4ea41e25767a7520ee495f576580d230ac32e84db00565d8e7fb8cf0aec3121420b570385de33fc1718ced2e4e5c0abafc20f02cd5d76970975b8522339abacc0e922a159960699664adb309fc183848b053e0a7414c859b184e33b469e8ce700525b64679841d2dca193c34997592d42121c6728cfb2ccb05f4b325759860e17b2b6cc0290b3612142a88cf1083e5b9432490e10db60adc67593a519ea1184b6c57578be65d5667e829d19d95b6e14d96bea2af5b746728173007e5d542c2858919fe33f4b7a8cf522ae039467682e52db64e8a8abc48100ea0c24061820b19c6455c9d28ceaaeab08d413396dbaeaa1a7a8a7c0e52db5441e8838cf7229e09fc14690fd19d9453e01e96dd19ca07bc0b9846301ae5d4c674834b2eaa453c33a90b30dae1b1434893b307060dfc110821d0ab25d5c03480a505ce0bd46768cff05365c9ca8d575783aa1a147df86c7246a0eb417a9328a29f5b7467281ef007a05240a184df00124aa467d80a500e2083417382f519da33fc072914eaeab5b7467280d702e607bc80286930292050c10e84df01e24aa40e38cfb26b633d4b7a8cfcaea70d2c11a828305e2098c34f90dd200a433cba8c0090285441e1a596dd19ca05cc0f7975119d208d414182f104c6441c34f8ce3200a052426d84df19f608348d1575199fa0a7c7e9574f86963382ba6c4db0aa95d2e3188cfe8bdf16142f75749853e33f28d2d1a502915d1e0fd8039069e4c2c86790d521ba003c135530b8012002c98552f780d608e497b974584fe0a240308c26ae870b8417c82fb19d233bc11c834f1ccb09ac3398e64ae8333fc056846708e633dcb9fcfe719f55cf62518cf6ae7707bc0f8973999c20d64677573786b2059ca98c1052a615cd601b87470de233840f681f119c633bc1ac929c846f08dc175828504c942168428054ae070394613802901d233940768cf7018a02b40f781712e6a33a4b81846108c633d4679827704fa4b7413f834709b60144843969eae0703140728c2701d23394b9a8ce902e207bc014806b015e02b4b818cf304ee09f413f834700a21d1c32482ed0cda33bc0a4835306b6136c99e570381d233940728c2702e207bc035803701da33dc062841d241e137cb0f8cfb0c92436437893b305de5c0c677573583de0bac350573382d205c4b98c15f19c15cbe1719630ade3136c26f96f0a80f0c1408494070c1a54b4312827ca80f008418285a504fa47748d59406ae5b19b4b94834706b25cae670817502915ca67dc97278b3633f2b92c2130b9e5c7e29c855689ff011427f50398d4233a227fc3970a5a120c10992ab2e3e33d47fc852f28a613fc83185d12071))))) (q (q (q (ReplayFast.packedGroup 6 0x1cba872c2ed19d5423e0fd90d900722dd49d98ceb0c921b8400480110de20bc41738ce919da423c61390e52f1a4b92872c5850b5a1c9c679508f85365c9c9724f8583f600e45ba8171210e423c32490d90dc219b40a1800900223e1467f95e719e6118c39393b30b0a4b94675508f96ea577c67890df00a610746798cfd19f24f642d090d70825421e0fd803916ea000400380030052050c673867721664b8437585850e4e33cc2d68cff1f0b119c17a90ce901300ec11c806b16ea0a2c1a48f85227a338c86e921b276633ec0f881fb19ca338408186f9ae2233e2371c2f72ee108ee144823a8dbb16142c48ce9053a4b92330cce9046a33cc973869f0d4641fc80286eb0cc21b7467d84df2de51b766748cf3046a4b9c34f900521ba11c4179816900765b74672825d19ee2dd467c81892e123384867834d2ea1198623882f30b1200ecb6e8ce5080a0034008866119f6097467b8b750cca5c2467c466182d24d4cb79463f85fa439227fd3b319d51236238803d05de01ac24681ff09f30eac677448d883a2dd4238803d05de01ac3788649091a13e42c48ce925c2339c014975d00a913e603582ef08e2123401e8b750cca41fc33386eb0de2192420e804d0c7e1c9cbbd8403000e338426d80532eba05a4674969302c9123601e8b750cce1bac3788649083a01342c2863f0e4e5dec201827f000e338426d805302d205840b28331020e0a443a495e519cd0eae5ba83bd19ca07cc847966485730be414e831f0bba4f641fc847f057633d489086e321a21bcc13b859f091a33ac17793dd0c820ae41c283ab034633bc671852d2c85123623f8cf522421bac329841d16ea0b3c673802909190aee2c282bb26ea33a2246c29100a90aee2468c270b0a118c5ba803d009a162467f848705fa46ac67784f9226e030c675807104720aec67144f985e2010467081fb0d41123602696dd054e3394b4496f519ea11fc8968d9d19d20bf42c48cfe84bb039c7f3405f80be0f3c1eb8cfd04ba099e3308ced19ee33e494d85992dd5097622d880880bf553402f820599d2080e2d08cfc80bf120c207850119c213e426d954d0b0a5b74672803f009a017c67b820316ea33f42c98599200633fc1798c2b2e8e08146718cef04fe01c41ca80612a7241c2102d54d0b0a120c20784db0a0233840f7820519de2dd496f8c2b19d613fc671420380be33dc2338202840b0d3c9ca962280bf120c207850100be080e1028cfe840341fc6c3405fadba339467081ef278d01360f5804d19d25d9467b8b750406097461396dd19ca080467d8211042608346708cef19c64aa4178834f00d2017c856848d2285017e12e8c270156017a100c25d184e02ac02f976519ee097461396dd19ca15642328b75009a33a401d81eb04023384107820919de338c178806921190806bb28cf708ca097461396dd19ca2dd41008cf3009a33a405f8267041633bc178834f0df2161420a88b709b633d403690b484cf0134674825d184e1b741728ced1fca339c11a8ce32eca33dcb6e8ce50ab211941008cf303d602fc1a6919d050619d433b907f0db2099c2c28415116e136c67a85230a8d1b76671806925525d9467b846516ea013467481eb069a42b212ec2032eca33dc5ba820119e6013467480bf083e33e46788cfd0aa23fdc8ca85850b32136c27a8cfb19fe3384bc1978505e65d1c6158cef0416338a102d38119f9080ebb28cf70406118467a846519f60804679964119f1080ebb28cf716ea080c672820519de083c6708173042633ec2ac820b25520134b338ce8840b5d9467b8b7504ba081461386dd040633940268ce9007607ac05582f1014a1a4c37c8ce1042233ec2ac96f88df30134674976519ee2dd436e81eb05e20d3cbbb90888dbb5d9467b8b75040233cc0268ce9017e01b4034809b19ea338c1eb820904163384677974709b6103a102c20319ca5d9467b8b75009a33a41028069000200246718209041633846778171275e47fa102ccfd04063394bb28cf716ea0804679804d19d202fc1028cff0b321544678908705e233bc10986dd19f6577c2ac86f8a10f5d9467b8b7504ba013467481eb22650816bb28cf716ea09741008cf3009a33a401d81eb017e5e1417990cf2262436414295df00a6339c6788003079e15e4207911b09b6498c85884f519c1080ebb28cf716ea013467481eb2dba080c1028c2719c2505c6774b7581a6035c9a8425d8b0a09745ba8c2698770b3c1634b75adba33941008cf32eca013467480bf0156104420a88b7079e0f6426d8cf508ae4284036816902aa338461d8cef0416084c671853b19f6148c5ba425d8b0a0804679804d19d207ac05f825d082222dc1e78cf519e201b4015828b1bfd09760268ce905e2098412e8cef0dba421cbb94201809a33a41008ce1041e33bc178976519ee080c67280d7220e309c20e846325f216248ab8cfea5f30a2c97a5157817e02f4b8d51078402338467c818925f10806bb28cf708c6013467481eb0402339406b910709be33ec109820d19de338c95482f1069e01a4856816902e24be46135107aeca33dc1008ce501ae118c8838cef0416338c8ab81731855455e0268ce905ca33b48838cef2eca33dc1008ce508c6035c9078c27009a33a47f28ce705060d348ab5107aeca33dc1008ce508c6035c9078c270156) (q (ReplayFast.packedGroup 6 0x253c3308ce6a2970a04676828b2d6a309a89ac45f0d0633a40818ce3012a44d40fc81ed19f63394243848308f25b7467f8cf319ee309c2c496e125f144d622f83a319de1a0c674803b0206338c03480950cca433c333907f21961bdc3a28cff226a11f423a8cf319ee16248a5801325ce0a041df8ceca29702bc3938c272d76428289ac10319c61a0c6748cf508be01a404a803b0cce1bdc89a852319f6120c67983cd085144d622f842a8e8b117c2428487090233cc67d874519e90e8e3418ce90076040c6718069012a07dc1d186a9226a117c24284870902199c6798cfb19ea1bdc3a2c5230e8944d61d18107020a44d42c88cfca26b17b41d146a98032007402680c516ea030c23d8cf68747006400e804d19fe0e8c0628b752296030a1d1ccff0206338c0fb868319d200ec034809507461aa433290cf20fe432c8eb84db2d5a33cc2c48405002644d28ebd6ab0d0633a401d810319c601a404a81f70d52199483f802123ae33cc2c4834926fe4e8c140828b19ce33b4956cfe5184d1aa6082810308e611c42368cfb19e633d480d92dc87471aa43128627074633fc3188cfb243758d4899c04d0aa90e8e0818ce3074a1a0c6748105200e33ac1a483a28d5333fc0818ce303ee0e943418ce90076041c08280950c1a15b48038ceb04720e1c35482b4a02b0414081802108e6119c2388cfb19ee33cc80d8fca8d5301a404a80f10d52434433f865f035211c4236852119e6405467a5007873a0b321d1c3a505660e1c1d18b188d07040c6718069020e041404a8683068e0d7c0a783590c1a33bc0fb900719e600f490d82710a8e15b467f913327d611c46758387255a45d633286d722e94ab6062909d184e5c54500521b8d060d646778019003a013490d80c516ea030c67b847b08f25e6a90dc277200e33cc01e810319c61a0c1ac8cef03ee0414083835f0c1a0d1c0348095243633fc9568cf708c6199436b81f7012a45d41d68ceb070a173476952ad8206338c341835919de401c6798277243633fc00c801d009a573c23d80c301da57f290dc27f007a07dc03480950032007402684710cca1ac4bab8cf72296030c95780ed19ca4584676514b99ee11e4b5550078d060d646778105020e0d7c306815b0042169cbb0841719fe120cb554683820e041413e868319e616be2d385af0c191a0e083810504fa151c67f82750206338c04a914b2e92309c90d868303f233ec23c8cf7200e5afa90dc0d12ea91a0e2a39749184e33fc238803d04fe01a4341921aa297041c082827d0a8e33fc13a8019003a0134061914b184e5b6c0738cf6a297007400c804d01860314083810504fa151c67f8471007a09d413f810319c601a404a86832296486e83a802919fa0a64673514b803a006402680c303f207b467d8ce5255e4b14b5f4683809a05a40b286250c1a172e2ca8cfc8a075af467d409585c2172c67f8503012a5c9c13e42ed809a203c0a5974d19f502562e58cff0a065c9c19883470b9633fc1768cf30d06140c051809505c209dc13f978d19da0b8c1738ceb19de17342e7835906b6183467a8ce102160f34671914b184e5b746728d6d0cde1bcc214514b82ea431c0148ce725b633f22e5c6830a060b842ee82e919da172c90b86d9af1a09da2e5c2e919da140c17090070d060bbc67585d105d233b417a8cef0bba0bb467985030146027c04a82e101e20d1c198835906b6183467084bf0216338c2e585850b621b648f28c268db305d4908814319e240147e6938d0c9e33dc673841d2c3d172e13b92e104fe0a6c6738c27005205d486342ed8d06140c1768cf50b961b6467f45cb80424ab42d685cb0662452a36cc01d05c2006402682ed19ea11f4061850305d233b436c831d04e91b661768cf508fa1a0c1778ceb0ba20084198976a85db1a0c28184270db20cc41768cef06b2486c67f82e919da5c4c2e9521b804216b4bb084bb280e0432176c3310d06140c01082f505da33fc67585ad0b9a452ea969760a1cb006400e80e722951b6621386830a060b8413e92ad242d1a0e28182e10d0633fc1748ced0db2401ebc682748db3140c3418cff05de33ac9f582f5075e33ba341c50305c203c4341847b090a121c2408cf719e633ec67a86d904fa0d1c8cf90e519c2137c407900710a5439628182e10db209f4081835919de57a4872519f883a467c61351338662040c1ac839c8db35c9c28146838a060b84b9385e88a8f1694ac9450385c233a41798cff243617ac67482eb19d60bc46779395072e008400e80192996486c1798cff009a17342a38cfb0d0612eca08850302191a0eb9284bf0aad151e67482eb19d60bcc67f85cf19ea0bc46779395072e338c1c282e519da007490d8019258e33948998cf70146027c07880210ab2148c73386830dee1b642168547079a136ca528cf2a72b33a41728ced009a0074170921b05e233bc00c80c305d633ac18d902ea4370064674913319ee0bac67582e519da0bc467782f319fe025417080f1009a121c67d921b07760ef41668347066233942e685592a660d74a8f8ce0a4370bcc67f848119ea121467983cd090e33ec1758ceb05e233bc05180f1070a0e5c67185231cce1a0c8abc6f7085944ce1798cff009a11ec89d4e6585e6137c2c48e64a26300e401d970719c1441e233847108da33dc6798cf500ea) (ReplayFast.packedGroup 6 0x33ea6b6c1e119c207d4034809501e242b485f817326a1198631f8ced033e455c182915d03c233840fa8069040a33cc01c80952e4e33fc330974908e20a6461386f119ce19240ba96068c7f18fcbc690f28c7f01a40f08ce103ea02540cf9157060a457401c820519e618fc67b8463014a40146b682188c7f067c8ab830522ba01a41028cf303c2338404a8019003a013407691bf0c7e030c67d866108be552c8f283bd02f145762c2820519e6078467080f10032007402680c516ea5b7c35480c319ee33b4330847908ea0a748798cfb19ea0d1c8fd515783c2067cad58cfd22ae5b7c676829d21e60cc41b2515783c233846778cfd0b3633fc20b820519e611c40fa809500d203c486a84db09be33ec89a8ceb22960e1490d93eaa2970784670806903ea025401c9212a26b0784670806903ea025401c91749857203c67d848705d91986ad58d690b62181c08642059856198410250e583c20d34670509b85f60c046768ceb2dbe0a2496f466183c233841a68660a0370a2c674501599de4aac675500383c2338400c801d009a400a615c02118561042801d1bf01da33bc896834f19d130ae330834703c23384060827d144f0d3467446618cc2120c67d81e119c2117c0fe847719ee2dd4078809508fa33d403690ad02d202bc85097788cc30784670809500420134207841109b616145138cf70cc2309cb6e90e501ce339403090a103de09fc1378169234a33a2330c66119da008420784bb09b610440f08ce101e233e42768cfb03fa052c80281752dbe16140f08ce1012a586467485af0b5a042467f8ce308e630aa330ca2719ee006400e804d0cc203b4397863f2e81289e010840f144e400667d8ea189da33e2513cb75004210442c2840f0976136c0f08ce1012a03c40fe846521aa01a49858ce319d204242d746818d0201524d7c28904761a0600282628cc3078467080f10042198417c82fb05ee33a46778ceb081e104426d85851af219fe3398d868cc30784670809501e2008400c801d009a030c6ce80c501d2309c672817103de42b40348ce30212042c8018cfc882f0784ba743a38b5e10420fbc6810dae47e20f0c1e103ee33fc17e8ced060e33a4143830919de0c0c67591c703c207dc67f830719d2040c671830919de0c0c6758387047202541d1869a83ef07840fb8ced05f60bdc17c8cef19d633a420b869b0cc216141a48d868cc3105c34d81e103ee33b417c8ce905f633bc17b8ceb0cc233cc1a4873c8cc30784060915c882f040c67181e103ee33b417d8cef05ee33ac1c382f919d208e404a83a3a1a20ad20fbc1e10182041c0828021074633a40fb8cf30cc216bc20b815b04f119860fb8cf3074633a40f080c1004209bc20841f781e2040c67181e1074633a41828cef05fe33ac1c381f72dbe01a404a8661184e00dc23880a50cfe06a4290830d0be618c467b83c5129f3f4467d466183c20e8c67483052dba53621d1c1e1015a5d14b6f81f703c203040818ce300d2025401083a319f611cc3308c270d0633cc8d996df25be33ac180937f19dd1a0eb6f85891d42339c2f996d519ed19860fb803b0206338c0348095219e432c332907f009a1984679858925ce42240098005068e101483a84db02d20592330c1e10182013433096b1236119860108151081d0e8e01083a308ce11c467b868319e50e8e01d96df03ee07840818ce300d2041c08280950042199483f83a319de07dc0818ce300d207840608021233233cc2c4937e874703041808ceb04724b9c1d18cf283ef078406080ad0206338c08381050042006400e81f903da07dc67d8ce519de1964b6e92c7060a33fc6138ced19d20e8c67996d32e790e8e2808cfd2002105a0f0c01d003201340f080c307463394957866119fe5d64b5f43a38cc233fc80a83a28d0714047e543a38206338c0f681e1144e33cc01091b30d0633a401d810319c601a404a801d003201340f080c3018a029433f8a2719e626bc67a894f074633bc083810501e2008484492df068e33ac1dd83850352148422585d10c1a141467e859d082d289e3308cff129e007400c804d03c2030c06283a319de1a0c674803b0206338c034809501e21624238901b19ca07b40528a27211248ac853867f19f60d1c00984050a8a46140d4501b818a5b749578e67adc23bbc61349af8cc233fc236801d003201340f080c3018a0e8c677868319d200ec0818ce300d2041404a80f1226a33cc4d7815b20360eec67d838503f2426c73349afa26a33cc3308cff08da109c4a7801d003201340f080c3018a0e8c677868319d2040c6718107012a03c401084170b0a26bcb8f8cfaa26b198467f868319d216244a7801d003201340f080c3018a0e8c677868319d2040c671809501e211a44d78cfb144e07b467296dd255e5b8497a8c26944f01a484492c9068e5ae24d7c03b00d207e484480a5068e19fc1dd83851ccd253e00e804d03c21a0c674866119fe0a046768d9d0a751986082810703c233f42c885ec8a770a2c61342a1879a455c33341e1a26a0e8c677868319d2040c0838b750d5233dc67f847908ea14ec8a581e1184e03440678ced04330ef467241e199c62dd467b847519ea11e467d852308ee33fcb6e8ce503c20354676821923ca16d210cd6dd19ca03546768ce916ea33dc23b8cf30b1226bc51382190542))) (q (ReplayFast.packedGroup 6 0x29417f8ceb00d6025417c8ced2dbe07846708039060a33bc0fd86670dee051c06080f1009a042c672918b0d05051e0278ce3040a33cc290852f27ba33d2085c0a505fe33ac035809505f233b4b6f81e119c200e41828cef03f6199c37b80c1070e33ec0278ce3040a33cc08584db0cfe3fcc67a852127b9042e05282f919da5b7c0f08ce1060a33bc0fd82ff19d601ac1838cff015a0e1c67d804f19c6025407890b102d23f6cb5f81b11fa233da052c38719f6013c671810b02120784670809501e2013420b80a5028e33fc2a381bb090e09f41a390d503f633bca038554828f0294150838719f6105c1028cf303c2338407885cb184e1074176858508061b9c37590050ca6198413a834702ea051a330c20519e610740f08ce104fe10b60ba805885db5d5c13b40a585420e1c67d804f19c6081467981e119c2025426d842d027e029467f85cb184e05c4672867f19ea1904bab858504ed02960f08ce1085a04fc0a0838719f6105c1028cf30072025407881bb090e029480282ec885b0a841c38cfb082e013c671810b02120784670809501e210b461396dd19ca07bc2e58cff0a8e06ec13e83472159172e0278ce30216008400c801d2db609d413b85cb2a7110b61028cf303c2338426d82a1070e33ec20b809501e2198421681ef03f65b12354c48727bd19fe23f96588cc30e1c67d804f19c601340368cf508fe1976297854e885b00e485686670cba0d1c375800704fa161439342a1870e33ec20b804f19c6081467981e119c200e404a8019003a013467b921d08f2339406181ef01ce309c0b8842d09b6153c290852f19ea01b4150442d870e33ec0278ce3040a33cc0f08ce1012a03c485886e500da106c67a8cf10a5e3f3220bc019003a01340628b75018611e467b4387870e33a420b8305085a0d1c13a86612dbe5d52330c04f19c6105c2168347070e33a4182827d021604242a3922d19d601ac67f858504ea078467081fd040a33cc26f8039012a03c400c90b10cce5d5c3758cf70e6a33d40b98f1319c910b61c38ce9082e0c140f08ce103fa081467984df009e338c0858109012a03c440786770dd610b486a806b00da00346758cf5080a0e5c2c293eb04fa17441ad860c885b5b7c330867f19d9105e1c38ce919de105c21696df19da0be4330867f8b0a1b62216ccef040a33cc07881e119c2105c40790b3070e33a40fe84df0072025486a93b319d60bfc0dd974a870f43941c38ced040a33cc2168cff0b1219fc0f08ce103fa137c04a80f10cc24c2c86a467f840a33cc0f08ce101e20bdc17d8ceb19de0d3c33f880e885b0e1c67681e119c207f41028cf309be025407882fd0d5206ec86a842d069e197eb718ce48377013c671802100d601b467581bb19e910b61c38ced05fa1aa40f08ce103fa081467984df012a03c4341438783c233840fe820519e6137c04a80f12dbe0e1c61396dd19ca197c67f842d0d0705cc858442d80d601b46758cf5085a173c769465fadbe078467081fd040a33cc26f80950c7f162414081a8885b013c671820519e6078467080f1070a0e5c677834f101e1b4c90c4387adbe0e1a0ddc4810b9e0b340dd844a870f0784670809503ef07f435041a9a45649e4202404f8352013c67f863f19d2078467081f5012a007402682fd0d5207dc6ce86a1184d07de0278cff03c233840fa8069040a33cc01c809508be1204243847b0cce33d467d8cf70dd60f3426f919f07f906a60f08ce10c7e33a41a68ced035218fc674820519e607846708019003a01340fb8cef070e117c23188ab01864abc613872919c90e1e67696df009e33fc0f08ce103ea01a41028cf3012a03c402690d509b6137c67d84870aa907de0d496df009e33fc31f8ce903c233840fa8069040a33cc01c80950032007402681f70cbe1d0c89a914b0de6136c26f8ceb070a33ec3a282cd0186173c67a83cd085a1484a6641f7840a33cc0f08ce100320074026845f08c6030c67b80e7255e309c99f8ce483535b7c0278cff0c7e33a40f08ce103ea081467980f1009a0c241818cef19d60d3c1c381f7226a06a4237852121c633ea027c63f19d2078467081f500d2081467980950b1211c4615873d19da5b7c341804f184e0d3c84d8cee8e7b30ac060820519e618fc674858903c233840fa80f1009a0bdc17d8ceb19de08e4ba18387069e399426d873d19f61a6c33d935d035130ae1028cf30c7e33a42c481e119c230ac1a6866098570784670863f19d20d34027c20519e611c40f08ce103ea025403480390cce1bac332907f0c7e33a42c480f1215a42241358281002608d467683ff19ce013c9564661840a33cc0f08ce101e2006400e804d018a2dd40618cf708f211d467d91fb19e918fe31f86612dbe33b417c86d88cc3067c31f866103c2338461582ff060a33ac677834b226930ae6158cff00d2078467081f5012a00e40cf863f0cc20294802820519e603c4026827d04ee0d1c198975721aa203c0868cf709b633ec25f84790a9d30ae03481e119c207d404a8039033e18fc33080a5200a081467980f1060e09f41a38c2a8cc3081467981e100320074026845f08e211bc67f8cfb060e09f40618331021a12fc25d94cc8c7f067c1028cf303c2006400e804d22ae0c148ae863f19da198413a83470662043425f84bb1ada117c23780c3299a) (q (ReplayFast.packedGroup 6 0x1ba4375907f0ca60164340816907fd1b4e172830d090233d42438cfb233e01b45ba845f01825bec61380292d4237fc358c1f319c91a0e0fe81ff2e7119be94d8cf8821705f40678347006e013c026866f19da0be436a9107021633fc67b846308c2119467c8cf319ea33ec2d684ed25b919fe1488cfd19ce166c970410b81da0be4026845f220e44b40858cfe8cdf0c34b024661870a486232ecced27de0a4c0be973b042e0d1cb6f8047009e0d641ad835319c2064c85e86b12f2e33ac382970d0c92193c3368693214625b49af8ce28b9747f467d454f815a1b6224ed72f19d5105eb9d822087ff0d1c0af43878ad21602180c5990aa24e042df83db0b010ade183960c854308646768cfd08f6122c02694af014e02a405692af01ce339461382a119d233e415b8ce105da0c040f98cfb09e25c62180c2e505265b7c1808cf1005619349be430185ca05f4b6f83470526013c6ea802319ea0f3c67984692e390bb66768ce5184e33a415b8ce105ca0a4c01b817d2dbe013c02691fd02ce33ec26d84f52f0607cc67995dd0dca161420d85c70b7e33c42bc82a8856f0d3439442a1815a166c2f64281ad9a309a10cc47b040b03b4251420186b25aca0a5c04f009a136c0a5816083c333c40ddc44d0939052e0c38cf8814b0be413a835919c205d40528cf304ee1614026972719fe441c90880cf0431029617c978719f9025e1e6846d0dc20ffc2c48ce90b0a214c26d803d0db601b404b8ceb27ba1484052937519d9051e8318ce2814b438402696df056e1bc467381ff25b633ec060854e812f0f3423686e107fe1624674858510a6136c01e806d05fe1b7497292db19da09fc67396df0de25cd4672804f03f607fc67086f919f5025661380970142028c052810b009a025417e91488217013c00f807519ea33f42348cf30b324592052c043207102566728c2719da042c674809519de02941a38ce5184e028422f804d0aaa136cb4f86750d620a4c8b140a5984e05c404b80a32ed258c4673409599ca309c0858ce908be02549bd8cf508d233cc2d6918c812b013422f855509b602540b88097009e4aa467180a5070a1cb41dd900506a60d6c32782932e19042e04b80a101461a82052c0a108be15549d084db0a424dcc3964095860e0c24674933f19dd013e1028cf3009e338c04a846f08d233ec9bd8cf4812b013c67181e119c202540788019003a01341c38cfb0542051c0a58cff0376121c06180a519ee4abc8aa80e719ca33b4613817126b102960a3838719f6052c67f81bb082e0a840f08ce1012a03c40528ce503de1a0a052c10b028e052c67f81bb070e33ec20b82a1014a33a41028cf303c2338401c809500320074b6e95cb2dc2309c676919104021ba4375907f0ca626bc09e80588403081467980a519d25b8400e8019029633fc1c38cfb2b9633b408596dd184e40fc2c281e119c2025401c82a1028e105c0dd919110a65b2467a410b829633fc0528ce9070e33ec00c801d04fe042c67296dd2b96309c1448cec8217051c0a58cff03760e1c67d84170542081467981e119c2025407881ef241e042c858414b870e33ec0a384170542013c671820519e60784670809501e2006400e804d029633b48aa8cf7040209fc1408ce503de483c6138d9d01ca11fc84e8cf502d201b48584281828e0e1c67d814b19da0a840f08ce1014a33a420b8095040a33cc2c497472dc508060a3838719f600640278ce3029633b48aa8cf7040a33cc0528ce90b12105c15081e119c202540d481ef19ca5b74733414b840a33cc0528ce90b120e1c67d8147082e0a840f08ce1012a006400e8281035207bc67296dd243a309cb698cf6828f0a840528ce9040a33cc0f08ce1012a051c0a582ed19fe1624ba38cef05f60c046768ceb050217cc8558cf70d461bac96b96af19ea3f34678414b81820a840528ce9070e33ec1028cf303c23384078809316ea5b7c67b8ced20060bf417b814b19fe33ac33a858904010bb615080a519d20784670809501e20c241818cef19d607ec1a79146828f0a840528ce9070e33ec0278ce303c2338404a80f10a5e33d4036814705da33fc1848cef03f6449a176c04f19c60e1c67d852f19ea148415080a519d2081467985892271051e06082a1070e33ec0f08ce101e2024c5ba96df19ee33b4801814b0cde1bcc0a342a1814a33a41c38cfb040a33cc02684db05422dd4b6f841719ee33b4060900305fa0bdc2a78cff19d616246c3912b028d0a861028cf303c2338426d80a519d20e1c67d80950032007415081ef19ca5b743548c2719fe0bb490e8cf72dc20a2c77742ed81824f7a150c1e119c20294674834d03c2338426d838719f6025407882a105da33fc0dd86a92ece42b2176c2a1014a33a41c38cfb009e338c1028cf303c2338401c809501e200642c482ed219e42b484490cb21ba05a4140826b19da004c11a915507fe339c67b841d2032309a176c38719f6013c6718019003a01340368cf508fe14bca6680c285430e1c67d804f19c6013406082a100da197467a42a1854233b405680a519d207846708039012a03c486790ad21ba05a41768cff060633ac89e827f05125e22176c20519e602542c4828104d10a860528ce9040a33cc0f08ce10072025417e82f719fe33ac2c4806b20f2361a085c16900c6309a052c38719f6) (ReplayFast.packedGroup 6 0x7dc67482f90b421b620fbc05f184e0a2c15b8cf719da052c022805f184e01341108ce7057233ac24681f719ea01d406182fd05f633fc6778467101107de1108ce7057233ac67681f7091a08dc15b8cf70296011467e805f184e01342138461101233bc17d80c30f7e164c2cc85db0f851236175806b056e33dc676814b00be309c01b845f0906202427c8cfa857308dc17b8cec84430adc67b8ced029601140fb805f184e01341104237856e33dc676814b008a07dc67e805f184e013413f82a3053a339c67482218442192484f823725de33ac67f8485226d088602f8c2716ea013c026911302d205d41108cf8856f33b47ea814b8296128c0a58cf303ee013467b82b919ea0adc6758073226e44b4674804119c2017c61391210dd6194c20e8b75091a19041788cef077a4c3cb4a448d83de07ec32f42b785660ae467a8cf300be309c67b841d029633f4026848d19d20a749ec82b7225a176c438448d83ee017c61391210dd241fc14590aa857333dc0a5804d00ea44b46748cf303ee0ae467f848d0ffa33aa246c46300be309c20e8b7505d64be2239d3b321ba361a17bc2f72ed90ae602f8c2705e60a2c02f8c2716ea5b42142c05f0a75052e0fb8cf3050a03040a5831f00be309c1e18ce5077e0a441458cef19ce33a416793a9021633aa0a5c1f719e6017c613814b19ee2dd420e82b9090233d489086eb0ca601641e19780857333cc02f8c2703ee052c67b828519fe0ae467a847f19f612346758473059e339c01482bb0786193c67286932cc911ce060831e8573117c67981f700be309c0a58cf7083a2dd4992863b19fe4b9c6748cfd084e0ae4244414b83ee0a1422f80c1017602d467e805f184e0134150914908ea33fc67d8cf5029600ac0148cf119ce08062bc85c88297052c674847319ce1b8c3908cea8297052c32486e121e61cd41008ce088e74bbc9b8847282970f3402f8c2702961014373900521e60d1c34182012e55052e02f8c2709be33840a5937d19c911ce11a8244850b030405d80b519fa017c613804d04fe0a8c14e8ce719d200a41428cff25de1a8c84f86eb0c924df467282bb19ee452423a8cfb19ea1cd496b814b19c10aee20e96e4850b017c6138029009e0134150848719ee33ec5ba9145083a5bc41a3847283ef07dc15d8cf283ef16140fb8cf7232e3f5c45b845a83ef017c6138cfd050a0a8c673802904fe1244674858516ea17bc22f848308fa121467d8cf519fe0bcc1e58cf1079e104c67c84f503ee33821e5c41f07965b9432486db085117be02f8c2719fa0a141518ce700521244674827f0b0a01342a88cf1083e5b94324909f2bc233bc17d85ee857712446748285062a198467b805f184e33f41518ce7005209fc20e82bb2dca33ec324864f213e1a4caf096650cbd08861108ce087575ccc6724285892233a42c28cfd050a472418f8cff01820bdc2c48cf30aa233c42e188b722ce0eac67b845b232d0eae02f8c27083e2e7a142c49119d20c4c3308cf70b0a33f402f8c270b860eac6798589083a33fc1428ce7059e3f7c2f2848122cd0a16142823500525b9412286970ca10eae2c2849119d2198467b804d116e17bc24183ab090a33fa1d5ccfb19ea1184036805f184e00dc17983ab2d6517be02285ef018519862c2804d054233fc2c48cf308ee1cbc2f7c01f082112462c28cfd053a0be497092e505ba0c7a239d6570052421213dc16902bd099eb9b8cee84bb19840de405f80be33f2110c4f502c1017eb6e8ce500be338401c81ef04ba33dc5ba8267054e0a7c1528ced19d2339c0b996fd069a4e8c34f907f200a1a4c0a1822100121244332426784ba33dc5ba96dd19ca017c67081ef007243f467696fd08e633fc13d8cf30b3222dc1338cf500c633ec96885590d1a5bda13dd6dd19ca017c670817300be3384b6e8ce504ba33dc13d84df19f6136c2398cff2dea33d4240913284f75b74672805f19c2097467b8b7521fa33b4b7e846303de4ccc2f79359216a00441a3840500c21614056827b144d17be87e8ced2dfa017c670825d19ee118cb6e8ce503de2dd4999847319fe5bd467a848100d6003467584050606173c2f74473a1fa33b4b73825d8da60a8467f805f19c25b7467280e702e6097467d847322de339c0f78039007e0134b6f96fd1fa60a7c674834d27465d4c86e8cef2dae433a02fc05f19ee33e40c48fce84435b7c110405f8daa5b74672805f03e633ec2808cf32dea20f467a46ddad6233ca02fc05f0da51b56027804d2d760582369d1e519d9017e36a96fd061a5b746728b75009e01343698cf30dba05a402f822119f61a3423287271ff2059c67a92d122620f12393d6dd19ca05a4110868d2dfa0c340ab87270de200ec67483c5053e41ba393c06b00d233ac6718705a45a0f1236ec04f009a5ac40b046d3adba3394b7a8cf5009e1b4c678803f1ba91b56b6e8ce5009e1564b858cfa8da7118c01e96fd2dba2dd4027804d08320f2467c8189202e05840af8ce709b60d1c1fe86e9219641fc867828d27461ebcae48ce88d03118c20c917e87ff33cc67483ff19ce1b4cb7543ff85ca00f45ba845f015e013c02685f319fe12042438cf519f601b41e6919f07fe199437890cf20fe19248658cfd07fa5bc41a386811fc6309a1ffc04f009a07cc0fe8ce519c25b740a58c2710a6)))) (q (q (ReplayFast.packedGroup 6 0x339c0748ce503e200dc9088cf119fa4e342398cea827f015409e8cf300be309c027804d02ce058434e8169018a153c2c29211270633c470d8cf4827b013c026816702c21a740b48055015e017c6138cf9056e3fdc09e80ef0932360a09ec04f009a05840b4816700aa031405780a900be309c076909519da3f2c727913b05ce15bc313826719d101560a5813f19e604f467b81f7027e33cc02f8c2700aa33a40f081bb19c207ec677804d008a4aac67581ff0c92427c5d541bb83f204f467b81bb027e33cc0a5805519d20b9402f8c270512013c0268167068e07fc324909f04c609a4002858525ba462467a83cb19e107fe0fc813d19ee04fc679805f184e052c02a8ce90512051cbb141f9827e33ccb58813f19e6078467081fd200107860f08ceb00e604f467b813f19e601140a5804d03f2030c18196ea83f3052c09f8cf3027a33dc0fbc4852dd5078609e8cf7037604fc679814b00aa33a4172805f184e0a24b6f803700d64b7c867858521b2051c67883cf23ba5baa0a3c02b083e5b9209ec2a1027e33cc23b804500be309c0a5805519d20a24b6f804d03f207dc9558ceb028e16147eb8cf10056078437a90d921ba014409e913c83c304fc6798477028e161420883c703c233d40dd8428834707bc672414783c233d409f8cf308ee013402281f903ee4aac675805519d208e40dd814b05ca017c6138289009e42ac34d90d10de60ad41c2842b0a42068c0a341f983c233d4036813f19e611dc0dd80450296015467482e500be309c14496df009a07fc96f81f9202907fe0a5805519d20b94b6f81e119ea01b402f8c27006e06ec33386f7027e33cc23b858508220f1c21441f98376052c02a8ce905ca017c61382892dbe00dc027804d214e42240028347069e41d413d8ce083ef33bc23b804d03f607fc6708cfb0a0215520f0c13f19e622dc2c28cff03c233bc09f8cf31ff206ec0a596df00aa33a417284db2e8e5ab467041e1827e33cc1eb8477037601140a5805519d25b7c02692ab19d63f2c45b858525ee33e427a964119c207f467d41bb99f2117c0dd8cfb08ca5cf20ddd77f19fe04fc67984ed2d964b0209fc04f009a04fc05081f903c2136c0b0869d02cd04fe027804d19f20a0409f8347037633840b3815f09e2061c3588cfa837704fc02a8a26827b0d1c027804d02d204f4b98413f850207dc67b805f184e052cb6f805519d20b94144823b054233fc97a841b19e20ae409f90c919ea11d40dd413f82d2013c02684db027e088215cc05519d207dc67b823b00be309c0a5828905ca09a484f86490d461bac14096df19f2013c0268051000e5adc2028ce509b60adc67081fd19f611e49ef42b7830e0582140c05519d207dc67b823b02960b9402f8c2705125b7c027804d03f2078426d816702c20d1c0b4964c8477162411b41e1847611a42378cf503c233ea11dc1f719ee052c02a8ce905ca5b7c31f823683c307dc67b847900be309c11d841b03c108ee0fb8cf70296015467482e500be309c14496df1dde08de1508cfe83f3052c02a8ce900be0a020fbc3f90296015467482e500be309c14496df009a5b4c1ff841d08c633fc97a858503ee33ac03983030186010467081f90eae00dc37890cf1bfe464432490dd000a01640a0826283f307ec11d8cee83ef0154674805f184e052c14482e508c65b7c20e92f50b0a5b4c67f83f907fe013c0fb8cef061208dc11d8ce123a601c467181f903da33ec37c8ce4847707f48d58cfa846f0154674823900d6118c02f8c27083a052c17282892dbe00dc027804d0de2433c8c8864921ba136c02c826302d2050411041f780aa33a411c806b08c6017c613841d02960b9414496df006e013c02681f70de2433c8c8864921ba136c02c826302d20d3c110c16119c107de231805f184e10740a5805519d20b9414496df009e01340fd8ce103ee098c351909f0c9208ec02c800702d2058426d91f483ef01541a48ce880ab07dc1838cff02960154b7340978cde33ea02accfd03ee0bfc675806b060a33bc1838cff05c2052c02f8c2700aa33cc2d090fb23da22dc1ed8cf508da025c14c8279068e4a8c1ab8ce103f642fa04bcceb2dbe017c6138ce7051e1a9202ac1f705fe052cb6f830d00aa09fc14c95f880ab07dc17f8055046e052cb6f830d044257e42bc95e504f101560fb830719fe0c1467782e102965b7c02f8c2719e200ac20d82b9056e33d404b86490526015215cd6df00be309c13f864d00a90ade11b827900be309c678841b005607dc1838cff08e20bfc675806b060a33bc170814b0216339414996df00be309c6ff86832d9e253a11bc1f7060e33fc23882ff060a33bc17080c10166010c0a596df00be309c2c2859f0b2a09bc139823719ea06ec678802b0792106c1109220846f33fc2388ceb00d60c3402f8c27084e176c11089f9141e106c678823705ae274a11bd6df00be309c01b804f0af25c3c12a832b14020e9c355422180be0a4c61341f7808601340fb8cf7217233d411b822119e508de0fb8cf70086013423b80c3003e33f42d091ec844307dc67b973f03ee33dc0a5804f009a0a8467c8cff04421a0c0f981fd19ca33840c3815e84430f3423482e92dbe01b402f8c27006e199c37b842883ef33f40a581f70b365baa0fbc27702960c34b5f96d919fd052e6768cfd0296) (q (ReplayFast.packedGroup 6 0x107426d8ff719e500360038ce100aa0314057805f184e00dc67781fb001e33b407680e919ee33940b8800d19d20d3c8ef8cfd0026339a006c00719c2017c6138055001e33b40748ce502e2003467780c52752339c01480490e8e0144004977c809309fc879400f801a014c02a80c500be309c01b800719c233bc0fd810b219e437485986f10d1a192400680af009a33c409e8ce9069e16e484489af013203342c28049001e0aec6bc8cf309b6462209ec00d00be309c09e802919ce04fe02a80ad027d04f60038ce119de07ec02f8c27006e0154062810b2185013602f8c2700560132085c00d19de001c67080550152017c613804f00da00040048cf51baa33c4029804d0c9219b40ba920281330d3c131405380aa02b402f8c2704fe0a2413a8ce8809b0154062805f184e013c026814700a24abc1d5400d99de0034674809900a633c4027806d19ea386c02a4053813200240008347000e33840fd8055018a017c613810b19da03b40748cf719ca107c0b892e300a5042e04c806919c600241a3800719c207ec02a805f184e013c026810b255e33940b88143220219d40e386d704b9042e1a3800719c2017c613810b0cda05d40a1410b80be309c3248293028d02661a3800719c207ec02a80c500be309c01b86f1219e1a348598099019b001c67081fb00aa031402f8c27006e013c0268cf7255e03b46728ced21764854671972312d902660038ce103f6017c6138347013242fc676409980aa031402f8c27006e001c67081fb219e42cc1a3804f009a03a42a78ce50c4e09c40b890bb1f0a338c19797211d8d004e00986f1219e42b432490dd0006003caef805304d633c420e85850aa233ca009c05501da33dc0038ce1018a017c613806b001233ac0a1938d200a33c432795de801b001c12c8360800f015402f8c27000e03a4672817d013233a402f8c2705160264674800d213e004c1a3913d19d6015400380ad06360b1404c8ce900260d1c00686d100aa001c0748ce5070a0ebc67781f11c3d026604c8013068e00343688055000e03a4672854f06b20d5cb9d8cef019a0e141d682f519fe151c2cd84eb1b99033602f8c2700aa001c0748ce500260d64677810b19d60c6cab44013802604f46744013809a013c0af8055000e03a404c805f002600343708055000e03a467280ed19ee026426d80c500be309c027841d08c60334429840319fe33d42c293a519d60bac37281f30b9504f6026804f02be015400380ad00be309c9d48ce7005209d402a805f184e001c2a7858501da33dc074809909b609fc8a28013833a13d4679400d80aa001c0748ce501da33dc04c80c500be309c027804d0c9200346748cf909ea33cc20e801321e65ccc13f80588027015400380ed19ee03a4672809919f213c467d8559001a33a434680c500be309c0be8416801b192402f8c270516015400380e919ca03b467b8099018a017c6138cf909ea33cc20e817d00b1001e04c86dd19da04f467482e500be309c144809909b6001c32486e1213e00340a5823b04ca004c200414b8132136c00386490dc20034676813d19d20b9402f8c2700aa0a2484f804f009a33dc077846307fa004c13183472d8d0036003864919da04f467482e50132136c02f8c27083a33dc67c823b09e2003467d400780be309c676813d19d20a2402a80c5009e0134003815f02d2016420e92af19fa0bb467c400799da04f4674809909b60d1c28182e500be309c144805508de052c0f98ce5255e5b8415d89af000e47d4351414b80aa031402f8c27006e06a411d8cf7083a078209ecced0132136c02a80c5014e017c6138037009e013409e815f0c520d641ab8cef05ce0a4c0a58cf303761924b8696ff02fa33ec672846f0d064abcb7081e1a322000415d41bb829633cc676813d19fa0134027815f06b233bc1738357013218a426d81bb0b0a1654006860d09f633ea0ddc05f184e0134027815f05260d6467782e700aa031401b8cf9221e33ec237868328ee4b446758cf50c623be467f414b809a013c09e815f06ae02643148055015e13f48fb83a2827b026402a80ad02ae04f4679820304f904f604c815702d233b402a80c5015a017c613813d0c92581c673813faf1e09d209ec6e10132055c67684db027a33ec09f82e905c633fcb948cea827f0154056800d0b0a09f2006c46f0dc20154062805f184e00dc2018405083a003495786b10de104f604c84db00aa02b402f804f23fa4abcb70827d08c61614201409980aa0314053805f184e013c026816702c205a409e8cf3027e33b404c8ce906be0d5c149970d0c921d2c02a80af2265026609f8ced027a33cc027804d02ce05840b48055018a02bc02f8c270512026411d8cf7083a016432485550e95026609f8ced05ca017c6138289027a33cc027804d02ce058434e8169068e0154062921125ea09a4b268cf1083a427c04c8cfd255e1924a398ce4827f04f4679804f009a059c0b0869d02d20d1c02a80c500be309c0768cf7083a04fc677835919d20a2c02c8649213e4ee402a80af015a1624b8d8cfe827f01540748ce501da33dc09e8cf3009e01340b381610d3a05a41a380c500be309c01b81f1027e33a417891df19ce052c2c2858919fe33f415181bb19e21264aef8cf521b24e9427f41bb8af2170a0a5c055018a017c61382f123be) (ReplayFast.packedGroup 6 0x1406231920e89ff4bac32c44fb82e207bc88544f9896210e49c384d680b315a402f838711620b4c02c44eb8b36374a24ed05309331d34364870f0a4e0e2a248c0452a6912360de81c3041a14ca239d1f7081d11b609194aa88d7233c235811302322432235c93b02222baa234c18506c110b623784df08090aee15d8463264510ae6af8fa51efa474466c4429820250da20bc23120bd100e13683b52a191006abf802287ff492c127858087fb03f40df43cd81ba02221e5d1f708250eb625f84bd00450eaeaff85ba874f596c57943a38bb20b742408ef485db1f54145828319290ae616282cb06064de215bd24b0afd0ad6645855919b90a861d7946b02060d92142d52506850a062bf8609068509ee2b7840b0b6109ae011811f2bc9099e194905a84cb00840984263822604544ba425d80ea11fc961425994460ddc57c423b847635bc0bd8c5c847705bc0ba8c42846f17c42fa8f548443147409e420397d6150c60241ff841a500a0fcc32f181107de806855483c3180c305836483773e9c7b186311f4506a666b8cdb0c6232da0d1cf75083e33120a5d4331205051e2b685690b7d04fe0768fe6827b586c520410b895e58da066c51324c502961968123071d028608e9290813353bc0c940978426155204ac2c10bb1017e21c85d880b3190c05680e120520b1a02ac45508b6038432140538c1218041b1404f849647c2026c5230d31004e2f285ed09021762007c433242d0036228808a800f003c1a3804d19d2001c670800d00aa004c9d48ce72e0633ac18e93608027017c009800d009e0152007c05f0026003402a800f009f33b407782e9046d003e0268ce9001a001c67080550152029c02f8c27009e153c04a8cef001e33acb8182ef19ce33fc9d482950b560d4c02c400f812a33bc0268ce9001e001c670805f184e004c672817100aa0314027805319c6431c0148ce7052a0b3c6fc409580aa03b467b804d19d2003c0038ce100be309c0098ce502e20034051809f018a0bd48438cff00a21924847932a80a74b2cb549296809b004c006804f05e20bac6778ceb009a338c0f492ca809b001c670834d001a0bac675805505ca33b4007805f184e004c6728171018a431c015802919e2339c9c68cfc801f017c613901b001a017c613800f19de0b9c17a8ced0cfe33fa009c00d00aa03a467682e505ce33a46778013001f003c0294013801a01540748ced05ce33bc1718ceb05d233fc1728ce9013e001c670805f184e004c679804d0c925cb426d84df0d5233ea026c055255e017c61380e919da004c679841d000e3384062842c802700341738cef05c633ac1748cff05ca33a404f800719c2015406280af014e017c613804f0b5a3f0c1a9835b267a05d426d970d2e5a1922006c00719c20154062805f184e00340508013009a02949574013819a33b402f8c270512004c674404d801a017c066805501de025467a8ce5013233cc0038ce1184e042c674804d0c9219b484f8ff9116e136c2c291250e5902560038ce100be11b42358094809b33940858ce9000e338402f8c2702e2033402a80ef19da025c006809919e60314028804d000633c47eb93850b0a136cb0c90050e59042e006809919e60154056810b19ce44bc67e410b800e338402f8c2702e203346768055018a127404b800d013233cc1018fb880270334676800d00be309c00996c2819b0034050800719c20154062805f184e03b467b80a5814a40e204bc00d068e025c67480cd08ca33ec04c8cf31d425c5a066c00719c2015402f8c2719ee4abc0768ce50e5233b204bc347013233cc050800719c20154062805f184e025c67380a519ee4abc0768ce519da05c4b0386490cda052426d90fb19f9029604c8cf308ca119c67d8cff0b5a19ba04bc09919e60154052829504e2033467292af08ca025a066c05f0cba309a052c055015a026467982770b5a33fcbbf8cf88133001c670805500be118c238846f19ee4abc04accff012a33ea009c055015a09fc13b8cfd225e166cbad8cf2801f0154056827f04ee189c05480a700be309c02783530131003602a80a9014e017c613804f001a004c674800f04fe014c1a9835b01330a4c6768059ae1e0294678405384fe0154024c0ad04e9003e0038ce100be309c0ba800719c201640d1805900a61924370800719c207f467d800d002633a4024800f01320d4c1ad80cd19e6015495780a9014e017c613804f2e1e33c420f83c907fa136cb5f86a919fd03360038ce103fa33ec0fa8ce30cde487c2d7409980aa01640038ce103ea338c006801319d201240078ced018a017c613804f013233acb978ce72f1e41ba04cc22f25950166006801319d201240038ce100aa031402f8c27006e41d40018029215a339c1a3813e80930154027806b00d233ac67192cb252e0f04b54401380be309c0038ce102ea0a1402a80c5002633b4326828500aa031402f8c2700a2014c000804880a701540038ce103de339495781fd19f6031402f8c272bbe016467896e119e6465467c4049802633b4142800719c2015406280af00be309c01b86f1219e41d45f6864921ba001426d805904ca0fec2c297748027001c6708055018a017c61380e919ca07bc350400f800e338402a80e919ca07bc0768cf7018a02bc02f8c27006e1bc483a8649000600ac02c90b119e2))) (q (ReplayFast.packedGroup 6 0x3a540c786551b5d38167f28e031c0a0b8c7094e039fca0bd417782e91c064f5478f4e9b83de07ec74d4ea180d24302733c0750c1a0f746154e6583f20e6c8314d838ba6360a731c0711f8a35e41fe4e55834251e2026cf431e9e3d1c0268e5e9c3f18a4286932f0c16376a70ecf870be63d0a698c06b00ce01b46984dff9f76135a01ec3c9007937766aa8dc50caa3ada6edd2a32b5d375e69f8e910caa36aa01ec03d08e243326e9c6271b530ca41b24d878bbe409a6b6c0751ada269a6c1d3eb05b535e61d6860c823700b408d4d6f84aa159c9fe4d6d87ba55fa690c6551b5116c6313939f0b6209542b789a69a1703dc8a1405d830203ec02e816099ff0a449be4cfd820204da67dc56915c2194267cc095090248f267bc24b23e215a4a1a4cf59f720aa2679d51d19b933c667881ed03ea3772678d14d1bad33be6778de903da376a677c1f503de3952676c1fd216d33ae16082da99d309241a24ce7897e0432672c29f0b420184056827680fb488c03e4ce380e64f2a1cac20b072a4a0a063c0c71ddd2bce2a28af299c315c443f4a4da05229349294825869a2092575caeb1fe901260248060992b0d3470e4c2b807e58fa613cdc71c763c4476f86611ec930262b884410bb5301e5308a4f06da23ea602c0bd01560c7a0e6c20f02bd046e07a81cd02352fce94184e5016e20f4a9244cd8652413c30684cd235d2fb6160879297d7181430485b2979b190c22c4bb38872485a5d5c4730b752e4619886a6971b14f49394b858b8e48ea5bac9bb070e26fa58aca410e711ff625780cd0a261ff443f83cf09a12c460718060893b150424e4b0980de0b5a580c2b32c892bde010813695d755349974ae18bc6485a24ec1a109392b560f083050d612aee059952115752b0e8108136957718a483e896a8d77031c35d4a418dfe1b2a468c8d12c92044c0888aee91a324fc46881191221289e067934e935f36440b58de6932f10e422c497d821230da4bac19f0a7a43a4881904a92db03e498b495d9f7209f41838792929f181428646b98d720cea49dc4f1241249fa487c5090a160f5c23e900a919f0dbc10348ab820a5d7a3bdc6090c0a4fac76985b28e1735748848cd689cb04240e144e18752412a260d499040d0fe62898ff9294a18242e984e50a2605a426083f917e643e45c443f987f21854256854509c1140e25686150a7e1386270870b0ef5130626083f90a062e8c60f84ad0a7e186c27087090e3e4ad2272c513081e3fe424194a509ca490c4558b9089cb144c2078ff90906104ca5284e5242e490c60344e58a26103c05a804510fe3fe42078483248652944558c130c160fe430884d707c6124c27248ab8c12174a448c493176521fe090802285430cc415048538c3651ea41ec4352cf92066065960a902f0b44a6a427b8c4a09ea407c2d304a5203606396029013060498947fd8a2658ba3e1c625132d1efe24087fc8f5f0a0caf04757808622423a5c1df07991d1e0338d0a838b08240e24745803e4aea3a1d0212a151cf625b95908e6b0cc4a99472785e6432237cc0fd2a311bde1b794f28deb15aca5846f3879e0f6426b46e9970a150c5c646e59ff24e1422c46e18ba6176424293c88dbb12bc8208d208db703749b441ff8a5e07fa36cc1f52c291b5e16a94c68dab08a41e246d3a1664374b7691fe88a30f4422883f28da30e5c0569561058a03f4b5442c78606173c16346b18c064eb20d1cf7503463dba1e5c6010c120f2a354c5432bb5081e56a8b151612081c57b86318a860e2e30d9060840f2c54103838b12fa2b843188b01096e482c21a8535102e2064b3c46318c225094584462f875250aa1c5c6a90bbe2c443128ae10da62c0425b86b10da249fc2998b150c5e18c40cf84350c5a1ce4364881710322c342b3860d0642532c1c58ac28da72c242a086d1979a2c22358c20716291aa63548b1515c218441038b09102e206431687371f7e409c31a8b01074a12dc2998435161a59dc56183a9157634342b395728d531aa458a94b50e3d1aa6584890f0436506c2b046a18a82576a103c53d0c221a820fbc20703ed1a8e37586808d432c249fd8b148d3b159c98085b1060e5c1234dc80d0c591a662b3925a8d2f09941f94693841607020d1c1a31f0d1a0e18b94668cff08e47dc839a8cfb182c19781bd2b3d19d608c81d284c3177c6124051886a0fac22d4011818e009402886490cda1b84033803703fa11bc9a984df20ea00440a48261080919be901867d2389199e312850c8ccb083c1ac917a8cc30a0c1a68e630ce64e4a32fc1f303e24ae232ed591087e54fa329c105066919462ec85d30c830c0c2f6463f8b92171c31dc567290917beb4091f68b97143407d91cc8b730c9419d45ab86ca1cac1b34239860a09f200ac239002915462a0905c8a9f0ca4aa8453b875e0cbc92c452d8752298a293c4b724a5140e4ae8c010a262f9227fc05f0c0e497a1c8c309042607941c883bb03664e821c8c487012e07940f480fd075e558428184ff00e218a41c891ab240a34641a989972ae50e4631481e503d203f41d795610a5e14b428184ff033e01c41d285dd0a7a46acb1592050b32164419083550a1a149c01183e10a760acc94b94010af241aca83839116dd14ee02f916707ed149e26794b88a0707941d2937b0bba4bec22c906d10fd) (q (ReplayFast.packedGroup 6 0xfe413a85c1106a17242db4471825a40ec233c60b09a510b614c965c8793174c2ec830305890bbe1b9898085c73dc4b488cc8852f0fbc9a641fd95a20dbc59141fb95e22bcc57d40f39d76356432a8dc68147174cae3409d981e150460c40499c8a3b146b186551ba100f60c583c4806300fc14b80610092018c05380ad015e5bbc0188ce50b4e00f41e795211bb6103a01ec627014e00fc6b7832923ee269a018c29700c200fc0738031014e012405696ef0b4a00f41948ddb0c4e35e403194cd20a218347dd859b209e063c6158ff10af601ec7d786e90a822fba03dcf7d1f2210647d2404d9106046435c403d807e0a5c0248061014e02b4b7780310b4a3f9407382550b3635bc01e82510c4e2c4489f83c506a60b6c3df845923dd00f61f6953680630a5c030806301ce3f9401e8031031e38747c94031813a00f414b913f1fca00c46a885f31a7500c604e803d00f6013414b8061015a5bbc01f8063014e01242d885950c4e05a41a380c51622019c0188d8b1d6a03cc23390ad03f607f474c82ef1d6100c604e803d00f600e414b804900c6018405696ef0c4e00fc05385b10b2a028c0268347018a07bc32a8dc31b6a119c0188670813b00f403d829700c2018c024834701ce2c4489f8d4d1f0e3ab40c786551b7900f614b8061015a5bbc01f8063014e01242d8913f1622031407383470c4e165402680a300f600f4171858502d202746a48d231ab6001c1e481ef08e203cc3998ea1215a19dc689806d0dd6354c202842d09b607fc6ab409d852e018405696ef007e018c05380490b6244fc58880c501ce0d1c3138595009a028c03d803d05c605a4033809d1b1a3af40798471215a07f474d8eb905df0d4c6bc8ddb29990276033813b052e018c588819702d201241a3806101ce0314053913f007e0bbc238809c85df42d426d8dff0a290b8e01c8169031e3e9c75b8d551856541423881ef00ce1bc475090b50d1a39d426f821d1f46071c9ad920707c1028e2bc84cd04a900f603d804d052e018405696ef00c601242c280c51fca2c4489f803d01460b8c34086e7200a0bbc0c785f31ac10bbe1a380070e6617cc69342e381460a5c89f804900c62c447f28061018a02b4b778585009a01ec01e85f31a95028e14b804900c62c4403080c5015a5bbc2c2804d00f6118c01f80a70b6216543138169068e02bc055806700fa028c0c782e31b1203cc85681fb03fa3a5c75383532c86139c6bc94cc85c7118c0f790b5215a136c26f80f30aaa36e2051c463027605a41a3803f1c3e3a9485a84df0aaa3dea01ec0a3031e3d4c7488d3f1e7a07bc03384190079028e0b483470146001c68d8d390d461cca051c46300ce01f47468da703de5a6a03dc03f052e018405696ef00c6029c02485b10b0a039c7f28b11227e028c17182ef1bbe34047068e0f031e57946b58579039e382403d92230d010bbe14b82ef1fca2c441e2803f052e018405696ef00c6029c02485b10b2a189c68342ef85c60a5c03080e71c8617cc71b42e3852e01247f28b112bf9028e7f2829700c6028c70581891e85028e14b806101ce028c71985f31c55028e14b806302d22c4489f93d5030206246df8d4f1eba3abc0e79596809b0a5c0318049068e3f94588913f009a0b8c05193d503123d741738f4285c70b8c1748d511f263ad432a818f1b850b8e7a18e8f1a76063c69040a39c660ba4705404d852e018405696ef007e018c05380490b62165402682ef05c600fc14b804900c202b4b778627014e4f6c1948d7900c641440558f29014618347de839c85c73f9414b80631c0638140c482e285df00fc14b8061015a5bbc03180a7009216c42ca8627009a4f6c1948d7920a25b042bc816901ce03140558fe5162244fc09d8dd32c863ef4051855705de0ba472e8d2d1e463a1c79081cb225201ea2abc2e3031e413a171cf5305c63cc2051c29700c201249ed83292d8202b4b7786271bf240b47339244809b027c01f829700c202b4b778063014e01242d8858502d20d1c0738fe5162244fc051804d1a860b9c04e85571d86063caf28d930af203cc75586a30285155e14b913f00c62c4403080e700920d1c04e80ad2dde165431385851fca155c0c78f6d06a6399c69a4557868e57942bc85570caa1ccc6a586a38d4619da2abc0071b7601f603e8680813b3e9c75e8d5b031e19546e4404d85d2028c01f829700c202b4b778063014e01242d8809d0b2a189c1a380e7015e02ac7f28b11227e34541a996431af2376c69b8dd71856399c1e98d8308ae0e5c2ab804c9a6f0a5c03080a7007e02b4b778063009216c42ca86272c860d4c6bc80e7015e3f9489f818f2bca15e422e95591a6b0ebc6c14d1585d20bd469b8e8b1e6a19540c78da481470a5c0318fe501460bd41748d1527aa062479a4d15852e018405696ef007e018c05380490b6216543138fe51c1e381c683c3532c86376c7dd851481470a5c0248fe51622028cafe8e1281470a5c031809f162244fc17380a302d206240c78de91a0e35d401693568147390c9ea8f6c813b028c04f809d052e0184031816900920d1c0558fe5162244fc69a8e031c0a4f540c0818906ae053c1cd8dcf2d523b0c7a98f31037a345484b4d359a6a0bbc1748e871a5a3c9432a818f1b3d34d66a182e31e6234d4744818f0caa368a6a1cf531a86) (ReplayFast.packedGroup 6 0x1dac43987c5055208fc30c822112da1ddc64a812f0466161a110c0b70152010401f81a5025e04b411982210eed18660878619034a04b4af7851d11251866021804106c20ebc42d83a52bee011444d87df0a7a206c2dc86b31f7e18dc31c86190bba22fa3b5c5b1008a010c020878112da12bc3b5879901f2144429e882d105e0dec7fe482f808601047bc8762905b0dd41b787608f3325b405c80b7015204bc11983c5074a1f7c1dd882d06561e62416c763264e378a3ccc76f12da185c1ba931b0ee2576c9b392e88ed725b43b3876b0f130dd441147818b621e040d280b70152010401f812f025a08cc11087668f031dbc2d880bb016e02a4020803f034a04bc09682330a3a04f4454855526363e8a2d8c21f008a010c01f87890f02043c3cc8515105a068c9cd83e31ca20aa43da84c90dfe06948ed87390b6120b6430898f10c51e663c48781043e010c01f8799105a1eb4154824d10d120b63c487810f320114020803f105a068c9cd8e51067e182c4a7482d8f1218443c487810f32087c41687b518ae1f4a416c7890f021e6405c80b70086147c1338feb078a0eec7ff876f021e011401f862d10521ce431286ff09920f8c17185c7049a16fa414c045008241843ee853d26c51e663b7810f043e006409b813501f208b41e283a50f3220a43d1836f0c2241843d3853d113520a6021803f055208fc30883a50c5a1ce439b86b50dfe3efc414880727ca16e41d7884e9053011402084c5094e49742884799808600fc3d682af285621b443447818f12010401f876f0f3206640c98515042e1e043b588230c2e21bc29e8d1306820dbc400476b808601041b0876b11351e063cc803f0082064c10b81990a2a1dbc3c4821f00861e04413836111360e9429e86112511209e01f80410326085c3d3836f104e1e8a3c0c799007e01040c9822d042e066428a876f0f12010c15782a91ca21db43c088278682344c29e880b8c2221ba3c0c0430ede1e2402080f9101614f47bc877d27ce5274437477d8f020dbc3be480b8f120114020889b0a2212dc405836f27ce1e02405c80b0fee185c2a0886e8f33087c0228043008200fc28f936f0eb61d9c15782a91ca2068a3c4c045007e21cc021821f0f8a0aa41578e51034608fc020876f0a2a147c3c48799045a2bcc1e2819310360e940878493104e0ebc422861d2bb614f42a092551145209e05c80b710b60eec2dc889b0d6e14f48624789911a011401f88730086087c3e282a9055e39440d1851f0a2a02e405b8019038e1e2409b8feb078a099c44383ba8f13087c3e2876d0232206c62b87f08edb011401f8c411b7a36dc20d8c42843f1dbc10f8873017602a402180410946124c3b683bf06c221143c4828b069222ca3c4c043008237ec1a58ef08edb22ac021803f1dd60a2c655421f86fa1e2410f882709b6145430a876f06e6511408795f50eda20a2413c21f0f12010c020803f104e14541b9819b18be20b4149828b29c20ef47764827843e1dbc1b98afb1046209ca6e853d0a8220bc25b92531081341e2e3857a95f70114021804129c21ac4939876b874a1ee210fc7891a421dac28f821f256218a498847898f122bec3b5821f06f257dc683876095f725b40d28373025a413c416496d8a2625b49aa47899a421dbc30a84db016e010401f8019034a0dcc3c4903d025a06f40c9904f042e21bc29e853f15f534863b786150086010410f862d06c249ec39b4d1b88c648423b8c77728561dc268ac12f08ce49022d8c5b10c59317e01f8043193e010462f94c9050e0d34656882d077a5382689c04500824cea683c04300821ac48ad421f86e6087a111c3bd0279087e422837d0ec5024e1118093043d22fea2888be9157010c01f82931155340620d8eac95e7010401f822d15e5315e021803f062e315a672c41f18b13256a60881a990704bc26b486d90da16f43d644d9825e13624b6c12d12d9315e12482a895f74e244174af38252064a578c04300820e941a783610ec5226e022804300821ac49384897849a0aa2443c32b2baa1fc2442c885112e263c4434885a0ae1ce437f8885112b1edc94587b4910b093444a928b1109224e0228041007e21cc3bb889b117e0fec66281751c591fee02185df0ff6224a459c043008200fc64b834d18a922ae1438c9c8fcb010401f8de118ae05cc6414733a87e48da375c04300821b9e1a583491c011ae602180410d47325477b4681a5a6181c9294677851e327a338c22f29fd19563068399058916961fc94450a2606921fcd03b07f233a419685a50fca008a2d8c6150c2e20b22d2d03b0c164f5c674903b0c1240f42abc3c9154111c623883f920760cb40968345004655f412942e385c6334c4598f8a88e30fe481d832d025a008c379903b0c1618241fc812d068a093c238832d004640446ff8dd50ba62ef2238c12d209e0d14674903b0c0a093c2e484cd04f2155c23880af235111c62ab812d209e0d14674903b08e20fe412785c9065a008c289903d00c21694455819304520eea2d2c4cd04f2182c80886052352179424384812382490c65783c5042e28dc44c86110e821c5c516886f0ac215049e74557a076182c096832d07f2008c80880ad06260c2418183c505b608b404444cd8c1218142db90311ad10fe6238903b0c0a1824096904f207a007c059878b0ebe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4200cc0191bfd21fe00c8ce290e7006470f486d8032398a434c0191af1218e00c8dda90c300646b6485b80323382238c01908e11ff600c87fc909f006443f484580322aea370c0190dc119f600c867c8cbb006432e42b780320ada142c01905090eb600c83ac87ff00641ff426b803209aa12ec01904b910a600c842890830064a554837803252ea236c01908d91e3600c878c88030064200482f803242e2416c0192e1d20a600c896a904f0064a9c48258032492a411c0192619206e00c94108ddf0064377481380325882403c0192c49200600c95d88ff70064ae747f7803226d23f8c019134d1f9600c91ac8fbf0064ac247d78032560239ec0190e791f4e00c952a8f9f00646ea47cd803255ca3e5c0192af51f1600c952e8a9f00642a747bb8032470a3dcc0192a291ede00c95248f6b006463a47ad803254823d3c01929951e8e00c94d28f3f00648a9474580321d123ccc01925551e4600c92268f1300649124659803219623bec01922a91dde00c8fe08ee300647e440c38032030a3b7c0191f751db698483648ed73e6429b4767803202149488c392bc63c4c0f34763966a2b3a3b0c32908e51d761bd836f12251d6e2b695c08dd70b04a4480948d730064b3b463f82321f722d2c5a5072e497a2d8c4872229169621c805f0bae15b48d54587a4a64f4c303843900be584c29b402380320eb488e802288cf088c306423b86660cac0984223803245a2110c0190045087eac581e8834b0fa426840f9872e070205dc0192a5102a651b837b13c9011607d8160808754c40b0404188363bf201fcc6302fa379a00dc8251bd637b200cc46701f20c5c00d875d08ce02ec10280a90efa00640218041007e06941bd8375008a0ef41b087f7264e04bc11d4045808200fc09e930f099e01120d2c467003202a43be81a5077a4c3c097837b100106963be804300820d843c440a988ce006c020803f0a3e02a405bc3c3027902a600d851f08ce02ec102804300821d9c98d8f0d1c6e2bc41df8f62808b1f94022803f1bc616c420c841f19090066233801b017600643bb80b710e61dbc10285868033006c07c80190b4a119a00cc01901521f7c11040b78786119a00cc019003604c405b801b034a1d84a5f95f7043d069600c801b02620dec00d846700860104416930f04461fda054c0a9034913761bd8206843f010c0208361074a006c02287710c4e16ec2ee9396816f206c00d877708ce010c020930f077a0d8426e40a988ce03e40548345054649a4827801b043e0ef405b86eb106d087e23380f9062e006c987875c816f00fc35c8cb91b6605ec3b140a9816e006410f8043008203e41b083af037a119c8ed82a3077a0e94af7918f0152119c07c83170c86006c020803f0ee21e4431f87cd1bce072c682463f807e18e60ba81731915087e10f8638818f0bcc06346398036119c07c85a5862e1d7210fc21f044303e4233831706ea1f2a10fc01b0032088409940f98036087c3e2875b01f218e2111c3bd06c103e610f801b0eb6119c0218041007e1dac3ef83610a3a088a00dc77d01f2087c00d87b70c2a18b439c86ff0b4a043c3cc88948b4b03e410f8041007e169428a8198803703e400d8467062e0a8c31f876d0fa61e6609681a48c7f119c00d82a3062e03e43be88990e721bfc31f810f0edb0d140d2463fa5161f5a07cc96d08ce087c07c87b5062e1f4a07cc21f08ce1db43b780f909261df400d86110c5a1d0438b87390dfe119c020803f0ac2156c10b853d0326344c087833f098a0a8c253863e81f325b42338041007e006407c81370f030f0c0c940f981f21dbc3be80450086010401f822d0326043c3c084a70bf2144429e92b9074a0d843d1836f0f3d1e064c2877c8037006c3bec467043e1f1418b87f08037006c233803f00820f0c0cd40b9849e1e0a00dc77d08ce087c05d8045007e006c3c087990a261dbc3d380b9021e209c93483f5040a0b8a3d3c467043e1db63d683170f9d02e63cc876f0a261df43c08467043e02ec00d80b9068a209c12683f5040a1db205cc7990efa1e04233821f0f761e9c37580b9067e1ee468940b988ce1df43dd80b901521fec127831e8ff702ec0548045007e006cb4184a305c51eee05d8045008600fc00d82ad040a0934b4182e28f331df410f8515025a16923c0c21f209e476c3ef95ef021e04b4442477d8f02119c28a877d077e53823bec0f90ede1e643be879f0c220dbc3d1c82910451e7e07c876f10021fdc30b88288efb03e423380bb017201140218041007e043c0c983bd045a46a42da877d27ce1fdc40986eb0ff51e669f288068ed7087c3b5478192da06923b5c76b0f89119e97d84668d67093c16f463986ea1e9a30cc3bb078916c60228041007e4d0c7108ce51c55119e2d8821f008a010c020803f0c3218e4233896d095e1acc07c85110a7a1dac15782a90f024c3c416882e8f0302dc054801b0466135cb04857907e60214b74950e8ed71e8c1bd875a8d67413c35987a706ea1d6a359d04f0d661e243b346b398ae413c020803f0eba08ec1ba932688cf18642d8821f0b4a14740d28467068116960d283450b4a1eec127879e8b4b0d1412685a48c7318642d8821f008600fc43987c5055218e44b685a5049a069231cc76f008200fc3bb8493047518663b785b1043e02dc0548043007e) (ReplayFast.packedGroup 6 0x3ff661e934b24b604844124ff78ace16f42bd43ff87524fda1a1c3ef00310a162549246847b20d4127823d023e0ffc1f58e8e847b093c1a182850c1208f2142c24f106a0a127eac24f1fa908ae11596a89fe3144c8f44fe1815602227eac33f0c120cb47e8cd930b013f3689f91e505bd3f2e61e8fc98ede58da1c7c835071e55f43db4fc3aade08827dec7b706812bb62588aed27113ac675883409f770facaa34f998ace4ba27c9c14113953e1699685829eff55546c283ed0f89375e9a58dd724b53de68379361246d3dd661c87cf2a1d3dc612992329edf013c1258d6c9eab124c5db47d3906a1f4a17cc2f904f93d1e08283409e6b092c6f5c5812bda375e2b58c5e9adb0b6416f8fb923c1349e92d8c3d1a4d1fbe3f78a7d24b6349e6eb934a836b0ccc0da49b58ace35b21dcc3b9136914063028d2688e3033c280420b9b0a37aa096c471025903e610580f899ff00a467f43938726556a798c4b320210e8e1d185d484d709ac12a478d8c521e323fbd5bb0fed19f6198867c86031214180465d896e1972337c0f70cdd0aee20e82ba9e4b0344b184f23a9a24152790d6750edd0ffe41a83fe8d73534435c4f1f8b7a39422cac2b10b2a0aa2789c40b1dfb147c8e64ef1849a46f49344ee59dca57440b14831ab9a20c24a3c5bd128d3afe75f8ef1007b33a4ae68249062e0b649f5955b007a0aa2778cebf04923ffc778431981060c6277cc3e10c0616da77acf7f1f2a106c66e4ef19d7e20c618b88309d7b18943048ebd0f6d20c612482d927d60924154916d2142514c4184eef8c12181430583e1284216ea775ce4106963daa762c47b093d3afe6c08aa0929f1e54195894f208d3af620585ba9d6b0ca4313827106ce056ca4f822088db1e542364eb18c1640443db4ead9b0a04bc5794eab9e5e45e478b4ea7862e0ac2752d5cd002d3a86ae197052935026611680989aaf02ac6ab4e9b85aa4a5274cd3a7041e066a724c11925152fbe0ce80fb03352fa65f48bee841308240ee81929aef06e46bb85370c1655d26bbc1b90a71345e13e82ae9a1335dc6848d171c9136fe3038dbf1049080e101854128113a5e1ca820b24fa0d0274ac2130a213a46305832d23993a3e3db833e9d1b084c10785089d17094c19f4e898452066a743c3b3246d399e01087f09cc706bc3ef83c103c53976456959a81bb037416d4deb825e55f46f584d29ca3159cad34e1d87da32aa4d1c513095e0694066c84f0199235670e836f06ea23520dac1b5134539163db8e1f99560d0270ec9d706f6235a709c4af0a6614e46a1854b250511c612684709c1b0dbc4f54e0bab860eea514c0bd0766388a500c1090a71259e5188a0112ce12645144e09815a09bca744e07908216ca702c37915a1380e1f687b89bff54140994dfb8ace4c046fcc3cf294d37b630485aa9b6b12ec6da4dc987da37226f5c4b5044137a61d783c49bc73efc4294de1875a14ca6efc085283d376eace82209baf15ac6554dbb8c0218242d580fb02c202f41078dba9bab30142474dd387d62eaa27ec4fd06cd37461ab81989b93159c69d4dc3a54252ba6dfc12509ad36f62b495169abb357473d81cb1d7d36ee13b80529b7309dca8d889c9a6b0edc69a4195823a06526dbd505033136d631495b49b5f022416d4da79956413a6d1c6091b4536961f792772c6d368e30085aa8a9f08842b5854e9b3f160c6c9c3eb044136360cc8b11032d35e639583649aeb568c42782969adf144c0854d6d8ad62baa6b5d1ed08ad358e1d2925c9ac34c241b049e793ce0dec4724d5b895e14425f7cbef180528b6582837914592886510837915e9355e11381ad1891354e25b953c9aa30b142eb4d4d9fa6066a6a5c25323b5352625893869217250c1bd81fa861702ac18541598c4e0d8c1b2827302b23512054c90b06fa02a4471490baca6242a6a1c4b10c1934ee3b788269a73033c9084d37abe61d3269ac15306c134b64a593289a4f182c1ab85109a470d9c194816101f60d02690c76f09a613441f4884e9a27155410685388edb0cbc3b6839c9a0b46bc22a4ce5817607a2671c0fd0385338619783af285251aa439d6a702b621ca655c1270441325618e83c4990b0cc4ad64c758362339a4a2c94506f62bd262fc1250441315e09280189883053c1104bab8f5a218a526c3e3149911b6823832b2b9a10a45d5883708da15b4093811f16b12eae2149484970f12e441b4b598656407c8238b3581fa04ca57dcb2303fa0dbc1b98ad1141a0cacaea8a6895e71dbc2694499875257142a081a109312bc622085d28dd31ba42a08545170d264604281e489ff0c5c8f0943883fb2e740fe8b9d13222d6444c87390d922c8c8748327033e0acc5bb84ff17352b3eb3f8249062e0ac4a0090a093232e745678b2316b222641d487390d922644b004acf973a2c8c1b98375141a24a4b3f8a68932326445c74abb8bc2178c06149e58bc2424423e9216936b0cbc106839c934f0dd452849858a3a20521fcc31d062a030a096c12d07f211c24b6c96d06ea0dcc46d496d92260df44f5496b86e22c9a4a7c127117f12bc41b48b3ac5204c20b7c17502de311a455c2230bb5087e10f81e6915333640ba8e40910b221449448a3885e081244dd55f07e52256213921691270ab48db82aa911b181c3058baa910f082ca6b488586f6)) (q (ReplayFast.packedGroup 6 0xf495f85150b92171c8b3824f10c21b12649c56d0efe1ddc1ee85d898a3270c7c988d28cef068c50242898cee4c6464982891da119de77686771d9927266498edd083a3b622d4c9d51396263c4e4446191b624bc1b9891285d70bacaae8f8308c23ea2238d4a50b5247da175c2eb05163c447848f1b1d0a380426f847085d732846528c8b186a318c67982eb01920d3485a49f993f2327a5c0d04f170130c61a68c5096f31834110856b04a528165038a05131e28424fcceff083e3c3235dc28b22f20dfc361864f0d7634bc20f8d3292cf032484648f992ce27e2325c5891775190e12f8b788c7318e4143828b195918e664f82931dd916762ce834d069238622ced28d1de50b2e64f8f05083a3c3211ed2c107c100f62ce803d047a439428d82ca847b1674031803d847a190c3c1823d0b3a145431c803d1541190e2ce823d1d5518e687090c2847b167431c82a5054e476c3c590fb0fe208f46bd8a7c8c73167431c90c28317062c85f46398b3a172489f916f049e15e422e8a7c807f18e401f459d91f2167432591db05620ab418a8ebf04f9105e124816904fe0cdc1a3904f06fe1b0c32790cd0c8642a404384172bfa0aba020c041186123e632588f920312c7e58f95f491f3167432591db0f161fc487d8d7b14fa0c5c11e464b8b3a09341248aa08b3b167432590188b3b192c28a859d20ee093c5ac88f8a0ef14542ce864b12b22d6687288a88b3b1724127864b0a2a171c2bb903f171243945ac859d26de23e22cec5c70b9215dc81f8579026637fc010859d218e068c77d8723a0e20f12325c515066e192c39191db068a3ffc36290770b9231b453e4fa1879653ac2bd4b89941e2a0e592837317451c8e28a864b15061b14391809e95071c8c28a904f021e047c5418fa10bca20348688fb129d64e6c5cf4a83a09e047c19487230a2a192c3138d4b101a11cc9cd8a6c8e47145432585c90b8e2a0c36282290e462e06ae981988e47145432585c90b8e2a0c3628579021e443c39181a317122e044c78ba295070ca43a484a7209e043c54184c50e062aa43a093c3151d192e28a83370c96476c1a28fff2172172484050b9a17208f2325c64b0a2a093c2e4809f033a043c7d050d18bca3ec48838b9e9f4317942e48fb104c2184431687390dfe2e7c88383e309922f72325c515049e172404f819d02d23e849d390b10162021c9d4877721a2192a7d0c5850a2a172404f819d067a2fbc0b4862710c21d848d78cd91d823e447d094df1ef9444e12785c8a21f0cf408f90ac8597406413f833700620a9412486631d8239045ac82cb02e643e2883cf7d19b256e420f8e4f1f4943561f8849b217b0f3c9cd50a7a09e2cd4a35501d815a4072838d03d2eca41c4251501d817a08ca755c169066e3f9401885151e2e3d4414390e10492429c3c587f1004240741e28f6b20120d2482382cb1d55407678b901d2ebe3aac1a68e40a14f00c40b48337068e413c7558181203a0d82840d0a720ef05a40c6908102fe39f47208cd91dc207d414890bd1ea2090483b8f2f26c23c5a85ec3bd21e63dac7678f16a14f429c858c3c51d33145474c50a7a1e6145466c8ec11dc23c5c74c8cff1ed6192484f87ae9af70fac42a4c6d9ffe476c8584c5186fe45e435e8c51228231b2406c49b1af63f0a391c2310c86126c9da94228d8b3a6485383c4813f145466c83c31ea203441498169066e027c86a8f1705ca0c3c35790d90d82009c1bf8dcd069a05fc720465781a20b9418786af21b24374967409f81a20a4c19b8347209e0dfc0bf86c10d8a390435790bd013e0c3a325cd5f19b2203432586570e4543ee2df8ebf0b9143e67208f17069a3aaa874cbeb276e10242f550e59dca0ca47f450e1962201847f280af01ce0f14b0e9074a1ab09d418382750182508c83a50d3862a0a5406184090b6a08649cd50d187ee0f441e784591b8616d2867d04f0652189c0c08366a19b336435d8d5e901b14547be8d5f19b2592c4068fa525aa432623b8204a18f4034816840f0345348e194862706c60edc19486271a4543160ce819b274e0f1419e835d10c246bc02a50c3a3b643067ff8345201242fe0308619815a02ac0728618847b3ffc11e86b305b242eea298088a1730f0c7ff91db274e429c055823d0112571a85bcfff23b6126c858cf85047a0fac3af87f0a15b1674239d1f71ff611ca3b0c3290ec247dc7fd50a7980a4e9a781c9930dd2357277dc5c9049e475406082049d930a2c784841d1e21382e1458f1c986330c464e4c9b8612382a64ccec9083a3b2a618cc990832326a617c28b0083010420f841d1df501060208f02985b30b46188419185d426ea9d8a06a12f0d348bc5095994e1064654509182ea3884715c41f083638aa40ccf271e762064618508f819230c269ecd3d0d76009c0035089883a3eb2843c4cf210b0fa47de507f893635ec83ec76f09a2134c1f48caaa0f31dbc9348e1d09a141d67d88f510be63e9282fc60907c14156304856f1c3d40fe82796a70c4e54120a0c141144540f606090d2a077084c04b80c1077540e6b1596429fd33fa41a049ab8b4e0d9a2f4c2fd0bd104b609689aaa05b4034a11501b849e40668de8344a02b20943d68d1ca02330f41f78dbe868730f41a14aed89622bb41e88538a00b0cbc41e87aca0074a94800c841104d) (q (ReplayFast.packedGroup 6 0x3fe47c847ab894602d423d93790fe1062e7f28515054a016c0b48249049a00c413f83370ada433c3c587f10f560fdc0c5956d058e2aec36a820f21f1062e2b68ef90812062c36a86e083171eec0c547ab8ada10dc9bc8ae10bb22aec16283b30da9027e04f9019013e1eac03e824d049200f44668bef125233142df8b58998f0d3439340c7998e05d47168e43018e340a663c1751bf923361fb83f507a24de401085710bb20c0c4664bef807a1eac1e58bef198a068a1e5cff925820f2c2e94cc5813e146a5f7c07d049a1eac727809f0a2e16fcadc47ab813e406404f807d007a3bc41248bef0f5629a25f7c56d07ea0f442ec802115c223361628133208d1eae466807d013e146c01e87ab03463fe46628bef055d33162cc921697df068c14c85ad20e9233603e8249013e146c01e856d207e3bc43d590e5205a126c1e2813d20e223348238dff0266180c01080fd07ea497c02a844f0a9a2fba3d5c09f203201f404f90e504fe0cdc04382950546146c5ac8e411e2e43341a687aa997b2bec4974bef9286357204fc07d013e476c3c5833f0f6e00f465e82b1055242c4118822917de25742df4cbd80fa027c8ed878b067e1edc19686091ffe00f418b83152ad2237420b8cbd055a09f40fe85150e16068c7fc85ad0bb532f601e807d013e0cfc304832d1ffe0c5cab488dd082e476c3c587b703fa16fc28a870b03463fe42cc85da91bb0e1c3e79166882f1f3c2ec409f80fa00f404f88dd055e145420b90b10f1608c411487f100422fbc68b8fb9060e19da5f7cabb04de485c5c0c43d0185237604f807d049a00f414a851511ba08a41de8b8102fe105c2ce878b0fe21c2c5f78afb164d2fbe18e939b21a653ac88348dd8a2a01f418a809f0492093401e819b17de0efc20b878b274e4a741119765275607f4162939b11573fe42ec486d893e11ec41780b51155218624f8bd90e5e11ec2da4761a582176a385c49b04324de204fc07d0492093401e82990546051c2df8515013e1c2c118822917020cf40bf910f28ea1e2c3f88abb26f20fdc0d18a688e170f148588cc710c2062e81785d8813f01f41518515049a16fc124803d09365d94862877f04621fc455d937880fb027c031809f00fa062c0b4913f16223f94018806101ce0c2c28a82c39f5e538c6af8f511f4a3c5c76081f308ca019c172803b12cd01f604f85c90b8e01f40c5d1db068a3ffc0c5407d807a31142c29675013e05a489f8b111fca00c4030916f0af21fc486780ab061614540108167032e008c08783fd00fa281437494f91e9d01f611a82c30d8a01f4172870b083239c48d38e2c8e1739b48d38e248d8b3d2471b8e7507bb0b948d342c385860a1c03ecd3f1e7a01f47a142c3850e3d2211acf051dfe1064786416599ba0a2c78d409f82ca027c80c4165813e476c19b83451ffe420404f833f065a00f42e485c72cea0e1c3e7924515c217840b282310452030a0b2c03d013e0cfc30585c90c123ffc1a2832d070e1f3c1e485c7248a17842cd85dd188a31b485b967502d2476c19b90b12cde200428a819b04224e1c0b286e90e15059616589c9046a0a0c3b0824326e21eba04fc1650586027c823813301fa0f049d5409f87ba027c161c2c302ca146c8538f79208e43940878133027a03f49d583a511b911c623892c0858705946638795007a411c08f822307ba331412791cb04421f3c8b382c3197a21b43624cc79bd242c2662c165007a59ac91b92931d3132fe00985d4997b093c8e5831f0f9e02bc3284c93997a333c662807d186531167fc859924890f760b29047021e0f7487290a702663de407e93ab07820e9428d813d11bb0efc31c88df11ba4a1447043dd8b8e17242bb816506561e5401e87f107ba0b0c62282310452030c2f0843d0ba531160b285c90aee171c3ca87f110da093c362c5150d8921b6823832b2afe189c436946a91c72df41b98b1a8ec341b450c444d997e4dac663416582ca1d8428a803d1926238c05c8c45239615a48b387931ff25a342408439089a327e7f9939b0dd23eba074c0e92b7d238e0b28c9321ca1d8428a8cd916b2238c149828b1ea23c5c1de93a925c2566481f4c938ec2059404f47618a2a1d84872813d02ca33647608c93078a3d441d28e97052639f447088df11ba448c9424c939c8207bc0438d5f004a196c0e581cf1cfa2cd46e647618a2a059401e819d17de066c087833d192642c41e295fd074a0d74657909b0ec259d405c8fc324ca2de23b0c33d235e1d84adc4c938a2a2fbc0b2803d257e324cb3a85691f86327a649c19d17de094c95f83130636324c697c6771fbe004c2b88ffa992719dc19e877f192617842d19003094633ce9cd81fc993f21e48b346778baa175c03a82228b2f0b8c0fe416582ca14542e4824f007a051c2e383c30cee43942cb85d5188b407416245978b36165c31c8dff26de234a33bc1650a2a17242bc824f007a59d42e383c304521fc45c0810f067a443c1ee8f29057218e424d867687bb459c3c983dd0b21059601e8c9f02ca17242e381470af240fc127851b007a43941e2813d205e41bc83891670c723fe40d188da82cb327c01e92bf0a3617242e381471df6093c2bc91670f2640fcab5831f1ff2165c05581a31bfe05946228460993f00f464f83c50b92171c858824f076a21841629166993f) (ReplayFast.packedGroup 6 0xf2c8e58ff9086e0c7424f82e3025a0a542b8831501860f74010876087bb34ccab681fd0f7e3a1a100c0c7062a0a541e586c5013e00f459a878b0ede39142b883e108e208041ee956888e315c41f092170bb211c41959568966b04b48278d23024e1d863b092bf1a5d1d86a3583af1ac11b161248ea68797031c04f803d0796051c36287c723b63ffc1a2878b1c3a1f3c2df8761079124c62a684d50ed3250c7d14761862e485c2cd82a88d8b00f40638235025a09340c5878b0ede134c1e580c7007a027c096824d03161e2c72283d10ede16fc19e8591242d192e20e8d4e89ab124c49843cb807a135419f860b07951356063803d025a09340c5878b0c9508067fc8760818f00f4063833f0c123ffc3e3809f040248ec26a87cf07920d14267833f17ce1da459a44d5818e13521e5c23509a108061a2803d0b9259d470e838681d33fe49609244818f00f436280e9018e340c65440c7807a031c074809f049e37a411a8769102a0d04b0b849b198a12449cd40e9818e00f409686c51dca04b411a88c11152250c5f740c7840200f409686c51dca027c8898d030b92051c2e38f21188a39141f08437011e13ac2e485c7188a161479081470a3a126c1e581a31926248419e813d0b2203a431c80c689d74d8427587928d8b027c01e904f1b4a1b146f482532cea0fb46d34de9807a133c093824f0ab21f3c24d961707e6336411183cf266a02546a48cc48d8b00f404f8da50652413c04f803d025a08d4362856d0efe1d1469d4da5865217242e38f210e91357621d80c29a8b25b4508896b92da25ac4974b899c4238ac5c44d3f82ea0dfa35dd0910d7534ce1388d229a071e543af496b92da25aa0c5c5c90b7e0a64691409f807a062c1a2809f23b63ffc3af8e451a06133c1e78e1d07d207f424d90fb2735340e0c584d5867e182c26a803c97134d0462c499f83fa0f76315899e831700f40c583dd1712093483f85bf0d8a33643d894eb26692e261ee803d0316027c2e386c529d6094c6d283ed09362e247224cf38f2a17020c5c09f031609345504219a7360f0c09e8cbc831700f41ee809f0432094c2bc83ed0316391405a840f17134e6c4384219813e094c2b3857b07ba027c129803d07960cf4093812d04322e242b385a10b3e068c30688710edd32a612983ed1c89329e05380b3063d2e2669190ad03462e22448c041050e30bc6548f3b0832329a04fc03d025a20c404f889117cf476c7ff85c11c8a08d42e380b90d8a07f4a7583e9175b126c9cd4891807a027c4484b358c16476c26885c92c2e12442664891867e3ffc09695c711220b641c982cd119b40741e24891867e01bc722860923b604b4418831321e659bc874925b0b91170e45490f8813f027c127803d025a20c42e183dd0d8a53ac3d8939b0ed2126a3d8c5e50ef72e7c7d8476987d21fa472246c59182441c662409f813e00f403a8e4507a2192e3b784d587ba134204fc09f09aa093c01e812d10620f742e4818b0c96413c82383410ef6133416d806f0921192e127812d067a15649a283f30c4e0f3c772939b115232f22acc3e90fd232aa0c5c49b270a370c0c5451b8f621da41be887489ab027c01e821907ba135403786ee89ab093c09688310b920f2c19e82db00e632ac82a876f07c2168c83a43dd807a08d6096851c843300f4096849b2b7a02de28e86ee813f00f4096883106260c6c043809f0a3a02dc10c8235209e0d0413a86050c1237e42664235859e093c19e83bf08b248dc9a283f30c4e0f3c6794219893608649c2818b87d21fa46b48e1e816f00f4096851d010e116c24d818b04ea3b9405b851d118208d21e5d55309a908d62a6894302ca285a0c5c03d025a413c19486270e8a049c6558ffb08e602c40d18d45046604f43b4409f849e00f409688310b9101f64488493175900f601e807d013e062c8ed833f1ffe0d143c586050c1240246ff8c2b0c32063c1e5823507923fe41e88437087a0e1c24f81fd0b7e01ea11ac09f079601f40c58345067e182401e86051bfe063c8ed8fff201218643c58c2b04fe16141ee8ff907a210dc21e8441070e127c0fe851b078a0e9481780970baa01ec2ee829f046a15643908f2c8a370a9c14d93b687bb0f2c0c5833f0c1200f47ff83c8879701f40c58345013e0cfc304803d0c0a37fc0c7816923b63ffc80486190f1630ac9c7832d0c160c5cb369439078a4b2c9c883a524be1eac4949379207a40ec22a86510bba0f3c2c283cb0ab23eba1e5c27f053e0f2c28d85591e9e38fc1ee8e7a8ab341b45e3451b9d0637f47828f0b1e2a39642ac84df0a462f9a1e5c6c51e19062e04f807d007a3f9401882a5049a092484c818b2142198c46680ad015602bc07383c50a3611741e58ff90c9615b481f956d276e0eec1638341166a0e821e5c09f00fa062c85080e70492426401e824d119a1174152851b015e02b40188d030796192e2f68f171f22192c7d84d03813e062c850807d1fca198c18582a50a360f1407380ab015a00f4124824d119a42642b6903f242e17641dd9297208e14dc099911900f62bec781418b813e01f41249099049a00f40c58a68998b1ba45f7c54d1f5d2d6622c892980ea10dc3f8418b9fca1454152824d031624a424d83f71f4a3df420c8f91258241d2494c2a5049a145402d87ab2d1e3e947be84570832)))) (q (q (ReplayFast.packedGroup 6 0x3ebc299894282c736140979084818f00f40a080bb068a048c06387e91b3d031e015803d1a2a02ec1a281230f9e0cfc30591db0ade3b947ff814107ea07f41e7939b08a65d948d1853320c607941e182b1115a031a0a0c0bb005600f42b78241041640840a0824d049e1f3c93290d502c605d4140813d12410a066ea816082eb413c01e81d90a7233120b1c03d0056090410580bb028215bc86a824d05010506015803d0482082c2b780bb23b648ec86a8b7d12da3afc44982f9056102ee01580bb028215e41f587e91d1d050605d803d0ade00ac2e485bf1a661e2c3e283d507a20504124816312b20f541e9802126f2105c2c8832b0571058e2e4803d005615bc05d85bf1a663b943c587c507a60f541e8814126de0cf42c8937921f505067ff85c902c60c5c0a041639ffe22b40a0c3c921f502ee01e856f0056126c120820b0af240841f891db068a058c1e7810f028209fc2de80bb02ea24bc4918b1f124905d60e389c909aa333c71b802909f63adc3a591cf1aa902ee13f802b007a082c1f883cf0ade476c8108163068a126c0e38337027a1d2c1e1941f055209f47dc82e10176269c5be40bb939205d405d90af0c9630ca0a0c02b007a090410583f1079e15bc2bc91db2042058c24d828508c2272426a8ccf1c6e3e1c148814111ae238446f861709be4182142c03d005609042bc8345021e082c1f883cf204215bc8ed8163093604f43a583c30d6616a44b589c9051a05d2120cead07ed05d66568f49083a3d0a05dcccf04823caa015c03d0ade00ac0ba80bb209e463c2bd85671b7502ee0158175007a15bc9838d030f8a02ec010956f049a2034100828192da2df205dc57f050215ac05d4175807a15bc015828502ea476c8278329231e093c09185c71a4642b42cd81a3079605fc0b08c052bf90f2e3138da9075e0f043ad813d125905d601e828500564c1c7728d030f8a15ac2c0824d0b8e16141e584552a8e3fe42a681a30dd23e8c66b8e3f1ef63e3c06981751a350f2e015803d260e340c3e2856b0b0209342e380211dca0a146a281a31ff20f648568409067a4dbc4988d570aaa14ca142c03d2eca218401e849b00561d643f49765050a476c827918f049e048c3e28efb0b8e058420083dd0b0a348c13983ad03c2005c2a683c12ac204f43c4894308be3d3c66b8f8f1ef603449084285805600f424d87590fd25d9498388550f8a09342bb8efb0b8e0f7400b907107960f1422d83e103be554a015c03d093e0a14100802b20a241240fe402b893e00f41428201038e21ac827842b08ba07740ef8cd91efa39f4760802b02fa5842215c03d093e0a14100886b209e048c1948cc52d0e10ac3e28d33097a1ec42b8844100464e641f0442b807a136424f8285040221ac5be8cd9209e043c8ed81c7140a094c149837d1ea20b54215486b83fa2bec5be8c39002e40a46624285807a5d941428861a0a208b49d34285807a136424f87592b725d9424d848b10c2413c0918161038e33647be8e410056583c4548ec1125e248c493892503be0a1444c486195f632f45c58b97164e2e0c254854315291d6624d8ff908ee116c362c0810945127e01e849f0adf04a4b23449f8b9216fc01e8d330f161f1424f856f08aa30e47fc84370346005c0fe456f893e16fc2e4803d1a661e2c3e2856f0d8a1d1657d8b7c8d8b16fc0d18ff90b32174c87d449f8b7e172401e8d330f161f1424d976521f60f7621b937908b6020455d43cbaeca126c0108435113e10bc831942e84033df47d2841f19b105ae0b58c6283170cac80f8a2907f90506474814113f5031e7a88cd91c825a9462840b79c76107c714409f861216d203eccb3083232d201ec03d025a027c85080ab00c60c7407180a70ede1474269812720fa134405783c5012e039c0568e451c360fb492180b707763ffcae682a50e8a3ebc03e8fa4816f00f4096809f00c6428418e80e3014e1dbc28e84d107da02ac269812702c202bc1e2809701ce45b48ed818b00620b0c76081731c81027e063809f007a0f2c36280b704021f1c8ed833f1ffe0d1491d82b10f1612443db81fd2ad2133c18a831d07d20f749cd4201816e031c01e824d04021e2cb0b8559209d080606383cb007a02dc10c8201055e1b1404f812d0ede39142b8849f0ec238242ed832b0a8e485a3a2cafb14dd176e16285d8893f15c4010904f06521d14416835b078a4034328421980ea0f447224201818e0c7418a8295049a02dc1e5803d025a0804772878b1c8a00841e783e90432127c195862b1059127e063803d013e08043c58e450ae24afc2ec43dd97b221b210cc12d276e21841a084cf043108060638315052a027c59a803c816f031c1e586c5013e00f48e580b723b60cfc7ff82b1055a1e2c30581fd062a0c74722827d07ba3fe421e8437093e0b8a05bc3cb018e027c01e812d0402176c3b0875900ea02da3b0c2af1a2e08e44664759855e472c3ac801f00de029c05a841308b6127c171886a8eb3413c093876f1c8a088c1f096a30ba5176e06383cb04020abc04f91cb0d8a00f409687591c121e2c3b78e4507ba3fe421b849b08e30b8c53443dd8ada0f842d796a306560b142ed4201818e0f2c04f91cb007a04b414a8315063a080403a8ff90ede39142b8843d086e127c06182e307ba267c04f8201007a031c03a8e45087a) (q (ReplayFast.packedGroup 6 0xac068840b195620d43af40d1824e00ac312812d095e47342678854804f126c01380d1058e1114823834124d233a40fe860907ee16fc17188b70aad111624d842b067a09341fb85bf1a2e0abc182867f078a07f47f5820088571e2c015833f05620aa430586050b7e08e44a183c50fe221541e782b6858f03443c5827f004e126c01583370c4a11b42158345068249a46748609065a0fdc0fe808f0f6e102cac182e303460a64216851f058e120427681691e0e061c35d442b8f16126c015842b067a09342148837023e147c34480ba885700ac2368625067e0ac4154860b0b7a09bc2d083f703fa0adc0d183c50a3e060c326851081a303441a2842b0b8e09e46578a15049e271a215c0d106820cb4302860b208e0d14013802b05ae10ac1278d030f6e255422284eb14f9111601580d1068218241a28027208e0cb4305860505ae10ac1278d030f6e102c4aa938b2b06023c0b4858509363af41638481088a224427688e90a7a0eac5be44ed878a03bc0c9830923a5111624d8a0302ea010479390ab21ba427c35786491a7a2062215c609093617241fb81fd142a25542668201195e103427a84ed26c209d42d68193015a17547838089088a10ac33c841f05263cfa33cccc1188e31e46668c350cf23372215cf4d0526334a16bc02b0a3e4734436840b2036340c11040d181a2171c13c8caf142a02e4681802701a20b5c215833d023e171c13c8caf142a209401587710172023c24d8a030b6e435c30685c7195e05a424d802b0b6e05d427b84ef00233c446698d591c763e2c0088fa88d67171c50a849b05c6472c507442b8b8e09e4657878314290b5e2e3849b0a3e575c1008279039b32bc50140d1804e00ac068811f039a0cf42158073014e1e546d7875e839b3ffc0e687f100e601bc16b875e839b0cfc304860b1ffe047c0158625081625542e482b7078a590c0e683090d663f841dd42b79fd6422c28641cd8c4a40bc46e962b046a05060c1850681a300ac31280270a3e21b42b38dfe804f126c015812d004e0adc823926903fa07340a080d0839b403481e83c482830d143c583410f6e102c1968ce9208e050414c8f2904de09ec17187cf237505061a0832d0c121814823812d1d7a4d1c3e78e1302820f141e4901d0bd505063db832d039a050215bc027025a0adc195833d0552250c137892705be1d2c04491830789250e11c88cd04f9249e01382b706560cf41548f290562049c2de859b0cee43ea326c213018d0ade093878b025a00ac83288bf01a316fc3b04027893600ac15b8345208e0d04493824f128617240fe8e4512aa09e465781751e9a3c446698dc705ca0344326802692ab102c266492786820cb41a28d03124e0d0401584af1262133424884d692630d1401584af0b9215e426b42b792620cac15b89430ebd0ade498833d06561814093812d093600ac65589550b8e09e4176896b116e0f3c6a482b719c607f40ba82011e9a3c446698e7709ea0b940688f410b2125ae2e38127095e473426782b70501255630284af0816473426684cf265924c6093849b00560cfc498824f0b92250c45f8cab04f232bc01e81751f4a133cac38280928701cc0538dae92630cfc093802b1a0622fc493c5c704a6248ead1822090e7147c43948e991ca0d04305860521e923968458feb0a11237e31288410b75236628f878e8d7701045c4834d0d7630c215dc0250575235e84595d102bd22ae85e83f490d721ac449c51f040121b62e480ba90d712bc6414449a88600842244861899e575a3accafb1739136626c8ca08e8b0304057831e8e6703d433446898c4a404c2e5464b879e402a321cebb083a3aca0bbc8e511b223a431788d682e326bc0bb81711ae516de9cd9193040116a64dd8c0f16de1a245ef407d8b5201f420d841f1eb516a67ac8cb1083a3d5a2c8c0b718c515fe474942b11c913663218b1a893f15b4230446f8c4a15b486b85b6851b159c23040bb893602ea003cd111852106c6878007051a072c6be40bb87ee02ea230d40f08572e1c1104401916e477492243dd9dce19421e5c46f08ca330a17cc41f083a3ce2170cc3f18850a366c4841b1b150a1691e873319f24632140c5c509360b8c3a242418ada4ba211ac62520721442105c17519a63d947a68dc71c76255478841758926284a0a0c6051d7a102c9d08d5a817708043a2403d95f62842015c02b007a02ec0ba812902463f3c0a0916d08ba05fe3e7845882eb00ac01e904f068a0d047f2832d02ea0f140f4975f032e45b20bac22d0cc5050605d802b007a04a4091900900c63f3c8b690a1014e02b405580af063a0f140f2830b018e0a94126824102820ebc6999063082a008c03d87b0828300f401590a1014e02b405580c704924a5c12682a501760eec4358ea500f6088c45540c7a3b63ffc1dd402b805602ee11a8514805700f4015814101760fac3f487c4817700f4015814102c615bc05d83f500420f4c1e88175209e05fc06393092e0214e44a18fae818f02ec01e8175209e05fc66c8347066e031c720827f1a7e1af4361866d0c9e428c86681dd1cf905fe66c817d115205fc7604175841600ac01e814102c60fd41e883cf07a615bc05d8cbd02ea4e6a105c03d0ade3b9405d88a8818f00ac063803d0282058c1fa83d107a615bc05d82532a1e22a40bad7652346) (ReplayFast.packedGroup 6 0xefc0e642d7aede0d8a15dc08d0056001c194904f293e0aec08f87a504410aee15d8329093634747cc824120aa17241408870811b001c01586290652126c8c7924d004e16fc046812d23de11c2046c007231e009c2df904f0056023415dc133003a21ca046c49b000e413c140924d011e0ca40158d1d024e0234806901d0bda0aec05380b104650aee13f802b09b6088411183c7173e35947cb8fad0576337a046c007209e049c24d8281249a476c0158629011a0a54afe83c51ab60ebc81791ab0cee00fc496408d800e0ca4015862906c60efc1574027865200ac138826728ea3fa41208ebe80231114148828b1d95001e24d802b004e001c3c58315063a004404682d705c2093415182eb01760bbe28f90d707b61fc2175c02b06560cf43db81fd080e16dc061851f09ea08a40c942e18f160cfc068849110aa16fa16bc011011a22dc0138007062e0c7418a878b0056391420383db01860b5c5148fdf0ba50b5e01380070f16023416b8e4507b6004412688b7062e155a16bc011011a009c0038317062a1e2c19f80d1092216fc1c387ee811b00440138007062a126c04682d701a209341fb82e30eb10b5e0088027000e0c5c18a82a30b7e3ffc19f832d058a237453e4141828214420bbc1690346060c35d408d8022009c0038315093604b404680d1049a05dc1a0875905030b8c430939a82ef001c013831500220234068878b1c8a008412693a9005612bc096831704fe126c195833d058a07f417187cf091a0efc1e181771b82190c0bd912309aa39da0bbcca5194231e48af8cb881a309f4156408d805612bc096831d062a1e2c15185bf1ffe0d1419f90791c3a181430483870f6e560c224843b1276030c2a58d5a8023001c3c58027093600ac23680110816012c04680d1049a0fdc0fe87f1112503463c58e8e811b00ac3c582a3053a0c0475e833e809741543db92e88023001c015846d004e0c5c18e808d093600440258d81016f0fdc2cb404b805611b43128317063a0c543c5827f09360cdc15185bd053a0d1419f83f703fa182c304832d03460b142dd8efd02d21fc40c18eef0a221aec1068aba8023001c3c5802700564154974832d00224ea415188128023001c3c5802b20aa4ba419682210c4a04b4748846d004e0c5418b82c50b0a0c74046827f061a126c19b8345099e251cac181fd05c60a7446f80410bba120477780c3088207ac1df83c309ca01f43a3962706921a7c361837f070241ac44c873f0c8a17dc232937f0096035c6434007804e02dc00385c700220d1482383410b82182419680d1092215ec82385c1068212441a285c7093600ac0b7825303fa08043db84f5080e064c114880081a34afc9df8281049e1d1468387cf22ce17a40688a83138903462e3849b13a63b246648cdf194216245e04011804e001c9df85c7016e126c01580d1067a004445b8177023e0b5c653874504a6209486b8fdf0b6e49144e284d9173e382a16bc02b22ca007c8fb8407100213cc2828e8882ef04cc0b7901b00421d142084011810e0cf49df85c702ee047c140824f194e1d1441287710c1a3f7c17087cf248a52f400882d71389004669881690b8e126c9cd818d09ee13bc17585c7093605d400842e18502171c24d91cb05c61acc16bcb9f1c16337a140c3f7050105de24d851f2bae068c6a240d18b8e0cfc06886090afa2852003c0b7004e00ac3128177068a411c1a093a90c16182419682d7000e16cc26682fd090a0b840cc819d022e5d62170c02b09ea1e02003c3450682182c0158625065a0b5c0b480872752161424d84db066e17242bc824f194e3af43f8859923920f1c05580c5046248040c991fd000e271416382ef13250b1e614828b1a11001e00382c7185e321c170844d185a07cc10e83cb005a1a4433490cb01ea101463842c7800e25820bbc027005605dc2b382c7067a093c6538460858f00ac19f8fff02ee02dc163840b07e21edc983875e858f009c01580b70c4a05dc19f860b21e646f4b378fff0ace541424d85bb10aa0fc43e7801f058e0c6cae38abb02aa144429e854b071e238c4fe89eb12be282c24c8a08871f16ec2ee838f075611bc7da844488df0a441458c98888b32441418c9c871f41ac50c42c785fa1d14ab491ba82ef02dc01385c9142a03449d4833d0eb200ac24d85b708de2ef20b7c51f10d9034687982ec816f009c06885c7016e0d1482383410b824afc304832d124605bc45b85d9177905be05b904701a217041a285c706820cb449181fd004e021c09690f3005612bc24d828104a61f3c8e0848d078602e47648c29133502e60ba817719a605f475d40b781a2171c0138127016e02e465388250b8e02e465395a1044102de06885c7004e04b4879849b005605bc302832b067a17040fe8cab05da25ac1e7817504023c4466984f5016e0d344fb416f824e03442e3849b00560cfc0b788b722ca47dc1e7840707b613cc328820116f505be06885c7004e04b424d828104a6218416783bf273648dc0fe40d1804e04b4879802b0b0a03441a0832d126213340b7838f194e248a0b7c341208e126c0fe816f2c2e12420b7d26b09ea16440b784d51b8e3c449d88cd281a3009c096802b024e253c068833d117e09047cc80a70162045c2e48233007e1dd2068d0f300560cfc06885c912aa0bb43d98caa81a3))) (q (ReplayFast.packedGroup 6 0x4c0158625004e360423681fd02fe0cfc8d782a305de08020bfc02b0026102c3db404b867a1dc45bc860d023e03ec01fc51f1369004e15b8027009600fc0c585c7000e00ac0bf90470682182c302832d17e61edc77e8fc3107a004c0e6802b20e23f7447483c4839b009c025803f0316171c15b827902fe001c823834117e60cb47e187b7107a004c65781fd0c120b8c3e7883d11f21764328880f1075004e823834104a600ac3058605065a3bf43db82790b8e021c189831b059e004c09f870b11d223e416389b88027411c0fe802b0682182c302832d1dfa182417187cf082e4e6c00982b9039a098428881930c22226429e82170e6e21bc7df94b682ff009c025803f03160adc13c85c7000e05fc7e1824f023e03ec28f8d45273640b4142813d06fd05fe15b833d004e012c01f818b0b8e001c15d82e102fe1dda142c745040905fe015860104f2171c129817f195e0c04186828514690c3641e90711fba23941e243018b8e09e40bf8caf007a094c01586010c060cf415d811f05c64e6c3e78feb09de0f1422c85330106203c20b85e509121eec47c417f84a600ac3008603067a171c15d810f04f20c4c18d82cf197e05fcbb28205027e20bc4d083e107fa0f8c9ce88f902ca501444c87390dfe13241b98b3682ff094c167831b0626021c300811f02fe00acac182e32a8e10bc88f8e8703f90b8601382b7067a012c01f818b0b8e0aec08f8007005608848d784b91c9a094c0a0830d05d50ade013804b007e062c003802b1ffe0d1419f860b0c0a0cb413c82b71dfa05043db883d05c20f14109903d0aa50b8641e85c705da4a3c9bc88f885733e5c8448cde8317009c025803f000e00ac15c90650b7e0aec3f8838103160abc68b867f0472030441e82e0831700ac15c833f068241942df82bb0fe2575418a831d010e0c040c5870b16b1062e711818b071f26843dd4301863a0e3c95f81fd0c02047c2df83008703001c013804b007e0ae483285bf05761fc401595d5235e393402a42bb868204cc28f8fe900423e4466c88a907ea4cdc65e42b98056182c302832d06563bf43f8883d011a09342df82b9055e345c11c80bd01820aea15cc32b00560cb4302860b1dfa1fc4046824905720934304831d07020e3e3d58aa0870309340fe85bf04920c061718417154107360aa84f102ef1224061408d868a10ac6bd83150b7e0342025c01f014e02d43c587950ebe20d425185c907ea165a01fc02b004e001c01f808d02ee012c1a04177800e009c01f808d005618943058609065a0cac2668efd0b9215e41109583107a10dc21781cd040a05da0e6c02b0c4a0734b2182e18daa0aee1e2855311d107360158c9b2b860f1487188e882ef13342e48579010e1172046c02b0c4a0cfc305832d099a3bf463685c8807f00ac3128027000e360423681fd007e092402583410c16182419687b71dfa0ae404693b71ad209bc0bb8dc31252176a0bbc2e30f9e105c0bb408d805611b412482b91b021894216808d0bb2370c0bbd2a1179902366c084371541012e312833d085220dc08f851f0b9500fe6c0802b08da07f43128337068a0cfc3058609065a0adc77e87f102822fcc41e8fdd00960c5418b94972ad200fc15d8d69082e5c1201fc27f053a00fc20b817680970aa41e2826f039900fe18a829d2e0a237a013c0070056009c02587e9007e171c45b808d05c20d04248934685c300ac01f88b7024e3f0c8b283e904a6101c22a845b0106128a046c7e9025a00ac7ff833f09221edc2038455205a0814391404b804e001c015812d0f1641f484384f32692049c01f804b04420cf48fb404b825a349c2df8761062a034201fc40b0095009e0038027011a33cc7588027000e0234679812d000e009c04682e104f2351409385c7005612bc180902d2eca057c01f90871fb204f409f837e807f40b42e3803f06fe021c9da820486ff32bc1e283a50afd0c367f3808308b50c069cd908705c50bae416860d04420f7c22a42e18b8e00ac0968fff067e349c3e385c103fa18147488221210e20f4171976502be3f746ad408d8056023417085c9099a4ba43f4905485c349d419e8f98811b0cfc69385c90999009e003812d00561e2c83e90872692049c013808d049a092411085bf0ec20c5418e808705765d947f3815f105e356c30095828577115c1718437086a062c0fe408d8f1641f4843802b095e04b47ff833f1a4e18243db81fd0b7e0f843b088a305c5009e09680070f1641f48439349024e00ac2578d8108da20dc025905503fa0cf41f08437085e20c4013808d040a0a74171408d84de1894046902d0e45023604686651ab6073610983ba811b521c1e240278c4a1e2c257812d0552237c18a8ea0800f00ac00386290652413c24d808d23ee009c0e682bb12ee553428f8dff1fd23fd215dc02b0936001c827808d004e0734194862923ee0a049378267023e0e941d785af044212dc27482bb0b4216da15dc87510961e1c433849d10c90a061948dff1fd226aa0e6c3290c5247dc2578d1d024e088437a91652c2e172412085af28ea13d41008870804f0ca4015862923ee413c8ed918f249a009c8b2954d003a049c25d917705de23ca046c49b000e023401582bb12ee413c2e38281005625dc3148329039a407413b83c106c507368ed85c7005618a419482d70e56) (q (ReplayFast.packedGroup 6 0x1d405380b52bc6128c2e4886b10bd009e0098329005618a4003896323b6012c12791af209e048c82887c510c6527c013404b800e004c82781230056258c82891db0096463c2a780b3016a59d42f580a7016a128c65386290652147c83a85770af2171c8ad851b0346168427e404b802600ac003896320a20ca48ed804b04a601bc03a8629235e029c05a84a308ae007c28f885f0346049c3148299230e0d9a025c0131a96004c194802b0c52001c4b191af209e048c82887c51d6a4a8c013d1f70ae2179428f80bb2b721dea009c0070056009c0098f7f049e029498388350ee2512c19f8e8f079e181477e4013800e00ac009801f014e02d43c587951b0a128c2e481fd07ea20ac4354013804e001c0e3802b0f8a00840099049065652b482395cd0176147c0b78f7919b23c5c0428f750516357cbb291cf22f622a2009c027000e00ac009822d025a04a42b7967f03264a442e484f5093602da009c1fd000e009c3e2804b0026172402a8007044e235c11781fd004e00ac01080b90f7a3dd440384a326f2030416640b98b92136c24d816f10d604bc10c86f3068218144aa82791ab632bc10581752356021e7d68e3b1e223e6c6638f8a80ab001c01583c50e461f14010906f1eea32bc3e180b88027009c02580070786021c009816f010a1f2a009c02b0096172487987c300420c4c0fe8007066e021c28f816f0026336478b9291067e0a2c02a4087825e43c4919404b800e00ac3e282492baa0c5c5678021097248cc3028086804f009c68180070f8a00840158f7f009641241959065170e058a025cd03000e009c3e2802100561dc47bf80d1044e08b446b851f00960f0c0b1824d20ca49a41548d7b0c0a1e3c74881d912ba120ca2d911482c7147c6a285c7101a3f0c2db40d19a06001c01387c5004200ac3b880d1078a1c8c0b181e9110e078c1dd9561015a3eec0454163874a3dfc094917d0a3e012c09e82390c72225c2bf40d19a06001c01387c5004200ac3b881631f860344094944b1d3607a2068c021101a001c7bf802b0a3e012c2db8d45062a093406841639a06001c013802b02c60d141a092692752171c75e82fd0dae07a20b1cd03000e009c3e2856b00561dc47bf81290a3e012c2e382a320ca181474880e189221602025c0210c4a3c4a013c0271a06001c0259281068204bc070851f02c60764a5041638056001c1a0812301764a041e2917d076204f4214883704fa345c1bf40e1800e012c1a0812f2502009c01580e10a3e07f40938723284645c423b88e4824f22ac10040e1800e012c1a081231a0600ac05dc5bf170e1f12025c0271a06001c015832b009608b4094856f03260f140f4815509e2078c1dd87b72a4602b490584350115012e195832d0c0a182c68180070056012c093851f1dfa07f405d849110d611dc0c584a32846102c0708ce4824f012c19686050c16340c003802b0f8a3bf420585be810f0aa477e85a10b7d012e1958609000e555410c8556807b124c2af40279a06009c01e804b04a6001c1a08123250200ac19b827f0f8a0c541518b870eb201569d4851f0176015461d84370e164de422a91812735015678b85c31e5e558c8be8e7d22be3daa025c0271a0600f4129833d06560cb4003802b0f8a0c5418e8013045a064c0aa81e901863a6c4d09548807b001c015812f2aaa52b47b8834102c60fcc1e88315063a0cb474d873d043d009e003833f0056340c919944b1ffe3a3c1a281230027181430581fd0a3e3bf48648491081616fc10040078026476c013824f000e493401586290652413c01e87e9009625dc7f485aa80970ca4a4f862904d60a04439403f8efe127a01ec01323b6009c127924d0b92001c01586290652413c09684af1a3a049c2ac95bd007a41541759465205a116c16b80870e5632bc51a40278056004c82791db000e009c0258629065225dc02a8d4b1fd200fc6ff4055895e049c5bc8c3d04a5012e0138013005618a41948007231e012c8d7817f2b7a18a48d7886328ca01520bfc02b0c520ca48c791af00aa1fa445b892910e5012e0138013231e00ac194904f000e3474093803d28ca15cc1f48054807b1fa4111402780260ca4003802b004e1fa41464027a3b6094c01588b91d69004e0098027000e012c3f4803d116e062c0bf8345208e0d04304849108ae1edc41e81cd0b8e09e42bd8caf101e176447c41cd99d201520c5c8b708ee3f5ca62417f82fe22dc22a83cf2236104412780af179905fe45b87e900560cfc24891bd0fe2101ca628454807b001c3f480130056102c7de802b0026102c206804b004e05fc0c5833d051a172488d803d2eca128ca1180ad01c20f141dd906f195e094c3bb8ceb05de3fa445488e6807b0cf40bf85c908520bbc2d782010c7200f20c5c02b08163a3a0bfc08d067a11842c985a7055d023615885a10551012e0098027000e43240e6804b068a0d04043832d0922115c1eb82208097001c01380132192073402588b7011a05fc043818b08ad073603780750f2a1d7c22b88352235062e1e7911b0822093c3a2417f916e00ac19f8491237a1fc4203820508a9023645b8315062e525c046824d2236115cbb2872e811b22dc19f808d092235aa025c013004e001c0158625081a102c102817f1d1e021c19e804b049e46bc22e404b867a18940258e8a82ff) (ReplayFast.packedGroup 6 0x18342cd85310ba5098e48188990e721bfc9b284c904c60cf220bc5690b8e105c2f085e31dce176a26ac00709d213542ac854f0a36155e2ab8aac8ab3156428d8b2a8ab3146c26a84e9000e0e1c2b49303155a155c0278317287235b4444822d078a40f4328455786f227b22a7c683062e153c7b7451b800e0dbc103836f06e6135427480070a36276c0278683062e35b42a7c22d0e0a410a28dc007070e0f8c27484d5260659d41b783730c2e18b427e89db009e01bc810862b066a0eb4233450f90ee37ac1f687b90442133c73144fd8e721bfc27e4505a3e215a41c3902101a203043e78cfa80df354ca00806f0cba200415f82d889fb2b649b28ada89d3001c27484fd0a0a0de4556450589d227b427ec00706de0dcc4ed44f7a81a50c44f144ed86f20dbc4f644eb86e62ab2274c4d528721a0c02784e5862e05ca26cc7cf0ca1135600394e6893f121c922449d91321cdc7df8a7b14ea361c53b4491898629c2246d283014912268179569078902ee162902f0175121621c92d3012a194424380bf0ed511c616083a288df022410082ba88db189440d446588724b4c328820108f62f32222c4270889115e2cc850f2489113603f844995760aea222c5dd248910ae85d95c68407177c10144178f26491416280c11dcd10464d48b6509322cfa206c6150d350ff6412886887bf22dc8ee85d687b715b4b3443d799b2473c6af4381a6c259121bfcc450b910cfe30385d2867b2504811893685f33cec17c9094865b0eb421a85390a6654240ee91a308b10ca60db8ce6861b034406083dc860b09b4068430197f64a2c5ef42ef83560882175c6070ae21e72170c4d512410b5e3498360858f35841ce41ab875a06aa161c2e921050aee33b807304462bc411042b9890e194215bcdc1188d0a3664382858bfe107c6804281934210e432842798a7a1774340426b916e46042e941719c4e318420d8e2e82d705c40b58c4684cf15b457085da849b515422d42498ad2034205cc223017201cc33b42478fc60eb429a4243874a57ea11ccf611ece107465d421fa7ee080a10cc1dd0a71082e305905e800b090c0028246840302b405785ec8173179411185cd016602e20e6d5a5032207a20d5c44107c1062e65c8f65083a3d7a0bfd67105b105ce9c88cf482df124c3b941639f6a2df2099c5bf1a2d04b67b18cb7083a3d72094c44907c1031e01080c6824f558c8be839c8247166c2ea411f907a5a1c11040e1957616d2068c2c5197d031e2208c3681770c5446640b98ae219dc7fd85ec816f10dc2ec40a591fa14d2043c097078901be21f920c805706ac01540559aa6357439e404b87860792015c3b32755009e65f8aa0802710bc1f04007800e00ac26d8013068e476c82783290c523f940189009078a099c1b380632142405c7e7815b04fe463c05380af044220b44318eb5231a47dc7268571004e012c7cb85f31e89012e02584191735012e7808f730e4e3e02013cfad1e223e6c3938f8a8027001c009802700c644fc116812903d1009e003802b066e09fc3c587c50042009c116904900b604a4a25967f1fc63f9401883c503d21f0c1d2902f2b4a078c81e9561231a302421a920b0a7a012c7d892b904c1012e0b48189257209847998f1d212e391a013c78b0f8a0084003802b22da198c85080ad01560c741e280c707760794124801708da06cc3688223197d004e003802b0026009c031812d00963f940188b1100c2093c1e280a7015e18643f8832b208e00842b58b87031e171c8c68fc310f249142e389d31e2e0a1c7a8404ba182001a013c00700561e2c832824d24d21dc430286091856009c0c7818101c21432013cdff07da1602009c0070056009c0098063227e17240b4812d00963f940188b1100c20b6c1e280a701ce186491687f10656411c982818f0eb2021c01080af0156172428491151c3601ea025d13f21fa0b7a009c00700561e2c12495d5062e573467486050c12402461583c500260aaca3082df2cda40f411c831922da1e64205818f1d19009e0138253000e009c0188fe51a0600ac152804b208e0d0430586050c120cb43db87c300aa01bc817903d231a1754550406f878a1b547f78fed0a1a416445b8c3680ab001c7f28663214241cc1e2404b8056001c01382a504fe00c47f28d032132402419e8429078a012c3ac805502d204b402d818f023e1fc40c0806f22e6021e95b82c280df00ac2848fe700f60fdc3e78bcc80ab18941d2900921323f3c850917d015e463402a84f3082200841e784d1026501563ac805500de11642ac897a80df1d6426d95d710c20864284853d010e4ae47da405588ba015426a806f02e63acc20c8ea880df38a420c8e3080ab38ec7888ebb069a05cc48a404b800e009c681802b08520cf4025818f0fe206048fb850c8097001c0138d03005610a419e860d1fca40241e290a122fa02b405580af077611b40258e450822147c286404b8ae22a82013c0071ffe0d1480490bf1a060cfc00383450f6e181430590091ffe00ac009802705560f1411c83051ed20eec2058e94804f340c0098fff04fe001c1a2833701ca453cab490a102d2063c0c090f880270cfc00383450f6e40247ff802b053e0a9c2df8ebd078a102c18483bb0156476474640078026476c0158629000e258c82883290096493412791af004e))))) (q (q (q (ReplayFast.packedGroup 6 0x13ac4ed4587a7e223541be93f28aff134c34b84d080ab007c02a40c78962031a1a7c0211b690bc61a782f0849f093c3e940b78ae202da0d2c4b3034910b621685c882b30cc40ac4573807233b22b7c5671b45157e00382568413076c10440238fc6008a2acc5a50b0d14c60608cfa8a37186c35442f185e21b4a282c6d101f113f64a3932c89d322cc40a44d98efe58d440044d5824a088a24ed5750aa91246106880088df2c045dd446992662664a488bae88af055c8079270889b0d446e488c088930d442588826885702bc950888c882f1f3c6f0440f8c52056c25d9058874717744194369acea0e1c6de81be83a72304295884f0a3906fe1f6901480df074c0df831700de001c1b4438d845a090a1b4c20706c70de450b435faa0a04da121c19d2d2e064a0e9c06f09aa074c2b38243037e0b642c0968b06be143c1f693eb0f5a189c6a1963d0aca04ac1168c852a910d7e31383f107a60f3ca2e93eb1da616ea1adc4610442182c205851083a701bc26a81d3048606fc16c850f05be0acc9f5835b0b8e0aa48b6812b21b608b40f183a5033e184431687390d920e345af435ba7d615f4aad8052848701bc26a81bf05b210ac12182de861b12bc289862902ae4162168d4eb2735074e03784d503a606fc16c8e5d05be171c0e190db078a45b40ed82a928d64faa0e6c18f03990a261bd89d883a701bc26a81bf05b20b7c9c881d305524fac121c3af04070f341e241d38b8e566a0e1c3af2ab5023e04782a8837f01bc53e40bb9b4615f2047c469078901be04784d5070e01bc2b483ed2cea34ea047c08f170a02ec18b849c81771354047856900de0e1c1f696750f5a3474308862d0e6e3efc0df8e030a3a436c1d280bb2a2506fe2b48387170a023c1ee80af011250e424e40bb840618da047c4d50ad201bc1c383ed2cea1eb491d84b1011e1d240df80bb096215a41f696750f5a34741108e03024a06c4353851c8177350c2588d1d03a655ac18b829d197e070c69a80ba83a7074ca1c9391079a0aa41ad83c483a70c1415481c30156159485041c3814a48241b083b501a106fe1c3806f07da59d426a87ad09621d245c240ef84224e22037c38700de408426a91f107c615a491d80ef037e0f7405780bf03860c5c14e830d01160cbc1d7836906c608b482d860f03d218b408787390e6e1f3c37f8fbf248a13242ee8d2c838701bc2b484d501de47c41c381bf07ba02fc057826b0936408400381c3287222241f8924507a617748718bc910b241b41d290db287a42840b0936f0485070e1c3806f23e213540778569037e0f7405781c7093609fc1f18007061a022c1d790db0a3e226427e837b05c23d247b18d552c663b720dfd675070e40848f88569037e50e444482bb0572008a0dfd48f0a0903be1c3806f23e248ec26a8007158603bc0df91e5053a0c5c2b4956b04fe59d4068832f075e51ac68c82c706c2067c28a8611033a5d643168217087e1cdc9228fbf0bba070c21088531329070e31687390d0e074c5388119147d03be8f88569070e03bca1c8089015e0f72077c387204215a41ee830d017e03ba0dfc38700de40848f881bf08de50e20dfc38700de408426a923b037e0a7c46e82bb06060b141d7858a837f01bc26a83870ad247c40df8515000e2b0c1f182a904da070c068946b26124dbc47841c3833237441af860d0c22129c31687390dfe12420dfc26b204212dca31854909b106ee949946b25ca509c1b040ef837e51aa047c3af0d7101be1c385692cea48ec26a80072042023c7e685c701de4c0c0dd806f07460b441e181c284870b843b441c388ae4084b3a81c30a2a147c0ab819308521f3c5e492452c6a39a42cd950c838740840e1813503d1070e0cd81c5009501bea00806f078614540e18135206e07a40d6844c8387066c0a98448837750041c3967505be22249228abb0297089c24740ef89aa48ec003808f070e3f3481083e30ad259d4561967301de0c6c04482dd0296070c1e1940b1afe226427e837912c1052e18d80891586171c81083e3029606ec28a851f02ae1e020ddd56b0936171c1a38243051240347ed915126de0d84170859b03750a261449209120622643a087030986129c61b8535087e08444114289893605e41708ddd1c6d052e1db814b0f31090eab5819d033208a4bac814b957610fc2e940ef870e0b7c1e68889078a090c922408f870e40842b4923b09aa171c313808f2ad61d1418f80ef082e3b9c1d793c50b364912077c33d2ad2386c2ec408f89aa48ec003808f0b8e189c1c383e30ad203bc20b832f075e183486d84a7029503be26a923b011e171c1c390210ad20cf414480ef0a3d0a2604784d5247615a42e3833d1aae0e1c8109675081e018c28d822f15761e4c7948289138d103e91d8569067a03be27490da811f0e1c8108569247613540038ac3011e2e14313849b081e0cf4077956b063e0efcab480ab0f2606f42ee859b17a253f429a440fa04215a420b832f28d618347e281be81df15a41c380ef0a2a147c68c85650cf903be91d8569067a103c03180ef203a0b143c9859b119218e46d58dc51b2a368406c86a481df59d424783c501de40bc55d8792881f48ec2b4833d0c4e59d42b2851b0462018455d81990ba655143ad8157087e103a28dc3c509d340bc46e433d8c4e0cbc1d7946b278a) (q (ReplayFast.packedGroup 6 0x150c1c544bb92164092140c02713a900f644c87410e2e4ae4b02803c804f009c14083df84e2159c31385bd0e6a376cac74281804e124c1ef84bb113240943a085410e2e158410b85f7154a29ec5498569050117de44c873f0c8a17dca1544bb87be009c2498aa914fe2a9c2b48281152e15043704249880614ec12443df89260f7c30890610c5a1cfc39b87410c8a3efc38b8561042e150c54384bb14e62a3413c85f78bbe0e94a6c85f687bf124c55388651521009e524886b004e51a4138878b0806055ca8682c52be20e945518aa12bf61752013c78b080614ec162849315462a8453c8027204a02dc1ef860717191e2e3c58aa290d7124c54585a71545219e2b492d290cb150c370c55b250e507223ec47d0dc1048e2b68f2902451236305848c8e330fac3d6469788821a9434b4711980a1592192c3250c36068425692b3220a177438887150e321b3c2b192fc8eef26fc08c8be48de71ddc2e486f28ee320f42e482550ee60efc3b841bb875e06ec3138ce090c3046450e485f950a04644b847618e8a1552163c32f0ec24a4c1d7862725ca0b1a42dcb0b06ee255a42ac2f51d8d138e97f84e29097020c061424d849a126a403c3b702ba0d821b3c1a1263d0a6628f880682f3001c09a40e3876e0ed418b9651096e001c09c86290872268492f80c324124a0c18c816106ce0a640718178906f497c9299209041a4a0c1b24835866256c2419c163093637123fdc51f0ff520c649f8bdb04362692416c54d10572f1c6e548299ce639bc20d8c7690330994798480f83860b6a406c361078a4fac0ed82da821b2f1c2a685bf021905e68c68d51063200c40bc895a8fe315345e3849b02c614747d1416184e251d41ca875081f309c40b0862701f216ea0b0c6072be24c2405240f99ff21fc429994fb02c21ac2029c1c3078a014c2df80f880a7070c13894690ea2014c76984f528a103be077851d09d20c2c0fb90a10279201e2df8fb08ff716fc6e647f1890615523f7c5bf0a3a126c3f2c1631f491f8e140925f036202e2077d30901de1eaa3e9c52b024a088c17745f3886e578a26ac4b1130a17cc26a87b287230c5c13881572be218a46428d350ea214ec45683910f191b96249851a8d8b34dc429469391621a4c362902888b73fe4372845a8f97378c37e47c78b7e3ea23e2cea310b6213c3dbc4b304790b5e0a782d717211ece92992d300be497c185820d10fd1eae25880a48f231e441564795829e31d23c8c18906c11e3e92984390d491e2e1bd88f68f0f24241be89e28f071e0c475837d13811e0e1bc837b11a50e2e4e7838b1395176e2ed92b88f0308c464a44bb954a2a7474e8a8e838b08b409581e328fe3cc489f8193038a0ebc3ef43598b62005a188c3db205222c433f86c4821b14747d740f98782198c18880f9021a088207ccf310da6076473540eb86ae437a071d68b203a40342f680e301f2020c075845d08b20f443e7810d82b620a207cd00d203a18a47ed915111b20d92071d00d203a5a2c1d783b704661e4494f80eb01c6556c157937906b20d4c11084bb021a265c07c477b93ce0df41bc890c892321dc02595c713ca12441ad402f9d823b846af83bf005e56547b546f3845a21dcb3d812b04561dbc00c93ed2ace0fcc80186f306ae4eda3bbc12b2bc91dd603089b28ee7189c3d68c4106c91dc643b8d210c4e159416f82d901061dcc1e28771031a3cc23b9c627075e0ed43cc89e505991dc61e281870f5a0d921aec22d20864bb486d83af076a0d541ae82d92b1a119c166476da27e0184073845c8ed718a41a7905909720882188c26d06220aba32ec65d00aa1f923b4c25510ed103e113840e8ec30ebc3b6475fa7ea59123adc4370da202da32cca3506f22c321c8c5bf04420d6c205842d21c6196441e822f01060e423a3d4692ab61cba196d561065a088239ec2a7054a22b2115c12b04551cbe1388627078a1d44a81969c8e5714743f481a50c4e09c4110876f0f5a540c2699475076e0112393c77f15760f6a391c13704851c2e1ed8abb06321c0e36982208deb446c22a46eb896220f4800423d87d24de421b823c8da702dc1f484370da30b4c22d46bb896e2932359c07316111aa6042954125211a9e55d800e8d4b0ae42e9469f886e088234dcc57044116c693086070b611936344864c8d2f53ec01143f5810a0fd4ac44677834a1ee2332c08503ca0c5c33286768d270304219867f1aa11a260d7811d03c51a060f481e5023a558233fc43308f6115233ec201295d19e606b90fe87eb08bc11383170f7a0afc06184332bc6543c3fd937907e919de18b83c48ccb48b43de464da6f20882324c3f5116118de30495790ae21f7a30cc55321c6597a2d8c43925a64f4c0d98d770b6117fea7b87ba8be710e4b1d45eb8342131a2f4c20706de51241034279a0da09e495c45dbac0a21ba2e6c5dd242d0e8e81383a30a49172e21c80950dd6181c2ac45c3858248e467c929f0f7516ce21385248b5f2c5444c45ad8ada209a101c06f040616b48ed84ec8b5b080c03780070b15169e2a190248b4b0de447f459995ba0de450944ed95be0de450a44eb89da13aa2cbc2772a19164e5178379160d16461bd8932840701bc2c88317000e2b7c44c8bbd0e720b64a1c93770d920acc5ae919b074a080a2c8c06f14f1162ea46947c89d7) (ReplayFast.packedGroup 6 0xc5c0478f53053e0b9c79281a8800b009c01e804f0542179413080930a2a009c01e824b1dc603e40b4827f068e0c5c02d83831ea61afc35e86c30c7a19b432780052f220ce466d8dcf0302402409b93e91c8633bc07881428543009c01e8cf707c6013ca768093054205bc31687390dfe408c5eb863116fd05be5d08be302de3072150c027007a024c28a80f90bbe33dc2b4804f29da09fc18b941f00b6159422984850c320a8431693e120d61ce4210894b03f61bfc72442a1978e3e8c2fa8f4e812703e4013803d04963ff4037816904fe0d1c1c186c10d22092c7fe806f1762092c7fe806f02c6126c5e2941f062e092c7fe806f02d233dc1f6876f0442213c3d6814f17221b6c0c983c527220e940e387950a9a2f1c28d80931d710a6687693f7183500f601e8bbf175e2edc134c5a704673d545bb41bd84d2306201ec0f9004e00f402dc085062e08b486d929103ca0ebc08e832c807b009c07c83170aca08cc02d803d053251a43138271190a06f4052848d1f8e2f4421583b523a610c4ab88d0480b70c5c2b2803d0c4e09c464287270462016c391403d8a2a16fc7a882a1007a177c2fa8fb10cfa3e92150cc1917f609a65ce8bdf137630842a1861f1d3908ce01380f9062e08cc134862704e251a464286eb0533308c3088be90532176c5ca42998c22418460b4269862e348461185e50b7e516431687371f7e00f4a15941d074a2fa41e283d9030e09a201ecc1517ee2e642a1803c84d3177ca0e8f971c8e137c5fc4233862e1594b2882330c4e09c4642870a84671dbc3e28f31082608840a78b910382121492995992346155424383a504f230645fd8b9d1f1a3082086c68305420b3207cc02701f208cc086824b00de013c18b868309fe1fc40a5826d291e0eb405282cd036215a434b82208467009c07c8ddf021906e6582895306f6306207cc10d004e0c5c0a581b904661cbc1d2826920da4ae42ee80f9121509a660c8bfb02c6146a119c49b0a3a16fc3f78fa51eaa22120dcc027062e147408681c704fe02143de867707ea56243a385e50cc616fc14c83d709ba0982086c027021a06e428c81390466092c03788d1106508ce5df88990e821c5c2348bb68373043401381b90496507c037851d0fe213a418580888373043428e876f0afd043608680270a320c5c134824b0d06013c18c84ff04da135444c87371f7e11ac1d69005061e070c1669007078a06e4119446b8272242c2a68dcb283a11aa26ac1390a3223444168305075a0c3e2b4878e84d304e428c827f068e24e43fd8dab0b0a09c43978d99076e0b9413490dd0d5e0c3c8b080c5262904363888819004e1cac2098317021a184444289450a3a16fc7c883fb0e123054b2884d50bb50436395860702191c2626e89588c3f12a43a6874f0dfe1c24262861f162520c61e081e08f0f0884ab783eb054b0a942c043d9a5324b7420983d90a651b5e2ee8bb318450c1613085e51b9d07de28c813911a2372c94581f71062363a12cc6b50b71092642d8a32824709644a440d1849228da013c02701a21e1c14485a50dae14ec1ef8a6d0246171c182428986fa0a222d2c5a511b51b5e01380d10f0e21d43b1445d9ffa0fbc36b845c90eb1e1c01380d110d621c69f085430be24092435ca0706f22b2a1efce0514190346068802714cd03460138a3d10e221ac1ef8787004e0dec477853b0c2218b439b8fbf01a229b2438c86b0f0e009c4384873a022569a438c3df14ca4f8c535486d8c2218b439b8fbf10da0dec5658e9d15a521b64928e9d125521ae0138a688f0f009c53746bb8f0e0de41bd88e08bd722643a087170e721c3c37f86290d762b044bc85eb15fa12dc42fc279074a20da35dc37913fe259432288830d7628923f6ca1b06f22ba2091d527024654341d2902f2bf61e4a182c15704a202ea068c1570ad20344182853115aa543445b8d6324e51e2e2b48cbe8f1310e461b47839aea1c4628e8fc88bb72fa42ed470791a204e4415464582324bca303c0ef12b508f617a9228838b15a40e285bd2b4d07166b7823c804f009c0e28379148e0714013837904fe1e0c5248493204a226429e85430e82290c38b862902ae158410b85f71496159ca8b835a867b0cf457e438b9ffa01ba19ec5412049071654f8027038a2a8c13f8a7f155210e42b495270b8e0cf41e441c5804e07141c5849304fe29fc5548a4f150a2a5c25585410fda1c442ad86e1084e1c74553921715c21bfc38785e115761314263823110be067c3c4438b949e0ddc47d41c5953e009c0e2838b154629fc13f82511ff90e2e13f824905a209441b48aa885a312c428e88c12c6e1134031849b0b8e0b420e2c02704fe0e2c388830d004e124c551827f07162f1c2a686070c4e19140e28a7e8c8b3384249855b0e3a1c3c4b88a91152e441453146078b8e3ea424d8e4f07de1db477a438b804e092453f827f07de09447c24249961e0ddc4ad4027804e09244e74281a4b601ba124c0270502291c1c58a9907be0dec54e824911e90e2e5238a9907be0e2c1bd8a77153a23d45448a9b0c5a0fec39c87370dfe1c1c11e8515150212a43ee8e491a4a043c4b7813b206508f62b483ef0ede006411e884e871718543098bf085032a7c013c38b0502009c24989d1138e274c44c90250e6e15047df858f13990e2e14080271396))) (q (ReplayFast.packedGroup 6 0x8840a785ab0c1e02249f681930616011c89f804901f218b4079873f0dda052c3b1854310d5052e0ba842306f20e9c1fd85430b2503e624d85c702c603ce0798e3a80930d1c024408987820f0c1b092e501b9015e02980f900ae3724377405780a603bc07c808900ae159c01385850a9a00140dd8169068e1dbc0b084cf0306063c4278ce31f0a15ec0d481b90626052c1df821506c22004897845f093615340b88cd11d723ddc69c8f8882e3126c2a68b7b10520a340b884970926342a0dcc54d068e0f141d2874906a6052c24d81b9037b4ae40b141b999a23c3c75c8f4b0e5238e20d4c567002605bc189820508b905be24783c5101e0ed442540138812004a0b0c567028755f469d4057804e159c31385850a9a05a4002876f1a7637243a495a309fa0dfc3ad83e1093610f400c8183031e043469a85bb00ae20043df8bc703f61ba41bc804105f205d43908657194504362cd83530ebd015e24d858500ae0eac0b1405799a23c3c7bb8f8900ae38e2044c053004e03e42b380ef045208c40c6810d068602240b081430ee50586077818d2afa014a086c6270e4e2aec1399217170234ea07cc00501de014c07c810c82870ef4407410d8b8e568c4278af281f30014013854d037603bc02985c72b4635d47d0884f01f204340a1814b978e0d8c0fd41438936171c1a385e51f663ea47ca8b9f264244fc0c48048821b568c2b491cb1b720f7426582d71ff503e6ad1884f037608a40e0876f17220882077c053000a03e4077851d089903be16880e901de21b449740f980a6153407180f90a3a3ebc086869900de1fc2086c5670af234ec13291b881f30014071851d0a9a171c7d740e98d76092206ec0dd1b5d038e4858bc68153150482286ca80a7014c00280f10152038c04780d10a76001404784b70c5203a45df8c23106e20f492f83950b5a553a071c0050ffa023a054c00500a603c405480e281e328b460c40e38376034407480e3161d03a627685eb0cb1038e6078b6f0c8a26ea068c7ed17bd02a60298005011e0c3428980ab04521dd2047c0a901a1014e0028053145a28842a194dd07bd014e0028bfb18322c3c4dd8053011e2f7c0de8119177e0c0436b87ca811f001460c8b0f00a62fec60c8027000a03445ce849310ca2efc6108c230b961dc2029cbfb137606ec6078b6f064a308a002c02700a6023c125806f1bbe014c0138005011e092c037824b062e038c03b82a9104a1e1a071c6830c5209b4078810d059a20941978d1919c1023e0298005011e03a40718027062e14ec11690db074a08cc44c85f720da1ce42ee86c915be2ef45ae846f233503a60718053011e001429d87fd15be080c11f8b5d113226645d2873902320962071c005011e009c0748085062e14ec07140e9800a023c4d180270a76100c18b856501d20b344dc8b0d182e2db45ee929f0c8a030c4d08c0c81d30014047853b004e268c029862901d22c145ea89b1023218442d787dd1806129c42f40e98a76055c30888990e721cdc3648fbf01d21d440b08fc7074a497c31a92b90bba17c42a09645067a17ec5b340e991321d0438b87371f7e100c18b80e9204a158429e8541042e17dc6868c0a81d316fc2f88493046e409c5c789a10bd9023e029808f0b222b7a047c709004e0c5c00280e9011e0fd2074c1b90c22221424990610c5a15043a087170ac2085c1e283a504f226b410d894c80a7009c0028053009e18a434180e901f2055c201853b1d460b342b48dbd19ee09ac1f887cf09721a9428840f981d20c5c1258683009e126c0b184ff04da03e40a594010cba050c28f834f0ed620941ab886282870da428782cc81f3092c27f826d01f2234428f81391b8903e6a0f8683062e092c3148369021a0b340e181bf19c20f143a5852a81d31a0c07484030a7603c416640e984960c5c456804f09fe09b407488d1237a147c18280f18ad2374c67b40e984960c5c456862924ea0da4086813080a7014c5df40938436158203bc6291069014e0138317000a3064587805300ee1594201853b01260214071c22d21b61ef41c886812ab612dc3f1409396de2f7c4dd8645181e268441e80c301064a7c32482cc80ef009c0028c19161e014c03b83f5184501de60c8053184630644ad89bb043618a4b2885a901c612dc41b405393462e7418b895b00ee26ec45687bd0cee014c047c317115a19dc36982210d361eb4b41815b24da0f0494840778926086c088856118461c74b2886870d6a2dbc0eb85b900ee50ea02dc8ad00dd00f61d69266800b023c00280930a2a009c01e804f049603e402d85e517fa226439b8fbf01e250aa02dc8990e6e3efc39c86ff049601bc2b48cf724760f8c1f58221029e016c26184c9094e043c3d9819908e21cf414f82d680b7092c037804f1796177ca0e8d2d0a7a016a047c005004e00f45c58bb117ea124c0278bff0dc214f45e38c0100b70eb492940058126009c01e80050a2a092c03781630936013c02d82610bca3e9a02dc515049601bc0b1849b009e03a467b8f8707c605bc43283fb172d00161508027007a013ca7680930a2a092c07c80050c5a1ce439b87410d0e3efc38b8299074a050c027824b04fe0c5c341805b078a023c10b826d1cd6067c9ff8bd7160e19d421041438c5a1cdc7df82990bca03c62ef941d1f6214f477183a502d2) (q (ReplayFast.packedGroup 6 0x28e01780450ace189c009822700ba00141178043042e009c04782c701420f041e1883106c20294139859b101a076c061843f1b05028607480e310161fc2047c0852b120214113822f0782010c1b283310e3201e61268f7480bb00bc022856700260174095814280bb01140178013000a03a428e844d01c6153433b849b0fe23e8c170804989260a22022c02f0026009c00285c700921454022822d00a6126c116805d227e018407281e903ca53dc10090db101e047415d850480bb171c116805324ca566c0b481c7032a066c2db88250cd601e416a90da80a755bc0508220808b14542e380e900c6011424d85b710da1f92022c0852b12021411383c107861ef49728361261201140f340498b8e568c3dc82210a3a04840a7822d04564fb2017c02f0026001401380f1011e08b42e48049014608b429d81570c5202149488255023a22b442084908093014c249808f20820344024853d00ba028e2768bbe80bb4a4408780a91a1a303c57e837914490126a2c849320c21b84610402f802600140138049011e014c28a80f102d208b42e4802f00ba2efc1348bae80bb02149488c3908b6353402e95b8809301240098005004e1bcc04740498026071c0028027011e17140b4822d00a6012428a80d11d8200bc8838f7d227e0f946af865b0cbe07bc0f88bfb0bfa3062017c1c707ee021412a802f1159014e1ef8b9c809300140478013045a009c821947f227e04ac0c986f9041259ec12a801904420d741ea8313102e32fc5de403587d608840a795051b1900561f5871901dd004e01a8013002a01240298005004e02ec0ab85670c52028c7c280c7227e00c40308fe505b601dca8681c304420d6c20581ab201d031e2b380eb0972102c57b83e128c6495c121847f045208c44008daf0eae1ed2051cac3204214ec31483f10f9e12e42059463014615e43c6827b0d3a09cc01884872382090c2b282311045028e81087cf0ace4cc40bf8fcd048608a411883cd10fe028a05dc0490272014c01a85670026005431480270a3e015c5d580210972102c42c850d07c211fc0ae866b0bce20042dd83c50f7e037202bc51f0c52009c002902101f215e48f7822124ca102c3e183570a1900d600980150c5201240138053000a031c03b803502ae54342e38ded0d62566c43c8123026e15ec1e792730d4a070c0a59655032500d600a800500a6004c0248057006a341a02bc49b00c60fc425c856b079e0f442e3851f28c616dc35287b0806b15ac02b4013802a01240298005006a02ec01a80d30a7600d42b380eb0972102c57b883d0026115ca3180610aa608a412140eb8ace1eb423040d38ace1c6423040bb80a6147c2b3951708c2088430590050e32102c0098667285a05742a94035806a171cab787ad2a9d00d62e3851f2ade0d3c1104015802a009c02980bb0ace189c02480050a2a126c01a80d315ee03ac7c2857b1b1a04ec08394b32c9e047c89f8fef00c23f946bf80ad05b60f1416683a507b657ec0ad411f8176189c02480530a2a159c00a8027000a00d40698af701d63e146c6849b0af6041c0a9819d04621c9c1e18639142d041e0a9862704e60d5c2cd80310b4221a40ce854d0462392c0bb40eb8c4e0f3c6c680f90af203ac98040f989364cc40378fcd01f1034e1af800501a503e60b18dc51dba333c19c829113d1034e110814f1b1900d628a813901d203e448188990e8200d41be837b0512504c4ef403589360b8448088cb0232371200ac02700a602ec2b38049000a145406980f3026e189c2c28221078e55bc1f584fd0eb6363408394b32c9e047c00a82d31da6116c2dd40158a9a145494f8061006a00540fd8379143e28c200ac0151b9500d62a68bc71056005673d8cd71ef63cb478a803501ea0a2c00a4107809202ec06980530a2a009c2b3800501e604dc11083eb2ade13f46c681530276189c13983570b4200c4434819d0a9a08c49528e4b0186129c22f810702c207ec1bc86111296287c31f842082c3335c7bd8f8f081a106c43541078a9a2f1c4158cd71ef63e3c7cf803508360f9a079c5670c4e053c6428db700623f3499840d38a2a00141638063020e03a409c83c7107a153407180f30e0e372c66b84bb083e05ec0698694820f014c28a8567104e088425f810703c2153407183a525721c1a0adc9b7134a17f44d4414b877a0372063d2e504ee02b41898dae8177031c0248053000a02ec2b58af70a2a171cab7857d1b1a49940a58b111fca19ac1e2414b8936171c0b482430b6e0f346af910919b102ee063804900a600142e38515082608840a780bb1b1a4fa467e814b02b63f4c0308fe5040241d20adc3c10335052e2e3836104ee4b8401880bd01820f140529423193d048e3d680ef8442053c6bc8c84818f012402980050a2e03bc2e380631f4255bc06380f981d2146409c812311a2150c0fb8dcb0dfa12847df8dc50be2214a079c5190a9a098c38340ef8272145c20985c700c6031c4688dcc818f171c074877b10da4e6c2499765222e17da024c053000a01243fe80890ace12bc41382652af902262e395a300af08840ad8077108a09da024c053000a015c25880490ace1d244138321065e40146e480c72afa3e14087823f178a226439c86b50676081a024c057004e014c0778005068e171cad18d7503a6213c24d83e30f5a) (ReplayFast.packedGroup 6 0x56e0a1907b19023b3c63f4159993a32d462e8ecf18e5054e116807508fe0fe41088317038e07ac109820d063a012c006889f03c6047407b816902a632441518cd282a7071c0ab82a302a5055e6478c8d189a31a433c8c7c82a70ab42af814f904a15ea07bc16905360a7407b414b828641ea07bccd301ee41ec64540f78d2242cc65c8c6318f203dc90141438d1e19ec34890b301ee1b640d384db028314842a6413b8302078a091c22f01850436352853281e7007c4aa846081d7001407980eb021a0dbc58d411f809e1a0ca0f83170496153c0b9410d81d62df2083c22d0cc903ae002875901d61844083800501e603ac1b78b1d021a260408c800701d2294459280310b1a2c82086c00501e603ac1b7800701d2016c52840eb800e03cc07480eb1bbe29ba075c005164e001c07980e9132629bc1258b97174603ac0188b5b09322e4a083c00701e603a407c8c3d1ffa07141258a6c81f300143ae8005164e0db449740f3800e2b1c0038ad7000a2aac1ba88ff06e6276457d880301e6071410340f3800e2b5c0028afb15560dcc4ec80f315a62b2482b87390dfe28f4103803119ee2f4c56640f3800e2b5c0028aab06e6276457d8007009e28f2078c2130f3103be256854523cd03ae2b4930305820e1c238805f2ce5016e18b824b00b503a607480e3800a038a074c379000a3832072c0051555038e5938a1106d62b5a06ec9fb29e227a2069cae306d62cb2068c00512b9031e3218c8a817714b453040ad84525442051c60d02121f3a050c3a90a35023e00b82c881130fa41f0840b289901e63dd839c80bb2d4c00c83ef16720f8c43385dd0ad202240318b4f0d8a01e402e8b3f24be1e24084940e8113001c59c8b4f0b621b1403c8b3f24be1e3c31281b100ff0cd43064079896212dc59c8b3f0a86214c362875307c61c5c924902880c71214232405d90922cb45308b5300b30b042b4804880af493c3048094809302dc3d385c2808b0c5c7b7404390ce2d5a01fc3ed103500d60038abc8063013c2b4805f25a610e424282bf23d6543a017c36b169d009e39c87370e1e3efc1d14019887201642d895e30d2500561f78582800b0014009c7e90f4900160038015006a00bc0138043000a00640ab856f002615f43c68031208218a41c68bab0852102ca31869d00ae00fc26c835321b5005601a8019004e00bc02180052a9e182c009904102ae15bc2bd86290afa048c1e79463002a21e419783e3045a015c3528045241a4444400880d101e0ed403f865c808b518c29e815708ae154c03080c10326165c08783a5008a16645dc4045837a156c38e86ff09922e9a021c005008a01249968005004e004c01780350032159c0ab90410c522eac25c840b2b06518c02b847f00862004220823521b5015e2b2820d05aa012a024c02f008a00d40098019004e00142bc8fcd0af20f8c8208629071a043c02492d907e201bc2058163028214f45dc855b0e3a1bfc2648ba880930fac45683bf0ee5011600285c68033009c0178019006a18a400980450ace15ec0249517037e1d0c02b40498ace3944ab786a90a3e08843e6840e808b0064002802f006a022428f834f044255bc24d80491f4900660138005006a00bc00985c70ace0114996806300ba126c02480190a3e545c667813504423714205817b034602ea00cc027002600bc01a8005008a4cb402e85c70ace18a4a458019024a0884205958308c201e46a987d30142200404785bb0f7e587416d81df0789023e13993eb29ee197203cc62900f2201c2dd9063090219c455d844680f309cc2808701201e0974086404981d20b84024816280bb021461c95e3049a11d4056831b045e1d9c0b79589024a1c0a022c02f000a004c01385c70ace00d42bc80452a2e06fc09a8056808b1a6435483c31159010e25c95830a2211fc2a94035804e00bc0098005008a189c2b3805d0a2a010c116803500f24cc42bd926507e237ec1e78031273e066c1ab854680f3010c022802f0026009c0028079227e023c87e83af045a159c16f880f03d23f8c2bc8c45023a0bbcabb408fa1b60c6c0304079805e004c0138005008a017428a8043006a126c11685670c4e0e340ca819b0276054c03c866b06aa129c8f783fd08e615340d186e91f4605840b14079845a189c86d880100f2523c05083f1011e0f441e98218814308841fe84090876082a047c579082e58d4ae3407989361454313854d00f2079416a806f02c62f1c7d1407983f239948f782cf265900d607980351fa63dd201ac085045a014c313819b006a436c45695fd101e0ebc3408579062100d604285670c4e0c6c01a80788087017428a802f008a159c3138013004e0014047849b0146010c2bd806324ca37ec3a485b706ae04f405d4043800a018c0138013005e017402286270ace023c051849b0a2a071c1a380a1076e0efc021813d05c23adc7a48e37199e0a4c880800309f502860028027005e004c02e80450c4e159c04780a1014614540e383c50636031c05f81ad02b240da063c3c50936189c1a38043100204f41b0845f05c216842cd8eb71ec638dc6678fa70d5a033c88082f500123b1a050c49b0a2a038c2a680a119ae3e8c0be82e0814700bc0098027000a0114313856700ba023c24d8515044e08bc84e8043014615ec81081350b6e4dbc05dc5a5125d)))) (q (q (ReplayFast.packedGroup 6 0x508c042807701ee4a444c880fd0442014402985792bc6264461c8475040a1ef42518505078901de07b88ad07864a444c880fd104a3f42029c0f700fe0214127956f00a601dc6eb95c70fbe0f0435440f780ea029c05a811c80ef55bc1108077252203f44c8407780ee0f0c3de407780a6377c95e8227045e55bc110824f00fe0b3c07b80c105fe32bc08e844b075a06c405280770b0e28e208ec4a32a1d03de16683c10fbd01fe04285692cea3f5407b95a700a601fcac483c3045e089c3de82bf018610cc41d91eb248903deb3a80f72522264407e811d1b260e1a08ed6750af217cc11040f7878608bc11388ad0f7a15e415f95e3105e30e203fd6750ad20214ab795a700a656241e1822f044e1ef403f86a70eae51ba029c22d00a502deab58dae81332f0c07b809916e22a9c4618c2524720b0405b87a681ef02645b88aa70762308461280d785821e2a04cc099137a2a9c610800516aa30945e18569090a035c6084099800a2d5430e83a901ee2f8c60e8ba10926047435080991821047660e84930a362ffa07bcc2518422a9c07b8c11178610e4a8788670a6247aa07bc00516aa0ea46108c1d2b8a1d34364870f064e5054159842722ce309206bc4991839033e6b395c4813312bc5e187e31849023e002836d167101fe3bf8aba80fb262c08c8b38805b00940168c4680830014a4040378a86511c429402986f22ac200dc36b06e62be2004ca2306de277a001c01b054e010414e8003045a03ac09f853d062e00143d08009005200dc27884ef09ce064c08e807d0bba4a3c2de906b154501f61468005000e237c2df92450aea005c03f4037813204ac28a40299d5e322420e8eb6803708b4075813f00061e84004864319163b0414d8fe50312063c1df8e851d02379c6c886611d3d0026004814e80070c540208003054e0a6c00487a10036121c94791a907f2189430195090a99006e00182a7027e006c14d8fe502d2071c7708f1700520a9c1df8f6a80533e940f8815c80370c5c09f8003054e0a6c3d08fe50312063c0e6801b1b3e0efc3c88c2700f6058200dc315062e010407582a71fca002400d813f053600a40d7818f031235441df8791184e00dc03dc6e70d4500de2498b4c80533f94116813b0052063c0f14029845a065c03d811d02563fec1ea80290afa0fda014d379002e023c1df83612672167458c401b863a08b409f82a70f423f9414d831707f2084c10682111a6a012c0f1808b023a063c6cf859d02c23e92004cfe5054e0c5418e813f00820c5c0a94003877e03ac09f8169038e09fc00d845f0906121c0048037019e035c0f8821d22161a443468001000600a485990dd0de20bd403e920302ae38f206bc009006e006c2438483017e08b4075813f008205a40e38239025a001407b81930256145426d815903de385c20e8e148013006c243848308be02fc116831501d604fc02083170012035c00280f70259035e00d80bf09060c5418b822d008203ac09f845f090e002406b8169038e07c483d869121ba01f624180bf01d604fc002807d09e24e6c151829d13921ebc16540d7827e001403e84f1199d00260b481c70326066c356812b0a2a136c0048cd5199632d40ad806d05ea07748478ec680131ab406b814303de41ec348868d216605140a480090de2052c1a5823882970bcc17a8c97053a062a0a1cc5b18ca31540368854803708b418a831d01d604fc0208169038e0c5c13f8225104602c40f5820d0422053c0cd86ad0a2a136c00d814b02b2056c06b907b0d1a050c62d823d18a9050e34890b30292050c1a58c6e82b732d462e8c730cde4a9c65183850589056613f910b019e000c014821d0d221a34859872d02ae385c11e8e3482af10746f782a31c61052e11c814b2216033c001821d0d22055c859841d240638ca0abce3d028639e20a5ccd518ca052c63d401b845a0c5418e88230422066c112851509b604fc0208317041a012c045845503c60474058814f03d605a40e3827f251e570c2c2884107920e143ef83c707d6157c00d829d02ae05bc0ac8c5d254e31ca0acd10b00523b7a0abc157221605640148ed682b341ec34890d919fe3b6a0abcc71254e316200dc01b02b2055c0b7815b18b105660ac8c9082df118c83d90a50809006e88580cf000600a410e801b0d2244048658df31bde44846f84153890608b441182250162083402581e3011604746cf86f4829f01041168317063a120c1fc820d0422066c025919523e503de278807da36a0262020c22d02d20c5c18e827f00ea11fc1fc8213041a0844025800d113e03dc023819b029e0a7407580472c820a140208b89144e01f20a7c22d00ea11fc1fc821101ee011c0cd820d03c60474025889f062e0c74006808b062a053c0a9817102de5904171417180ea3ca404785cf0c9905be03a847f07f20834109839f062e08b418e804b001a03dc0f1811d029e054c0b78315000a09f20b7c27103f9054e023800704ae0ab207bc22d00ea11fc1fc820d0426078c025889f062e0c74006821103d605a40e3827f000a03dc0a982a71fca063c2c1816f1ec63c3471b8e751d9e3b720b7c59d02c3296c2498b2282a7071c116807508fe0fe40f58213041a0844025889f01ee05a413f815302b2056c62a8c4f189605763d7909320f5056e0ad8c6718de31ac83d82f10d21) (q (ReplayFast.packedGroup 6 0x3041ea83cf07da3cc400384d320820014ab1811d0066524c6ad820d25d2226c0d9839921c635a40d482d8806704740608f31208212bc26984d702660f3c1f680052ac6071c2df80910066076c0d582de8067126c15b80c702d60b840d58edf19a63d3471d8033051e13ea099cfed2142036c0f4411d895e135c06083d5079e0fb4798800709a6410400295630266047485086632d5104ce82095632926356c10692e9113606cc871842d1ad1047624d80070b7e024415b80410936058c6698e3b02da24d2060c4af09ae410400280c1023a0fcc099824b022904ce16f82d903b61c1207cc0f912ae25440c6411da08206aa060d29107864a4425784d31fda06b403882210362042400388ad00a209543de822f02660b34a2080c1023904ce00282bf048204ca0d6c1af00e208820d5c317022906a618b85c8834f133c9cd41a380ea1a7a049c493012506661008ec4832f2adc08c8986831f063c143828b18a5063e62782931bed007600e8e668087063c02180910926146c1d4800516a1063e0c78197008621c426d80990ada066421c8bb30f661774301860b096234142458036833321c42a181990e9a1384047419990e21c3c8828c0e832f010c0be80908087063c4388543032e0ea400280eb092600dc2ad85dd0e3a1c3c88280431691065e28d8195892603aa0c7c87102c6146c1d48005165902de2b485d50f16080405b4029800a00a459f418d89261b820c5c0cb007a01020c0c36f030103e607c8181800e05ca0bfc3a90c8d05f6249886482af59d40ab40e9866e03a20a1cc3d1ae9003e2f0800e825b019c4b341018ad20baa05cc56d0171036600289ee81ab001c07489d8813732e41458ef68123001c568800516460dbc5ce403f812205e401f8b07161600143178ab481232c2c0028b05040e291c160868309ed00fe5858005160a00fc523408d800a13da01fc04f09ed00e6258852b116213e40ee925e80170cac07f86090c0a182c09b803f09a2144c11d40018406001418b937705b202341c9812d0766050c7dc82ab02fa0aa418c86b30f76117ca1c816904fe16fc0bf83c1044206040c581970202000401c803b1bf90006000810f0bca002c7768f191d0633c4161400b8bca226439c86ff031a000400580911da23d4c17993bd0ce64672048c5e5001607d417286ab01b203547618eb72832113c1a686cb0a722d1a005ce531cfe397c0f782f321050006034809b0002002c0488e5f1cae4db4122418d9bb201a47078e431bca376417481ed2105062e1d2955702a2029444c87371f7e087c82941818a2a47640c4954282fb3ff42df4143800e013c4678b50811b080ca1c8317000a1acc9bb8007078a1b540a1804f02fa0ac4154808d0b2a167c0c08d210ede06343068f310f4d060610b8b510c2e18b43a087170302062c0c3851508da12e4288853d0aba305a0c5c21703323c8c01081670972141c29e855d29b50606a82969882fb3fb47f78b510b3a0a7c7754143862e0f1410182d9000a4ddc35980071f721794308817d05560aa42df90091fda3fbc0bf818115d618b42ce87390dfe062ca0c82070286392426041818bca16041f1818103173c646e78f6d1dc6198472141818c225064316859d0e721bfc1038883028505fe010856b0f0d05f67fe8d210b7e3fb4158417b807a032a0bcc005162e001c55f836f16d505de0028c0682e724040b9891111fe184448490610a7a15041038527120d05ce482861b2776242447f9061122105c613f80ca82b7001451c815b040d05be258926482c30dac58140d381a628620aec579041608820adc36b16ad01f603e8abc82b315ac2c04139800a2d5a08ac0070197045406541138132288c1fd8a10806b001401a40dd82d2044c06e411582d2037600380dc822705a40038005180e001c0b4803d161d044691682da808b001c00a837506da2c3a01ec00500890056002803d002a2d3c002837b000e2ad200ac0150222001c0204111802a023e0028b52802b001c01e8015000a2ab41bd8b2c802b00f406e808f0fd23f0c01e956f000a044c10d811502220a5cad3801507de12d43c180fb0c0215a412595b70a2214f482e871f0e764f42088c03d0226001409c81110a3e363c80e83c30cc6345a08ace510272044428f8dcc811f0014047887329ca3f0c55e81150c22418455541158a7a1504a7d8ab2811f00f4439837b011e21cca728fc3007a0dec00281150a7a1504a7d8b48822b00f41bd81150ab6124c0ac4115822a1c7438d86ff1f7e4c7426283e30bf2472c2bd86330ace098201ec03d000a247448d85692b4e245201ec0051236147c48f89130eca246424988991f4a409439b849b0a8224747df803d122d056607c8ad6811f023c57740dd800a161cab280050b0e0372089c11306da0dd4003897e822700144c5837b000e25ca088c11302222aba065c0050b0e244437b891e819303240658e9282af15a404a8443088208820a9c2bd07620e7a0a7c05106b1052e25580268263185436f94570916109c81540fd81fa07740984149884e02520a2c4a724a5027e137809e8287177c4c4413f800a2cc40038ae706de2f6a017cb0b005e28ca09dcf111f5a16247c5412d872e556a095cd130a9903de07d818102f101fe881832680ef00142c54053a8be008a028c05300ee15e4af18c3908ea) (ReplayFast.packedGroup 6 0xccc2c0857b026e1db48868639107e1b8c1a489f880cb0dac1b98aef00520f8c1f580650dfa1c3424c80cf098e2b141d2819f0f45023e13f807d06e6006a03ec02704fe036400480d7011e03ac03e849301ba12bc085838b09363e942bc84d081bb037403ec0eb005209fc06c800901ae023c002849314c22cb46b7807c81b300a413f800501ae03641bc80fd0a061b7c08884190fb22aba06cc02904fe009c06b853f000a038c06c80e91fa6335c149828b1e9e43cc78a40e98a7e124c7d140d989b61532013c02904fe0014013836b06f203a406b80f501b200242568493006e54042228b5681b3144c1b5800506f209fc07c80e8804f036413f80270b910406311803f2bb6156c1a584e2804f09fc01480d901fa00fc01380090a2a044401a84ad022e3ff42bb8100822f09fc00d4111800a01dc09884ea81fb09fc0028aab06e6038a013c0d9007e144c07e802904fe00140888373155e12ac2e382070ace009c44c411181b200fc28980fd005209fc01a8aef0956171c2b38101892618742a095010ab6081c213871b0fd6174a07ec27f0b91036606c80f584fe01dc047836b161d023e13f8077011d0366014827f000a036428980dd01c600bc07a836b01f3124c5308b2d00fb001459c805100fa02a207ac0d90a26037413f80e304fe001401780f507c6472c0ad40f5892600a403286ff0e49037613f808d06e600141bc8aab155e00a42a081690c2218b443787390e821bfc387871726ca1b2c457855b07ca072407a81ed092a19a206cc27f01b2001428a814309d5036606c80050a2a050c59640d984fe0dcc28a81430035035e002808d169d00a606b8373000e00a206bc00516920de40038ab281a700141bc836f13e5031e125838a8183189498040958bca463418480d72079005600a818100cd024e43089e880db00a4515406b81b22772014c00502c22d2200dc00501a50026014801b001100a6002802913e101a6039806792b6001c0bd88fa80cb2bbc9b28b0280a710cc33f85d280030004029862d0125014e30880928003001400088390126001c1b788108003014c39b8fbf00ca001c00085dd00ce081c3fc817f0ffe016440240678002014c39c86c9279a019c0288095260621ea033c73900ca01a4033804f01260dbc1bc87a880cf019c2f240698d924f34049836f1041019e1608059016d000600080530e721b24033806a8003024c02980070e721cdc7df873f0df61b242b186090ad2159c42180c103a2177c9fb8621074a1f041ce805b283e092c00080fd00d9019e39c86c9279a1a1c034806701ba031c91f81d5021e03e491e888b068621ea07cc84d06862142035c00700d201ac10387f917da48c43ff40dd80a2025491e887a818f1e5c5f6878480a7024c0298843000e233a036c06f00da4d2c445406d80da01a4387922f11421b243438067040e030491f814f0f2d014e3f387390e1e01a403680530fb649443f040538e6e3efc3e885690126219c02f85dd06060b1449e80528183081c9e68856812b01444264093812a01b40348093116a229492885410e2a1c4c3678753279a21744628005108e1874ae28633074a1774af587f28173001c03940939176024c3cd87f300a22202049c093012b001c40e40938fe60254049888e812b01a4033923f0d0a1b1c9e6885d1102172c4624093910223142e5803907de22ea048c1a308a901ce039836d06ea0372039c07306f600140b480cb002a024404c85bd16a50246039837b02d2032c048803d02ed02460b485850b7e0052039c169002a01cc00289d701262ae40488aaa812705a42de804101b9024601f8005012225cc06e86130c5a1d0438b8092812301cc00289d702d20374020805b147501ce0b4817080ab01cc03a80b3016a1f22022d675044100ce284864b0a15007e019801f03ce0214820800500aa00cc00f8007008a18940f38085095e135c002879d08a20f5444d809517790116019801f03ce0214820800500aa00cc00f8007095e135c0f3808501222bb48208041013216fc02280f88123007c019904103c600141e180911ada0452048c01f0066079c04284af09ae0404820800505a617642288055823e045200fc01f095e015426890410066031c097800501220694aaf83ed079e18940fe85bf175902460028055003e317c25780b106a2045c0d4862520b1007e257805509a204940199041000a19c43fb801f0f4608848be83b32b5255e200fc4af09a241040638125003e0fb41e791cd0c0a189409380790b7e142423c809080ab04742678125006602e402a899122b2044205cc0b9012a0b0467c80750bfe0e7a02ac12502660154463822080ab04cc0b1849b023a133c8208033095e0494002801f00aa04a42f280c104c23eb2094c01f0c4a2104205812880ab19c40a98054826704bc820818a823b04bc092800502660474420856710fa1da2099c4cf006619c4088849b2082031c0978125000a06a406081330c0220940fe816b05c504ce00281a9099e04cc0b681fc835321f42e0416d899e00cc338811109364104063812f024a001406082e309e605ae2f78220826704bc09280050af6088419a94a901810476002833525d10446042824d1871031e80490a101b60792019c03303b207748208005035604441e240c18b7e3cd42e34091a7360242019c4af09ae))) (q (ReplayFast.packedGroup 6 0x10fca4983f9078a064411882af04de030a043d23b0ad2023c03695a3089259d4110809b04ce3fe421f91cb048e0314980829527be021a062c247094203ac81d855527be08441e295ab1fca069a04dd6750ad21e9c236945f2c6a1272047d6752ade10e413386b9075a1562036c56902de21e4298924522ce14cc29c82670bc219541cc86250939016e2e78a010b4500ee8188380800300ec000800500da023c5a1805b14b1023e036800700020dbc57e805b148901b600580d3000e278201dcbb5181e00040288a96806b0db403340118bba177c0084001800a00046078001152e00d401d804f04961a0c272941e8077000404740358002304c00380011692229c02c8b69006a0acc341806c806b0ea4581919b0d9e01b43aa804f07fe0262000c0070c22026c06280c90016062c067836f01a6260c597804f04961a0c18b8119168a3ee40758b41131e1f74a15818d289e0aa459d8b47094e0e9429e8147006a00ec7f681851fb2402400040cf800e03140c5800b01362acc4f0804f04961a0c18b8aff1f7250aca2782a9074a00ec7f681850b390326062809b000e002c0c580c701a62782062c0c506de2962062c0071489026e00394ce811f002c5154085883a03aa03ec3ef0d3500066b88dab1b6237146e582e7000101c60ba80d4809702640b1849b0b8e04ea01dc2a7078900d615291ca805b2b7c1b78b28802b01cc00a4029892604fa013c4b322d500060008572803b2054460963b01fe1f3a005c00700150046b228098801703d4014827f000a002c9b08275060e1e4c103400b806a0dc4014800702e6002c1d2837304fe004401f80eb004e124c25b861d2bb6081c29e9253003500460148007007e001c00583a504fe03ac3728008801709fc00585c70076189401a837306e2019c008822d0052002c003881f078a09fc00285c9004e159c25b804b0c1a5a049788220802300ec01a837306e2019c008827f00160074038802d0c4a001c2e4856721fa066c0c9851306bd01c61e1801d806a0dcc1b8806700220f1400e81910b3900760088035031e0d341a5801c8077001c13f803506e60dc403380110052002401f8543094a01c411683c500760c4c00d8991010a07fc3be8458809706cc1cf8817009501c601a8373005209fc004803f149e00d41b9802912fe010c562962d040d00ee01287608023001c008401d992e0a4c7744011801609fc2e3803b04fe00d41b8802902e6009c00e807102aa0dcc40f807d0016172401f80eb092612dc008863a80fb126c4d0880128460f12008c155003a002c01a807d09ea06240c38011078a08840ae843b100101f67b183491e1901c601a8371005205cc01380eb007e09fc002929d02ce0844bb293890012145424985431f4500ee01a802906e6293a016c27f0b8d009660286d4803b03ec0818105006a0dc4014834102e605340a8803506e200a40b980eb004e00fc3d5849300f9002e01a800b050e0a0c1a4801d004a00b404d8fe51e6d00b60058283006a0d2400e8025069a0a1c13f8005005a32bc708880900763d1c128403b805a002c6578287006a0d34708820f000a057c0c48f50805b002c01a801d069a097c145837304fe001417d8c050e8a329c1de831f1b3a031406f80ed18c630d401680fb236a204c04c402d80160a2c645803506e200a4623802d039e00ec63c81ed0e6500ee005828b19a6322c01a834d18c6096c01d8371000a4a74081956323fa06740b282b509ea07cc1e5812c804b09fc68f82ed1daa0bec833401d806a002c1a6828306e600a413f8005004a347c1768df521ce20241a2801d227e0b7200ecd971d02205c00e8d28804b00d4005834d06920a1c1b8802904fe001401282cf05a632bc79b8e111a82439c40480c91b5a046c9168e60804b001c13f8025195e44fc16d4025877e00d4014800b06920a1c1b9827f000a01ec04d8f3721ce202416a8e9f1b66351c00ec1e9011d002e0678047195e002c1e18e84801709fc06780470faa32bc005831b000e0942005c0cf008e32bc3ea827f05ee007416a800b1a5500760678047195e09fc3ea82f7063e00d41b980cf008e32bc13f80d705fa382c01287d5194e301403d837100520014033801d0c0255ac5278261068253d48da401d803a1e4c129401d949e098400e8e06804b0bf43048beb2ad60982005c0cf004a011c06b809b03e200d403d87d506e209fc00293570cb6366c0e381cb1cb601c494e9209246e0e6c005825481af033c02383bf195d033e00380eb0052328406780e71e22124c01f40cf84fe0184650408f839e25fa03ec27f001200d41b98029007e150c57784a9020101764dd8c1909322dba01ac007006a00a40724035806a00a61bc8028806b09fc00380d7022a01f402e8005006a18443168737040e3efca6e854300cb002425b926709d5017613f8005000e01dc55e802986d600141bb891f066e01f4002836b165a01745ab4027805209fc03e836b01fa009c00484ad007e14fc2498100804f01f41b5837304fe009c4bf8b0f003601445274027804e01f41b9836b011e01940858b0e80cb01f41b58373161e009c03e836b007e023c0e3802904fe019406c836b007e0dcc577861d0a82126456280cf074a571487792890e9a072452040d9a84e4fa46c640cf838e0dac07e827f000a0e7c1ce93610c12) (q (ReplayFast.packedGroup 6 0x32c00480590149021e0028086810712dca42405f81060ea4035401f8016017a004c009003d0046004801081c300245b940df8012104200dc0090035024e004809280cf0024033402f801200ba06ec009022502ee00480ba8133002404c40d98012058a06bc009154503560048b7481a7002413040d1801229fa067c009292903360048c228197002440f40c980122f3a063c00916c903160048bf48183002457c40bd80122ea205bc009165902960048ae2814700245d8409f80122ee204ec00912d1026e004899c812b00244db408f801225c2046c0091589021e0048abc8107002459c407d80122a1203dc009153d01de00487f480df00245a7406d80122d82035c00916c501a60048a6080cb00244c6405f8012286202ec0091521016e0048a4e809700244ea4047801225fa01ac00913f500c600489a4804700240118001183e00c401a8be5294602a201ac009008e015c0258347000e308c01a8ffd0496056a02bc009178900c60048bc50012001c10380470062308a025c009027100c60048051021e0d0c3bb40238012001c0ad8009118e008c0238031178a307ca0f824b009e03ac041803d013205f435c838f180100d60048b57006a081a011c009000e308c0048b73008e00140ad8b5700461a0c02782b301324fe4193404780122aa201cc00900710106203842f2b0500f61f58158807753ec000402d89620002014c527000100260028008804314cc000401f983200a45fd801f16de008402189ba8053007c0028b530042017400084b7177e007c5b783a9005214cc4ba8538805310e4611401f954600b401c8007184600a429d8b530002007c04e8bdf0956306458783230c3a2a8c16080110c661d3438787310a4a158c0a440299546308c0038b0f17f600145a9832300520004160861b183200ec2ee85d7084e48f42b180ee807712b442992b30e9a067c38785b300ad00e605c806680432a8c5df8007004200140058107146d00c6551802d984600a62e58bbe803f02740168b530c3a2a8c00f871b1f7e00a2016c30d07720e22014d04b0c660e942ee95eb1845007e60c8001117a136c00f89bb177e15444ad94831a41008e5ab83a916e500860208068803b116c23b94c280330fbc61e8dbf00a601f421b865080130024003801d01d6006401082070c220dbc3168b37169a1d04249941320c21c5c2b08b3d0a7a150452f821700020c5c341870524fd0086003801d00120064010946d040d0086063803c80330074b3a8009000e01cc07580210c2e0dbc0b9803f0c5a1ce439b86ff1f7e008c0e290610a82150c000801924ce0f8c25384b709862b92011c00700420dbc00e800900de092c51f402180120074011802100dd008e00e8023001203ac016804f049633dc018831712ba22641f1800105521ce439f80470dfe1bb49b28029084900b6011801d01d615a444c87370e823efc52a8a5b0296504c000858f14ad008e00e85692cea002400380730502092c01181c511d9008e004801d0ad20a04010c24b14a500260038009003a03ac01085e906de023400594dd13ea023c4e14021803a001c1038009001603ac04694dd0a82000404789c08013001c2f48007003a0084011802d001200ec1f7803900020444046403b800e13aa016c0070042008c065801d1ade13aa011c00b00d5008600386110c5a1d0439b8fbf003a15a4075808d0296504c0328000803b0074010836f14b90076003802d000e0084011801d01d651c45a5836f1666065c308849320c202a43ee853d028a000200ec021169603ac308801d0c2203ac01084b106de4184b308b5080470084003807703160dbc0838b288043001c0758ab70c2e081c01f90610a7a150c2a08af5000212dc9298ade803b43dc000401580020074011816f002a15a48e587cf02190056011816f0ad2005429991cb0a6a028c81080212cea3914002809b0c5500560689675247600848e58023204200ec043804b002a4a3c10085ed055e428405e80cd0aa9005601d804b004605bc2b485d52cea00848e590211c8a005401080cd109e15549ef81b5091100ee01d804b887e127a01dc5690046472c8109639004259d4722826b00761814025849b0189012eb3a80cd019500ee01191cb204215a4b1c8db902de023c01d852f004259d4722826b0e6a21a4329805b00be012c3df85ed016e02f400f80a480bf01ec2ab405bacea02541099073113a030a01dd2450c82459a011c5692cea10e443383ad0572494a00ec5692cea0004036804f075a0074ab7800f0872219c02f8fc324a616b402d803b018204aa00ec06d011e59d42b483ad009e472c01180212042027c00e85330a6a10fc80580a2803b46848ca8461003e007204fc06d009e59d42b483ad2396008c01085ad007640842da84cd0182178424d809f018b03ac2aa830b04220ca403081a6813f59d42b4806d075a472c027808f0046408401085ad007616d42f193010a6614d4b14879f036e040c87580e1292608c404f4023875a08843e78023000a58d4079812a811f172c0ab406d811e01b400589c6813f0f14a4990fd0325021e722825080db023c03695a32cea021c003809b819a0052043c569011e01b4ad184492cea088404d82671ff2021c0db80c5013e0eea062c08f00da05bcb3a95a30442021c0db91cb0ad2026c13380a30f3e) (ReplayFast.packedGroup 6 0x200cc002800b0012000c06280df001e011c02e4003802200240028003000e003403783a91caa011404a400d832a008c01b800d1f6d004600080330012002c0018179018e065401b8fb70bba225407040098016001400180010026003c008800901990046000802d00660d0cb1b80110a3a038c427400f81b2027c03680010066028c05080b68013003c004401180021fa401983ef06863f2c00e851d004e213a005c003000e002c3f480230ada0b04024400b8046001c00187790bba0004019809f0032028a003c0d10002000c00380d70016094434c400b8002034478f80d68007000c0114009806600b4074812b0021000e01c80030002002c0418008802303a4079400b800a000401980030016104c00880410b7d004606c849b013200040198f8b01d6028a005c001006615c400580630022009c2e98651000200cc23d848701b216fc07980cf1f5100460008033013a1052005c00100060f440088033086e03940a080cf001633dc06c87c6801700040088033086e03940a080cf25ba026406c800b1f11004621b849a8007002400080330b8e3e84001400b81d60172001c003001602642e380010066177c06e80711f2e06647c540038002050c01c4001800200bc00180bd0022150400a83e301b240d200ac009002a008a008c0030002002401180150006005c051800100220024043801f1112507a00bc003017a00bc2548543002e0f8c26186c50dfe17c4345401780460004004801599ee007a008c003000200bc0048023002a028c00892450bba0062008c0a30046039c0ff809727be005c008801981b200da00bc023058201b4021809b259a079200ac0030002002401180130196030400a82c1057e030c01a8337000a01cc00d83bb0f02019a00ac683003d000e0008009004615a4009800301d249142ec803b007a0884044810900421834243812b0c4a1942001c0130012008c0008fd5007e014402c802f002a000c03580190151000e004800100a200bc00180250d9a1c4c2a08016804b00bc00a80031f6e004c004802300023f5401f80510ad2016401281a3005200c406483672a2e017a014c02f002a000c5f04025805e005400180130012008c0008fd5007e01442b485d9056648d40d08be10061000e00a80130012008c0008fd5007e01440178569084e176415980250d9a1adc91a81a10a4600c481a83e301aa33dc11f8002804b0054017871720d100560ca802e8007001400580930055000601a802500fa00bc0118009000a000c0348323005202648f885bd1fee08fc1f1861d009a023c00080bb0d420052014c02f01a2008c00188650dc2017429e8541005101160048051013d00be003803f00f60cdc0118009013e001402c8179005e01bc027868301320acc03f83fe807b0fac368803c807702340768089044100767fc8455003a126a01ac007007d00ce00480330a2600e2019d263007200cc7f88d6f02420fb400f824b00ee0882019c0331ffa00e2019c0b900ce3fc41f68513000e00d425780330c0a56cc8f8801a806700d405c80670a26036424d8ff107da04842578033033608a431d80450076121c23f924501a63e9a022cff107da048428984af2782243c8c0840100421b740698f9d1cf2148c7d54033806a02e40338121000a00cc05780610083047c06840338a263fc41f684af006600eeb428220806b00d41f780fb07da011402b40359fe200e2015c33b00160c8c01a401980ca04640354017a3c614a40d080308003000405f8003832a01ea000c0bf00f600042a0801700fa41340014017817e009405f80d1017e005c0048f1f00310096005804a801b109c2e64001814a0002001d46b017e005c01d8003015e0034624802b00a600e434487d7044600940204053817e005c007803b0c5601d4111822108ce0f4c029402b817e00ec30487a700a600961f58008801b08b401c4003817e005c06d803b01ea0794001889f001a0204068400d801a022c03c83330121000e05f803b002e036c07a81e303ca000402a80ef015600ac1d99575011618dc3ef83330ca2016c09a802500060f1202ac0bf002e036c01d80f503c6079402a8081017e034203ac6890071015605f803b002e036c07a80010186022c03c87bb0056182419987a7042a194402d84a3026a03dc22a80ad03060fac88d80cf1f1e3e8c0428cd68077015400b4001807601d405380b1016602d44118000807702fc00b80db0076039c00080ed090e0cfa06dcfc107420e7c3049662807702fc00b808d01ea07940f187df0f4e08841d0803b011203ec34480f1061603b403380db0ba25414277813c81eb089c091408d811a039407640bf80124c0c0114001814a000204ec0bf015e02d423e409381260272043c087004103ce016802081d70fec07540ef8a42154a000c537000103b629c800081d310e400040e7887e0002072c4410001038e21a80008197152400040c18a960002052c1b30001023625e8000811312fc0004087896e0002041d6750389018e2b887b6805f0014017402787da009a02dc4b301110166b3a8058808f0144004403f840e029401f805b0196002402c808d00a2011c2b4808700860004060843900c60eb4888897d0105021e04380e300a20292071c04701c6126404640e38046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42447 : (runProg 6 (evenMask 217) (s42447,get4 s42447 0) p42447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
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
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h54 h56 h63 h64 h66 h81 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s42447 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4266 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R Z5111 u53 53),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R (R Z5812 u53 53) u124 124),Z1789,Z1789⟩,⟨(R u121 Z2955 121),(R Z7225 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z288,(R (R Z4547 u38 38) u124 124),Z288,Z288⟩,⟨Z971,(R (R Z5270 u22 22) u112 112),Z971,Z971⟩,⟨(R u71 Z2019 71),Z6784,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3447,(R Z7409 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z422 65),(R Z4788 u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5393 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,Z6906,Z2233,Z2233⟩,⟨Z3710,(R Z7610 u52 52),Z3710,Z3710⟩⟩,⟨⟨Z574,(R Z4954 u100 100),Z574,Z574⟩,⟨(R (R u28 Z1416 28) u32 32),(R (R Z5668 u53 53) u100 100),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7064 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z4062,(R Z7817 u52 52),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4315,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z783 u32 32),(R Z5159 u50 50),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5855 u50 50) u124 124),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z3033 57),Z7265,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4635 u53 53),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1008,(R (R (R Z5299 u22 22) u50 50) u53 53),Z1008,Z1008⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6816 u52 52),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3505,Z7461,Z3505,Z3505⟩⟩,⟨⟨Z470,(R (R Z4838 u38 38) u100 100),Z470,Z470⟩,⟨Z1235,(R Z5446 u100 100),Z1235,Z1235⟩,⟨Z2295,Z6939,Z2295,Z2295⟩,⟨Z3762,Z7635,Z3762,Z3762⟩⟩,⟨⟨Z609,(R Z5015 u50 50),Z609,Z609⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5700 u100 100) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2649,(R Z7114 u44 44),Z2649,Z2649⟩,⟨(R Z4124 u22 22),(R (R Z7838 u44 44) u52 52),(R Z4124 u22 22),(R Z4124 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4354 u53 53),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z885 u22 22),(R Z5198 u22 22),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1914,Z6741,Z1914,Z1914⟩,⟨Z3326,(R (R Z7288 u44 44) u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z332 71),(R Z4703 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1058,(R Z5334 u50 50),Z1058,Z1058⟩,⟨Z2136,(R Z6861 u52 52),Z2136,Z2136⟩,⟨Z3583,(R (R Z7484 u44 44) u52 52),Z3583,Z3583⟩⟩,⟨⟨Z503,Z4868,Z503,Z503⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5481 u112 112),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2404 63),(R Z6990 u52 52),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3863,Z7713,Z3863,Z3863⟩⟩,⟨⟨Z649,(R Z5057 u22 22),Z649,Z649⟩,⟨(R u128 (R u96 Z1642 96) 128),(R (R Z5743 u38 38) u53 53),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7156 u52 52),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R Z4175 u53 53)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4474 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z935,(R (R Z5220 u22 22) u124 124),Z935,Z935⟩,⟨(R u7 Z1981 7),Z6761,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3385,(R Z7351 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z364 71),(R Z4761 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R (R Z5369 u38 38) u53 53),Z1129,Z1129⟩,⟨(R Z2210 u44 44),Z6884,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3642,(R (R Z7562 u44 44) u52 52),Z3642,Z3642⟩⟩,⟨⟨Z541,(R Z4910 u38 38),Z541,Z541⟩,⟨(R Z1388 u92 92),(R (R Z5540 u38 38) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7033 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3986,Z7781,Z3986,Z3986⟩⟩,⟨⟨(R Z699 u94 94),Z5080,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,(R Z5779 u53 53),Z1706,Z1706⟩,⟨Z2863,Z7194,Z2863,Z2863⟩,(R (R Z4227 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4278,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R Z5130 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1803,(R (R Z5821 u112 112) u124 124),Z1803,Z1803⟩,⟨(R u121 Z2962 121),Z7240,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z295 u66 66),Z4571,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z976,(R (R Z5278 u22 22) u112 112),Z976,Z976⟩,⟨Z2024,(R Z6789 u44 44),Z2024,Z2024⟩,⟨Z3454,Z7433,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z430 65),(R Z4792 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R Z5399 u53 53) u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2237,Z6919,Z2237,Z2237⟩,⟨Z3719,(R Z7616 u52 52),Z3719,Z3719⟩⟩,⟨⟨Z581,Z4961,Z581,Z581⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5676 u53 53) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2632,Z7074,Z2632,Z2632⟩,⟨Z4086,Z7824,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4330,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z790 96),(R Z5168 u53 53),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6715,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3060 121),(R Z7270 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4650 u50 50) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1017 u92 92),(R (R (R Z5308 u22 22) u53 53) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),Z6832,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3522,(R Z7466 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z478,(R (R Z4843 u50 50) u100 100),Z478,Z478⟩,⟨(R u121 Z1265 121),(R (R Z5458 u38 38) u50 50),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6957 u52 52),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3823,Z7668,Z3823,Z3823⟩⟩,⟨⟨Z625,(R Z5027 u124 124),Z625,Z625⟩,⟨(R u63 Z1566 63),(R (R Z5715 u38 38) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2656,Z7121,Z2656,Z2656⟩,⟨Z4131,(R Z7846 u52 52),Z4131,Z4131⟩⟩⟩,⟨⟨⟨Z156,(R Z4364 u124 124),Z156,Z156⟩,⟨Z901,(R (R Z5202 u22 22) u50 50),Z901,Z901⟩,⟨Z1922,Z6748,Z1922,Z1922⟩,⟨Z3351,Z7294,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z336 7),(R Z4734 u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1073,(R Z5353 u100 100),Z1073,Z1073⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6867 u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3591,Z7494,Z3591,Z3591⟩⟩,⟨⟨Z518,(R Z4874 u124 124),Z518,Z518⟩,⟨(R u28 Z1346 28),(R Z5486 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2438,Z7011,Z2438,Z2438⟩,⟨Z3880,(R Z7723 u44 44),Z3880,Z3880⟩⟩,⟨⟨Z653,(R Z5063 u22 22),Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5754 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7166,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4490 u50 50) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R (R Z5252 u22 22) u50 50) u100 100),Z942,Z942⟩,⟨(R u7 Z1990 7),Z6765,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3413,(R Z7366 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z368 71),(R Z4766 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5376 u50 50),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z6888,Z2217,Z2217⟩,⟨Z3649,Z7579,Z3649,Z3649⟩⟩,⟨⟨Z546,(R Z4919 u124 124),Z546,Z546⟩,⟨(R Z1392 u92 92),(R Z5564 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 Z2538 121),Z7041,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z4004 u100 100),(R Z7791 u44 44),(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5086 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1743,(R Z5790 u50 50),Z1743,Z1743⟩,⟨(R Z2874 u120 120),Z7201,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4232 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4291 u50 50),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R Z5136 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),(R Z5830 u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7246 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z4590,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z984 28),(R (R Z5283 u22 22) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u56 Z2038 56),Z6801,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3471,(R Z7440 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z452,(R Z4797 u124 124),Z452,Z452⟩,⟨Z1209,(R Z5408 u53 53),Z1209,Z1209⟩,⟨Z2241,Z6925,Z2241,Z2241⟩,⟨Z3737,(R Z7625 u52 52),Z3737,Z3737⟩⟩,⟨⟨Z590,(R (R Z4996 u50 50) u100 100),Z590,Z590⟩,⟨(R Z1473 u61 61),(R (R Z5683 u53 53) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2640,(R Z7080 u52 52),Z2640,Z2640⟩,⟨(R Z4098 u50 50),(R (R Z7828 u44 44) u52 52),(R Z4098 u50 50),(R Z4098 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4340,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z801 96),(R (R Z5174 u53 53) u112 112),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1899,Z6726,Z1899,Z1899⟩,⟨(R u63 Z3231 63),(R Z7276 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4660 u53 53) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1022 u92 92),Z5318,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2115 121),Z6848,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3550,Z7471,Z3550,Z3550⟩⟩,⟨⟨(R Z487 u66 66),(R (R Z4852 u38 38) u112 112),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1277 121),(R Z5466 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z6976,Z2339,Z2339⟩,⟨Z3835,(R Z7684 u44 44),Z3835,Z3835⟩⟩,⟨⟨Z632,(R (R Z5036 u50 50) u112 112),Z632,Z632⟩,⟨(R u96 Z1581 96),(R (R Z5723 u38 38) u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2660,(R Z7141 u44 44),Z2660,Z2660⟩,⟨(R Z4144 u100 100),(R (R Z7851 u44 44) u52 52),(R Z4144 u100 100),(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨Z162,Z4383,Z162,Z162⟩,⟨(R (R Z911 u66 66) u81 81),(R (R Z5210 u22 22) u100 100),(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z1957,Z6752,Z1957,Z1957⟩,⟨Z3357,Z7300,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z340 7),(R Z4749 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,(R (R Z5357 u50 50) u100 100),Z1105,Z1105⟩,⟨(R (R Z2183 u110 110) u122 122),Z6875,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3606,(R Z7518 u44 44),Z3606,Z3606⟩⟩,⟨⟨Z523,(R Z4881 u124 124),Z523,Z523⟩,⟨Z1367,(R (R Z5495 u50 50) u53 53),Z1367,Z1367⟩,⟨(R (R Z2450 u112 112) u127 127),Z7021,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3884,(R (R Z7728 u44 44) u52 52),Z3884,Z3884⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z5067 u22 22) u50 50),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1692 65),(R Z5761 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2764,(R Z7170 u52 52),Z2764,Z2764⟩,(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4500 u53 53) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z952,(R (R Z5258 u22 22) u38 38),Z952,Z952⟩,⟨(R u7 Z1996 7),Z6772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3425,(R Z7379 u44 44),Z3425,Z3425⟩⟩,⟨⟨Z387,(R (R Z4773 u22 22) u38 38),Z387,Z387⟩,⟨(R u7 Z1146 7),Z5382,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z6893,Z2222,Z2222⟩,⟨Z3661,Z7600,Z3661,Z3661⟩⟩,⟨⟨Z551,(R (R Z4935 u22 22) u124 124),Z551,Z551⟩,⟨(R u28 Z1402 28),(R Z5579 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u121 Z2550 121),(R Z7049 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4030,(R Z7801 u52 52),Z4030,Z4030⟩⟩,⟨⟨(R u7 Z713 7),Z5093,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1760 u66 66) u100 100),(R Z5797 u112 112),(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7209,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R (R Z4246 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4300 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z769,(R (R Z5146 u38 38) u124 124),Z769,Z769⟩,⟨Z1819,(R (R (R Z5841 u50 50) u112 112) u124 124),Z1819,Z1819⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7261 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z308 7),Z4603,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1000,(R (R (R Z5292 u22 22) u50 50) u112 112),Z1000,Z1000⟩,⟨(R Z2052 u38 38),Z6810,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3498,Z7454,Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z4806 u112 112),Z459,Z459⟩,⟨Z1220,(R Z5427 u53 53),Z1220,Z1220⟩,⟨(R (R Z2291 u112 112) u124 124),Z6934,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3757,(R Z7629 u44 44),Z3757,Z3757⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z5006 u38 38) u50 50),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1490,(R (R Z5693 u50 50) u100 100),Z1490,Z1490⟩,⟨Z2645,(R Z7103 u44 44),Z2645,Z2645⟩,⟨(R Z4114 u124 124),Z7834,(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4347 u50 50),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),(R (R Z5188 u53 53) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z6732,Z1905,Z1905⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7284,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4680 u50 50) u53 53),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5322,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R u121 Z2123 121),(R Z6854 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3570,Z7480,Z3570,Z3570⟩⟩,⟨⟨(R Z492 u66 66),(R Z4862 u50 50),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u28 Z1302 28),(R Z5471 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6984,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3859,Z7705,Z3859,Z3859⟩⟩,⟨⟨Z641,(R (R Z5043 u50 50) u53 53),Z641,Z641⟩,⟨Z1591,(R (R (R Z5736 u38 38) u112 112) u124 124),Z1591,Z1591⟩,⟨Z2664,Z7149,Z2664,Z2664⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨Z166,(R Z4408 u53 53),Z166,Z166⟩,⟨Z917,(R Z5214 u22 22),Z917,Z917⟩,⟨(R (R Z1974 u110 110) u118 118),Z6757,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3375,(R Z7328 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z344 7),Z4754,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5363 u38 38),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z6879 u44 44) u52 52),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3613,(R Z7548 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z531,(R (R Z4890 u50 50) u53 53),Z531,Z531⟩,⟨Z1384,(R (R Z5526 u50 50) u100 100),Z1384,Z1384⟩,⟨Z2463,(R Z7029 u52 52),Z2463,Z2463⟩,⟨Z3976,Z7771,Z3976,Z3976⟩⟩,⟨⟨Z679,(R Z5076 u100 100),Z679,Z679⟩,⟨(R u65 Z1700 65),(R (R Z5770 u53 53) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7184 u44 44),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4220 u22 22)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4535 u38 38),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z967 u81 81),(R (R (R Z5262 u22 22) u38 38) u50 50),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u71 Z2012 71),(R Z6777 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3441,Z7391,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4780 u22 22) u53 53),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1161 71),(R Z5388 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,(R Z6897 u44 44),Z2226,Z2226⟩,⟨Z3691,Z7604,Z3691,Z3691⟩⟩,⟨⟨(R u28 Z558 28),(R Z4946 u50 50),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1409 28),(R (R Z5658 u38 38) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2602,Z7056,Z2602,Z2602⟩,⟨Z4050,(R Z7810 u52 52),Z4050,Z4050⟩⟩,⟨⟨(R u7 Z720 7),(R Z5098 u53 53),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R (R Z5803 u50 50) u53 53),Z1765,Z1765⟩,⟨(R u57 Z2940 57),Z7218,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4268 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R (R Z5127 u38 38) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R (R Z5817 u50 50) u112 112),Z1790,Z1790⟩,⟨(R u121 Z2956 121),Z7227,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z289,(R Z4562 u112 112),Z289,Z289⟩,⟨(R u28 Z972 28),(R (R Z5273 u22 22) u53 53),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2021 71),Z6785,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3449,(R Z7419 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z424 65),Z4789,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5395 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,(R Z6913 u44 44),Z2234,Z2234⟩,⟨Z3713,Z7613,Z3713,Z3713⟩⟩,⟨⟨Z576,Z4958,Z576,Z576⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5670 u100 100) u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7069,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z4064,Z7818,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z4322 u100 100),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z784 u32 32),(R Z5163 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5858 u50 50) u53 53) u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z3034 57),Z7267,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4642 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1009,(R (R (R Z5301 u22 22) u50 50) u124 124),Z1009,Z1009⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6824,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3506,Z7463,Z3506,Z3506⟩⟩,⟨⟨Z472,(R Z4839 u100 100),Z472,Z472⟩,⟨(R u57 Z1239 57),(R (R Z5448 u50 50) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,Z6941,Z2310,Z2310⟩,⟨Z3763,Z7638,Z3763,Z3763⟩⟩,⟨⟨Z615,Z5016,Z615,Z615⟩,⟨(R Z1499 u125 125),(R (R (R Z5703 u53 53) u100 100) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2651,Z7117,Z2651,Z2651⟩,⟨Z4126,(R Z7843 u44 44),Z4126,Z4126⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4355 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z886 u22 22) u50 50),(R Z5199 u22 22),(R (R Z886 u22 22) u50 50),(R (R Z886 u22 22) u50 50)⟩,⟨Z1919,Z6743,Z1919,Z1919⟩,⟨Z3328,(R Z7289 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),(R Z4704 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1064,(R Z5336 u53 53),Z1064,Z1064⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6864,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3585,(R Z7485 u44 44),Z3585,Z3585⟩⟩,⟨⟨Z514,(R Z4869 u112 112),Z514,Z514⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5482 u50 50),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u63 Z2407 63),Z6991,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3866,(R Z7714 u44 44),Z3866,Z3866⟩⟩,⟨⟨Z650,(R Z5058 u22 22),Z650,Z650⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5745 u38 38) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7157,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,(R Z4176 u53 53)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z4478 u100 100),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z938,(R (R Z5233 u22 22) u124 124),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z6762 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3386,Z7362,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z365 71),(R Z4762 u50 50),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R (R Z5371 u38 38) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2212 u44 44),Z6885,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3644,(R Z7563 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z543,(R Z4914 u112 112),Z543,Z543⟩,⟨(R Z1389 u92 92),(R Z5549 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2507,(R Z7034 u52 52),Z2507,Z2507⟩,⟨Z3990,(R Z7787 u44 44),Z3990,Z3990⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5081 u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1712,(R Z5781 u124 124),Z1712,Z1712⟩,⟨Z2864,Z7197,Z2864,Z2864⟩,(R (R Z4228 u22 22) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4282,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R (R Z5131 u100 100) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1805,(R Z5823 u50 50),Z1805,Z1805⟩,⟨(R u121 Z2963 121),Z7241,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4575 u53 53),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z978 28),(R (R Z5279 u22 22) u50 50),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2030,(R Z6791 u52 52),Z2030,Z2030⟩,⟨Z3458,Z7435,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z431 65),(R Z4793 u50 50),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,(R (R Z5401 u112 112) u124 124),Z1177,Z1177⟩,⟨Z2238,Z6920,Z2238,Z2238⟩,⟨Z3722,(R Z7619 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z583,(R Z4964 u124 124),Z583,Z583⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5678 u100 100) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z7075,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z4092,(R Z7825 u52 52),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4332,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z795,(R Z5170 u124 124),Z795,Z795⟩,⟨(R (R Z1895 u38 38) u53 53),Z6716,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R (R Z3069 u124 124) u127 127),Z7273,(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4654 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1018 u92 92),(R Z5315 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u57 Z2089 57),Z6834,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3545,Z7467,Z3545,Z3545⟩⟩,⟨⟨Z479,(R Z4844 u100 100),Z479,Z479⟩,⟨(R u121 Z1268 121),(R (R Z5460 u38 38) u53 53),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6969 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3829,(R Z7678 u44 44),Z3829,Z3829⟩⟩,⟨⟨Z628,(R Z5029 u112 112),Z628,Z628⟩,⟨(R u63 Z1569 63),(R Z5717 u38 38),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2657,(R Z7124 u44 44),Z2657,Z2657⟩,⟨Z4132,Z7847,Z4132,Z4132⟩⟩⟩,⟨⟨⟨Z159,(R Z4376 u100 100),Z159,Z159⟩,⟨Z903,(R Z5203 u22 22),Z903,Z903⟩,⟨Z1923,Z6749,Z1923,Z1923⟩,⟨Z3352,Z7295,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z337 7),(R Z4740 u38 38),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1074 u81 81),(R Z5354 u100 100),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2164,Z6869,Z2164,Z2164⟩,⟨Z3593,Z7496,Z3593,Z3593⟩⟩,⟨⟨Z519,(R Z4876 u112 112),Z519,Z519⟩,⟨(R u28 Z1347 28),(R (R Z5488 u50 50) u112 112),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2440,Z7015,Z2440,Z2440⟩,⟨Z3881,Z7724,Z3881,Z3881⟩⟩,⟨⟨Z654,(R Z5064 u22 22),Z654,Z654⟩,⟨(R u1 Z1666 1),Z5756,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,(R Z7167 u44 44),Z2757,Z2757⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4492 u50 50) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R Z5253 u22 22) u100 100),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6766,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3415,Z7367,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z369 71),(R Z4768 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2219,Z6889,Z2219,Z2219⟩,⟨Z3651,Z7583,Z3651,Z3651⟩⟩,⟨⟨Z547,(R Z4921 u22 22),Z547,Z547⟩,⟨(R u28 Z1396 28),(R (R Z5570 u112 112) u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u121 Z2541 121),Z7042,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4014,(R (R Z7792 u44 44) u52 52),Z4014,Z4014⟩⟩,⟨⟨Z705,(R Z5090 u100 100),Z705,Z705⟩,⟨Z1744,Z5791,Z1744,Z1744⟩,⟨(R (R Z2875 u120 120) u127 127),Z7202,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4294,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R (R Z5141 u38 38) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u100 100),(R (R Z5833 u53 53) u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3020 57),Z7247,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4594 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z987 28),(R Z5287 u22 22),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u56 Z2047 56),(R Z6802 u44 44),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3472,(R Z7442 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z453,(R Z4801 u100 100),Z453,Z453⟩,⟨(R u96 Z1210 96),(R Z5410 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2272,Z6927,Z2272,Z2272⟩,⟨Z3739,Z7626,Z3739,Z3739⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z5000 u100 100) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1484,(R (R Z5685 u100 100) u124 124),Z1484,Z1484⟩,⟨Z2642,Z7081,Z2642,Z2642⟩,⟨Z4102,(R Z7829 u44 44),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4342 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u112 112),(R (R Z5176 u112 112) u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1900,(R Z6727 u44 44),Z1900,Z1900⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7277,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4666 u112 112) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u121 Z2117 121),Z6849,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3563,(R Z7472 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R Z488 u66 66),(R (R Z4853 u38 38) u50 50),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u121 Z1280 121),(R Z5467 u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6977,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3837,(R Z7687 u52 52),Z3837,Z3837⟩⟩,⟨⟨Z635,(R Z5037 u112 112),Z635,Z635⟩,⟨(R u96 Z1582 96),(R (R Z5725 u38 38) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2661,(R Z7143 u52 52),Z2661,Z2661⟩,⟨(R Z4148 u38 38),(R Z7852 u52 52),(R Z4148 u38 38),(R Z4148 u38 38)⟩⟩⟩,⟨⟨⟨Z163,Z4386,Z163,Z163⟩,⟨(R (R Z913 u66 66) u81 81),(R (R Z5211 u22 22) u38 38),(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z1963,Z6753,Z1963,Z1963⟩,⟨Z3359,(R Z7303 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z341 7),(R Z4751 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,(R Z5358 u100 100),Z1108,Z1108⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6876 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3609,(R Z7520 u52 52),Z3609,Z3609⟩⟩,⟨⟨Z525,(R (R Z4883 u50 50) u112 112),Z525,Z525⟩,⟨Z1378,(R (R Z5497 u50 50) u124 124),Z1378,Z1378⟩,⟨(R (R Z2451 u112 112) u127 127),Z7022,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3885,(R Z7729 u44 44),Z3885,Z3885⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5069 u22 22) u53 53),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5764 u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7172 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4506 u100 100) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z961,(R (R Z5259 u22 22) u38 38),Z961,Z961⟩,⟨(R u7 Z1997 7),Z6774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3427,Z7380,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R Z4774 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R Z5383 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z6894,Z2223,Z2223⟩,⟨Z3663,(R Z7601 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u28 Z552 28),Z4937,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1403 28),(R (R Z5582 u53 53) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2556 u81 81),(R Z7051 u52 52),(R Z2556 u81 81),(R Z2556 u81 81)⟩,⟨Z4031,(R Z7806 u52 52),Z4031,Z4031⟩⟩,⟨⟨(R u7 Z714 7),Z5094,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1761 u66 66) u100 100),(R (R Z5798 u53 53) u112 112),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R u56 Z2888 56),Z7210,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R (R Z4247 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,(R Z5151 u50 50),Z771,Z771⟩,⟨Z1822,(R (R Z5843 u53 53) u112 112),Z1822,Z1822⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7262,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4614 u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1002,(R (R Z5293 u22 22) u112 112),Z1002,Z1002⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6811,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3500,Z7456,Z3500,Z3500⟩⟩,⟨⟨Z461,(R Z4807 u50 50),Z461,Z461⟩,⟨(R u96 Z1222 96),(R (R Z5443 u38 38) u100 100),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6935,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3758,(R Z7630 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z5008 u38 38) u53 53),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5694 u50 50) u53 53) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2646,(R Z7105 u52 52),Z2646,Z2646⟩,⟨(R Z4115 u124 124),(R Z7835 u52 52),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4348 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z825 1),(R Z5193 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1908,Z6733,Z1908,Z1908⟩,⟨Z3318,(R Z7285 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4687 u50 50) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1049 u53 53),(R Z5323 u53 53),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2125 121),Z6855,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3575,(R Z7481 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z493,Z4863,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),Z5473,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6985,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3860,Z7707,Z3860,Z3860⟩⟩,⟨⟨Z644,(R (R Z5045 u50 50) u124 124),Z644,Z644⟩,⟨(R Z1605 u127 127),(R (R Z5738 u38 38) u50 50),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2665,Z7151,Z2665,Z2665⟩,(R Z4166 u50 50)⟩⟩,⟨⟨⟨Z184,(R Z4414 u124 124),Z184,Z184⟩,⟨Z922,(R (R Z5215 u22 22) u112 112),Z922,Z922⟩,⟨(R (R Z1975 u110 110) u118 118),Z6758,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3376,(R Z7330 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z361 71),(R Z4756 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5365 u38 38),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2189,(R Z6880 u44 44),Z2189,Z2189⟩,⟨Z3620,(R Z7550 u52 52),Z3620,Z3620⟩⟩,⟨⟨Z535,(R (R Z4892 u50 50) u124 124),Z535,Z535⟩,⟨Z1385,(R (R Z5530 u100 100) u124 124),Z1385,Z1385⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7030,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3978,Z7777,Z3978,Z3978⟩⟩,⟨⟨Z680,(R Z5077 u38 38),Z680,Z680⟩,⟨(R u65 Z1701 65),(R (R Z5772 u112 112) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2771 u125 125),Z7187,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4539 u38 38) u53 53),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z968,(R (R Z5263 u22 22) u38 38),Z968,Z968⟩,⟨(R u71 Z2013 71),Z6778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3443,(R Z7392 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u22 22) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5390 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,Z6898,Z2228,Z2228⟩,⟨Z3696,Z7605,Z3696,Z3696⟩⟩,⟨⟨(R u28 Z560 28),Z4947,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1410 28),(R (R (R Z5659 u38 38) u53 53) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7059,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨(R Z4056 u22 22),(R Z7812 u44 44),(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩,⟨⟨(R u7 Z722 7),(R Z5100 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R (R Z5805 u50 50) u124 124),Z1773,Z1773⟩,⟨(R u57 Z2945 57),Z7222,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4271 u38 38),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R Z5128 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5818 u112 112),Z1791,Z1791⟩,⟨(R u121 Z2957 121),Z7237,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z293,(R Z4566 u50 50),Z293,Z293⟩,⟨Z973,(R (R Z5275 u22 22) u124 124),Z973,Z973⟩,⟨(R u71 Z2022 71),Z6786,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3451,(R Z7421 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z427 65),Z4790,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R (R Z5397 u50 50) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2235,(R Z6915 u52 52),Z2235,Z2235⟩,⟨Z3715,(R Z7614 u44 44),Z3715,Z3715⟩⟩,⟨⟨Z577,(R Z4959 u112 112),Z577,Z577⟩,⟨Z1447,(R Z5672 u100 100),Z1447,Z1447⟩,⟨Z2613,Z7070,Z2613,Z2613⟩,⟨Z4067,Z7820,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4324 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z785,(R Z5166 u50 50),Z785,Z785⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5864 u53 53) u124 124),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3058 121),(R Z7268 u44 44),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4643 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1012,(R (R Z5303 u22 22) u53 53),Z1012,Z1012⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6827 u52 52),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3517,(R Z7464 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z473,(R Z4840 u100 100),Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R Z5450 u53 53) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6942 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3764,(R Z7639 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z620,(R Z5019 u124 124),Z620,Z620⟩,⟨Z1553,(R (R Z5711 u38 38) u50 50),Z1553,Z1553⟩,⟨Z2652,Z7119,Z2652,Z2652⟩,⟨Z4128,(R (R Z7844 u44 44) u52 52),Z4128,Z4128⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5200 u22 22),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1920,(R Z6744 u44 44),Z1920,Z1920⟩,⟨Z3335,(R Z7290 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z334,(R (R Z4715 u53 53) u124 124),Z334,Z334⟩,⟨(R Z1070 u81 81),(R Z5338 u124 124),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6865 u44 44),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3586,(R Z7486 u52 52),Z3586,Z3586⟩⟩,⟨⟨Z515,(R Z4870 u50 50),Z515,Z515⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5483,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u63 Z2413 63),(R Z7005 u44 44),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3868,(R Z7716 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z651,(R (R Z5061 u22 22) u100 100),Z651,Z651⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R (R Z5748 u38 38) u53 53) u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7163 u44 44),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨Z194,(R Z4484 u100 100),Z194,Z194⟩,⟨Z940,(R (R Z5249 u22 22) u100 100),Z940,Z940⟩,⟨(R u7 Z1986 7),Z6763,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3388,Z7363,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),Z4763,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5373,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2213 u44 44),Z6886,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3645,(R Z7566 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z544,(R Z4915 u50 50),Z544,Z544⟩,⟨(R Z1390 u92 92),(R Z5557 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2522 57),(R Z7036 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3992,(R Z7789 u52 52),Z3992,Z3992⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5082 u50 50),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1727,(R (R Z5784 u53 53) u124 124),Z1727,Z1727⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7198 u44 44),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R (R Z4230 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4284,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R (R Z5132 u50 50) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,(R (R Z5824 u50 50) u53 53),Z1808,Z1808⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7243,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z297,(R Z4582 u124 124),Z297,Z297⟩,⟨(R u28 Z981 28),(R Z5280 u22 22),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2035,Z6793,Z2035,Z2035⟩,⟨Z3469,Z7436,Z3469,Z3469⟩⟩,⟨⟨Z436,Z4794,Z436,Z436⟩,⟨Z1182,(R (R Z5404 u50 50) u53 53),Z1182,Z1182⟩,⟨Z2239,Z6923,Z2239,Z2239⟩,⟨Z3733,(R Z7623 u44 44),Z3733,Z3733⟩⟩,⟨⟨Z585,(R Z4977 u124 124),Z585,Z585⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5680 u100 100) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z7077,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R Z4095 u112 112),Z7826,(R Z4095 u112 112),(R Z4095 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u96 Z796 96),(R (R Z5172 u50 50) u112 112),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1897 u53 53),Z6723,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7274 u44 44),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4655 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1020 u92 92),(R Z5316 u38 38),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u57 Z2095 57),(R Z6835 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩,⟨⟨Z482,(R (R Z4845 u53 53) u100 100),Z482,Z482⟩,⟨(R u121 Z1271 121),(R (R Z5462 u38 38) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z6971,Z2334,Z2334⟩,⟨Z3830,(R Z7682 u44 44),Z3830,Z3830⟩⟩,⟨⟨Z629,(R Z5030 u50 50),Z629,Z629⟩,⟨(R Z1574 u32 32),(R (R Z5718 u38 38) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2658,(R Z7126 u52 52),Z2658,Z2658⟩,⟨(R Z4142 u100 100),(R Z7848 u52 52),(R Z4142 u100 100),(R Z4142 u100 100)⟩⟩⟩,⟨⟨⟨Z160,(R Z4379 u38 38),Z160,Z160⟩,⟨Z905,(R (R Z5204 u22 22) u53 53),Z905,Z905⟩,⟨Z1951,Z6750,Z1951,Z1951⟩,⟨Z3353,Z7298,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z338 7),(R Z4745 u50 50),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1075 u81 81),(R Z5355 u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2171,(R Z6872 u52 52),Z2171,Z2171⟩,⟨Z3595,(R Z7497 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z520,(R Z4877 u50 50),Z520,Z520⟩,⟨(R u28 Z1349 28),(R (R Z5490 u53 53) u112 112),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7017,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3882,(R Z7725 u52 52),Z3882,Z3882⟩⟩,⟨⟨Z657,(R Z5065 u22 22),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5757 u53 53),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,(R (R Z7168 u44 44) u52 52),Z2758,Z2758⟩,(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z948,(R (R (R Z5254 u22 22) u53 53) u100 100),Z948,Z948⟩,⟨(R u7 Z1993 7),Z6767,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3422,(R Z7373 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z370 71),(R Z4769 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R Z5378 u53 53),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z6890,Z2220,Z2220⟩,⟨Z3656,(R Z7584 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z548,(R Z4927 u22 22),Z548,Z548⟩,⟨(R u28 Z1397 28),(R (R Z5573 u50 50) u53 53),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u121 Z2544 121),Z7046,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z4018,(R Z7793 u44 44),Z4018,Z4018⟩⟩,⟨⟨(R u7 Z707 7),(R Z5091 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,(R Z5794 u124 124),Z1746,Z1746⟩,⟨(R (R Z2876 u120 120) u127 127),Z7206,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4238 u22 22) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4295,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z754,(R (R Z5142 u38 38) u50 50),Z754,Z754⟩,⟨(R Z1816 u100 100),(R (R Z5838 u50 50) u112 112),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u57 Z3021 57),Z7258,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4598 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z997,(R (R Z5288 u22 22) u53 53),Z997,Z997⟩,⟨Z2048,(R Z6804 u52 52),Z2048,Z2048⟩,⟨Z3489,Z7443,Z3489,Z3489⟩⟩,⟨⟨Z456,(R Z4802 u38 38),Z456,Z456⟩,⟨(R u96 Z1213 96),(R (R Z5413 u53 53) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6928 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3741,(R Z7627 u44 44),Z3741,Z3741⟩⟩,⟨⟨Z594,(R Z5003 u38 38),Z594,Z594⟩,⟨Z1485,(R (R (R Z5687 u50 50) u100 100) u112 112),Z1485,Z1485⟩,⟨Z2643,(R Z7091 u44 44),Z2643,Z2643⟩,⟨Z4103,(R Z7830 u52 52),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4344 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z814 1),(R (R Z5179 u50 50) u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1902,(R Z6729 u52 52),Z1902,Z1902⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7278,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4667 u112 112) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1044 u22 22),(R Z5320 u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u121 Z2119 121),Z6851,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3564,Z7473,Z3564,Z3564⟩⟩,⟨⟨(R Z490 u66 66),(R (R Z4857 u38 38) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R Z1282 u81 81),Z5468,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6981,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3854,(R Z7701 u44 44),Z3854,Z3854⟩⟩,⟨⟨Z637,(R (R Z5038 u53 53) u112 112),Z637,Z637⟩,⟨(R u96 Z1584 96),(R (R Z5730 u38 38) u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2662,Z7145,Z2662,Z2662⟩,Z4150⟩⟩,⟨⟨⟨Z164,Z4403,Z164,Z164⟩,⟨(R (R Z914 u66 66) u81 81),(R Z5212 u22 22),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6755,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z3372,Z7306,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z342 7),Z4752,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1114,(R (R Z5359 u53 53) u100 100),Z1114,Z1114⟩,⟨(R Z2186 u122 122),Z6877,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3610,(R Z7537 u52 52),Z3610,Z3610⟩⟩,⟨⟨Z526,(R (R Z4885 u53 53) u112 112),Z526,Z526⟩,⟨Z1379,(R Z5501 u124 124),Z1379,Z1379⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7027 u44 44),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3886,(R Z7732 u52 52),Z3886,Z3886⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5071 u22 22) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5768 u50 50) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7173,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4508 u100 100) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z964 u81 81),(R (R Z5260 u22 22) u38 38),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u71 Z2007 71),(R Z6775 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3428,(R Z7388 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4777 u22 22) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R Z5384 u50 50),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z6895,Z2224,Z2224⟩,⟨Z3665,Z7602,Z3665,Z3665⟩⟩,⟨⟨(R u28 Z554 28),Z4944,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1404 28),(R (R Z5655 u38 38) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2589,Z7052,Z2589,Z2589⟩,⟨(R Z4036 u53 53),(R Z7808 u44 44),(R Z4036 u53 53),(R Z4036 u53 53)⟩⟩,⟨⟨(R u7 Z716 7),(R Z5095 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1762 u66 66) u100 100),(R (R Z5800 u112 112) u124 124),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7213 u52 52),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R (R Z4248 u22 22) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4307 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z779 u32 32),(R Z5155 u124 124),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1825,(R (R Z5845 u112 112) u124 124),Z1825,Z1825⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7263 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4624 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1003,(R (R (R Z5294 u22 22) u53 53) u112 112),Z1003,Z1003⟩,⟨(R (R Z2078 u100 100) u112 112),Z6813,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3501,(R Z7457 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z467,(R Z4809 u53 53),Z467,Z467⟩,⟨(R u96 Z1225 96),(R Z5444 u100 100),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6937,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,⟨Z3759,(R Z7632 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z5010 u38 38) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5696 u50 50) u100 100) u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2647,Z7106,Z2647,Z2647⟩,⟨(R Z4116 u124 124),Z7836,(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z827 1),(R (R Z5196 u22 22) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1909,Z6736,Z1909,Z1909⟩,⟨Z3319,Z7286,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4688 u50 50) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1051,(R Z5325 u124 124),Z1051,Z1051⟩,⟨(R u121 Z2126 121),(R Z6859 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3581,Z7482,Z3581,Z3581⟩⟩,⟨⟨Z499,(R Z4864 u53 53),Z499,Z499⟩,⟨Z1322,(R Z5477 u53 53),Z1322,Z1322⟩,⟨Z2401,Z6987,Z2401,Z2401⟩,⟨Z3861,(R Z7708 u44 44),Z3861,Z3861⟩⟩,⟨⟨Z646,(R Z5049 u124 124),Z646,Z646⟩,⟨(R u96 Z1640 96),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2696,Z7153,Z2696,Z2696⟩,(R Z4168 u50 50)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4415 u124 124),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z924,(R (R Z5216 u22 22) u50 50),Z924,Z924⟩,⟨(R (R Z1976 u110 110) u118 118),Z6759,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3382,Z7332,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z362 71),Z4758,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5366 u38 38) u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2204,(R Z6881 u52 52),Z2204,Z2204⟩,⟨Z3633,(R Z7557 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z538,(R (R Z4899 u53 53) u124 124),Z538,Z538⟩,⟨Z1386,(R (R Z5536 u38 38) u50 50),Z1386,Z1386⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7031 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨(R Z3982 u22 22),(R Z7778 u44 44),(R Z3982 u22 22),(R Z3982 u22 22)⟩⟩,⟨⟨Z683,Z5078,Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R Z5775 u50 50) u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7189,Z2825,Z2825⟩,(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4540 u38 38) u53 53),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z969 u81 81),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u71 Z2016 71),Z6779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3445,(R (R Z7393 u44 44) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),Z4784,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5391 u50 50),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,(R Z6899 u52 52),Z2230,Z2230⟩,⟨Z3707,Z7607,Z3707,Z3707⟩⟩,⟨⟨(R u28 Z563 28),(R Z4948 u53 53),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1414 28),(R (R (R Z5661 u38 38) u100 100) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7060,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z4058,(R (R Z7813 u44 44) u52 52),Z4058,Z4058⟩⟩,⟨⟨(R u7 Z723 7),(R Z5103 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R Z5807 u53 53),Z1787,Z1787⟩,⟨(R u57 Z2947 57),(R Z7223 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4274,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z5129 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1802,(R (R Z5819 u53 53) u112 112),Z1802,Z1802⟩,⟨(R u121 Z2961 121),Z7239,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z294 u66 66),Z4570,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u28 Z975 28),(R Z5277 u22 22),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2023 71),Z6788,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3452,Z7423,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z428 65),Z4791,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5398 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2236,Z6916,Z2236,Z2236⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩,⟨⟨Z579,(R Z4960 u50 50),Z579,Z579⟩,⟨Z1461,(R (R Z5673 u100 100) u112 112),Z1461,Z1461⟩,⟨Z2629,Z7073,Z2629,Z2629⟩,⟨(R Z4076 u100 100),(R Z7823 u44 44),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4326 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z787 96),Z5167,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z7269,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4644 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1015,(R (R Z5305 u22 22) u124 124),Z1015,Z1015⟩,⟨Z2083,Z6831,Z2083,Z2083⟩,⟨Z3519,Z7465,Z3519,Z3519⟩⟩,⟨⟨Z476,(R (R Z4842 u100 100) u112 112),Z476,Z476⟩,⟨(R u57 Z1248 57),(R (R Z5452 u100 100) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6945,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3789,Z7662,Z3789,Z3789⟩⟩,⟨⟨Z621,(R Z5022 u112 112),Z621,Z621⟩,⟨Z1565,(R (R Z5713 u38 38) u53 53),Z1565,Z1565⟩,⟨Z2655,Z7120,Z2655,Z2655⟩,⟨Z4130,(R Z7845 u44 44),Z4130,Z4130⟩⟩⟩,⟨⟨⟨Z141,(R Z4363 u124 124),Z141,Z141⟩,⟨(R (R Z890 u22 22) u50 50),(R (R Z5201 u22 22) u112 112),(R (R Z890 u22 22) u50 50),(R (R Z890 u22 22) u50 50)⟩,⟨Z1921,(R Z6746 u52 52),Z1921,Z1921⟩,⟨Z3337,(R Z7292 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4716 u53 53) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1072 u81 81),(R (R Z5352 u38 38) u100 100),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6866,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3589,Z7492,Z3589,Z3589⟩⟩,⟨⟨Z517,(R Z4872 u53 53),Z517,Z517⟩,⟨Z1341,(R Z5484 u53 53),Z1341,Z1341⟩,⟨Z2423,(R Z7007 u52 52),Z2423,Z2423⟩,⟨Z3875,(R Z7719 u44 44),Z3875,Z3875⟩⟩,⟨⟨Z652,(R (R Z5062 u22 22) u38 38),Z652,Z652⟩,⟨Z1659,Z5753,Z1659,Z1659⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),(R Z7165 u52 52),(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4488 u100 100) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R (R (R Z5251 u22 22) u100 100) u112 112),Z941,Z941⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3390,Z7365,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z367 71),(R Z4764 u53 53),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5375 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2216,Z6887,Z2216,Z2216⟩,⟨Z3647,(R Z7576 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z545,(R Z4917 u53 53),Z545,Z545⟩,⟨(R Z1391 u92 92),(R Z5560 u50 50),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 Z2535 121),Z7038,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4002 u100 100),Z7790,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5083,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5789 u112 112),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7200 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R Z4231 u22 22) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4286 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R (R Z5134 u53 53) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u100 100),(R (R Z5826 u50 50) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z3018,(R Z7244 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R Z298 u66 66),(R Z4583 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z982,(R (R Z5281 u22 22) u53 53),Z982,Z982⟩,⟨(R u56 Z2036 56),Z6797,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3470,Z7437,Z3470,Z3470⟩⟩,⟨⟨Z440,(R Z4795 u53 53),Z440,Z440⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5406 u50 50) u124 124),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2240,Z6924,Z2240,Z2240⟩,⟨Z3735,Z7624,Z3735,Z3735⟩⟩,⟨⟨Z587,(R (R Z4995 u100 100) u112 112),Z587,Z587⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5681 u50 50) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2638 u52 52),(R Z7078 u44 44),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨(R Z4096 u112 112),(R Z7827 u44 44),(R Z4096 u112 112),(R Z4096 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4338,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z798 96),(R Z5173 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1898,Z6724,Z1898,Z1898⟩,⟨(R u63 Z3228 63),Z7275,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4658 u53 53) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1021 u92 92),Z5317,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2112 121),(R Z6837 u52 52),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3547,(R Z7470 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z485,(R (R Z4847 u100 100) u124 124),Z485,Z485⟩,⟨(R u121 Z1274 121),Z5465,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z6974,Z2336,Z2336⟩,⟨Z3833,(R (R Z7683 u44 44) u52 52),Z3833,Z3833⟩⟩,⟨⟨Z631,Z5031,Z631,Z631⟩,⟨(R u96 Z1580 96),(R (R Z5719 u38 38) u50 50),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2659,Z7127,Z2659,Z2659⟩,⟨(R Z4143 u100 100),(R (R Z7849 u44 44) u52 52),(R Z4143 u100 100),(R Z4143 u100 100)⟩⟩⟩,⟨⟨⟨Z161,Z4382,Z161,Z161⟩,⟨Z908,(R (R Z5206 u22 22) u124 124),Z908,Z908⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,⟨Z3355,Z7299,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z339 7),Z4746,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R (R Z5356 u100 100) u112 112),Z1103,Z1103⟩,⟨Z2177,(R Z6874 u44 44),Z2177,Z2177⟩,⟨Z3596,(R Z7499 u52 52),Z3596,Z3596⟩⟩,⟨⟨Z522,Z4878,Z522,Z522⟩,⟨Z1358,(R (R Z5492 u112 112) u124 124),Z1358,Z1358⟩,⟨(R Z2449 u112 112),(R Z7018 u44 44),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3883,(R Z7727 u44 44),Z3883,Z3883⟩⟩,⟨⟨Z663,(R (R Z5066 u22 22) u112 112),Z663,Z663⟩,⟨(R u65 Z1689 65),(R Z5759 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2761,(R Z7169 u44 44),Z2761,Z2761⟩,(R (R Z4206 u22 22) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4495 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z950,(R (R (R Z5256 u22 22) u100 100) u124 124),Z950,Z950⟩,⟨(R u7 Z1995 7),Z6770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3424,Z7374,Z3424,Z3424⟩⟩,⟨⟨Z386,(R (R Z4772 u22 22) u100 100),Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5380 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,Z6892,Z2221,Z2221⟩,⟨Z3658,(R Z7586 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4930 u22 22) u112 112),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),(R (R Z5575 u50 50) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u121 Z2547 121),Z7048,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4022 u112 112),(R Z7799 u44 44),(R Z4022 u112 112),(R Z4022 u112 112)⟩⟩,⟨⟨(R u7 Z710 7),Z5092,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,(R (R Z5796 u50 50) u112 112),Z1755,Z1755⟩,⟨(R Z2877 u127 127),Z7208,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R Z4240 u22 22) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4298 u53 53),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R Z5144 u38 38) u53 53),Z758,Z758⟩,⟨Z1817,(R (R (R Z5839 u50 50) u53 53) u112 112),Z1817,Z1817⟩,⟨(R u57 Z3022 57),Z7260,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4602,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z999,(R (R Z5290 u22 22) u124 124),Z999,Z999⟩,⟨(R u56 Z2049 56),Z6809,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3495,Z7453,Z3495,Z3495⟩⟩,⟨⟨Z458,Z4805,Z458,Z458⟩,⟨(R u96 Z1219 96),(R Z5424 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6933,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3756,(R (R Z7628 u44 44) u52 52),Z3756,Z3756⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z5005 u38 38) u112 112),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1487,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1487,Z1487⟩,⟨Z2644,(R Z7093 u52 52),Z2644,Z2644⟩,⟨(R Z4107 u53 53),(R Z7832 u52 52),(R Z4107 u53 53),(R Z4107 u53 53)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4346 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),(R (R Z5181 u50 50) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z6731,Z1903,Z1903⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7283 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4675 u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5321 u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u121 Z2121 121),(R Z6852 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3569,(R Z7479 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R Z491 u66 66),Z4860,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1288,(R Z5469 u53 53),Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),Z6983,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3858,(R Z7703 u52 52),Z3858,Z3858⟩⟩,⟨⟨Z638,(R (R Z5040 u112 112) u124 124),Z638,Z638⟩,⟨(R u96 Z1585 96),(R (R (R Z5732 u38 38) u50 50) u112 112),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2663,Z7147,Z2663,Z2663⟩,Z4154⟩⟩,⟨⟨⟨Z165,(R Z4407 u53 53),Z165,Z165⟩,⟨(R (R Z915 u66 66) u81 81),(R Z5213 u22 22),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R Z1973 u118 118),Z6756,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3373,(R Z7316 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z343 7),Z4753,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),(R (R Z5361 u100 100) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6878 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3611,Z7547,Z3611,Z3611⟩⟩,⟨⟨Z529,(R (R Z4887 u112 112) u124 124),Z529,Z529⟩,⟨Z1381,(R (R Z5504 u53 53) u124 124),Z1381,Z1381⟩,⟨(R Z2453 u127 127),Z7028,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨(R Z3927 u100 100),Z7769,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5073,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5769 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7175,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨Z247,(R (R Z4532 u38 38) u50 50),Z247,Z247⟩,⟨(R Z966 u81 81),(R (R (R Z5261 u22 22) u38 38) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u71 Z2010 71),Z6776,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3430,(R Z7390 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4778 u22 22) u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R Z5386 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,Z6896,Z2225,Z2225⟩,⟨Z3670,(R Z7603 u52 52),Z3670,Z3670⟩⟩,⟨⟨Z557,(R Z4945 u112 112),Z557,Z557⟩,⟨(R u28 Z1408 28),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2590,Z7055,Z2590,Z2590⟩,⟨(R Z4042 u124 124),Z7809,(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u7 Z719 7),(R Z5096 u50 50),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u66 66) u100 100),(R Z5802 u50 50),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7216,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4308 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z781 u32 32),Z5157,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1831,(R (R (R Z5848 u53 53) u112 112) u124 124),Z1831,Z1831⟩,⟨(R u57 Z3032 57),Z7264,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4631,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1006,(R (R (R Z5296 u22 22) u112 112) u124 124),Z1006,Z1006⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6814 u44 44),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3503,(R Z7459 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z469,(R Z4811 u124 124),Z469,Z469⟩,⟨(R Z1231 u120 120),(R Z5445 u100 100),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6938,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,⟨Z3760,Z7634,Z3760,Z3760⟩⟩,⟨⟨Z599,(R Z5014 u112 112),Z599,Z599⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5698 u53 53) u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2648,Z7107,Z2648,Z2648⟩,⟨(R Z4122 u22 22),(R Z7837 u44 44),(R Z4122 u22 22),(R Z4122 u22 22)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R (R Z5197 u22 22) u38 38),Z864,Z864⟩,⟨Z1911,Z6740,Z1911,Z1911⟩,⟨Z3322,(R Z7287 u44 44),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,(R Z5333 u112 112),Z1053,Z1053⟩,⟨(R u121 Z2128 121),Z6860,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3582,(R Z7483 u44 44),Z3582,Z3582⟩⟩,⟨⟨Z500,(R Z4866 u124 124),Z500,Z500⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5479 u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2402,(R Z6988 u44 44),Z2402,Z2402⟩,⟨Z3862,(R Z7710 u52 52),Z3862,Z3862⟩⟩,⟨⟨Z647,(R (R Z5052 u53 53) u124 124),Z647,Z647⟩,⟨(R u128 (R u96 Z1641 96) 128),(R (R (R Z5741 u38 38) u50 50) u124 124),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7154 u44 44),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z4172⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z4472 u38 38) u100 100),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z926,(R (R Z5218 u22 22) u53 53),Z926,Z926⟩,⟨Z1977,(R Z6760 u44 44),Z1977,Z1977⟩,⟨Z3384,(R Z7349 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z363 71),Z4759,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5367 u38 38) u50 50),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2207,(R Z6883 u52 52),Z2207,Z2207⟩,⟨Z3635,(R Z7559 u52 52),Z3635,Z3635⟩⟩,⟨⟨Z540,(R Z4909 u100 100),Z540,Z540⟩,⟨Z1387,(R (R Z5538 u38 38) u53 53),Z1387,Z1387⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7032 u44 44) u52 52),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨(R Z3984 u22 22),(R Z7780 u52 52),(R Z3984 u22 22),(R Z3984 u22 22)⟩⟩,⟨⟨Z689,Z5079,Z689,Z689⟩,⟨(R u65 Z1704 65),(R (R Z5777 u50 50) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7191,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,(R (R Z4226 u22 22) u112 112)⟩⟩,⟨⟨⟨Z287,(R (R Z4546 u38 38) u124 124),Z287,Z287⟩,⟨Z970,(R (R (R Z5266 u22 22) u38 38) u124 124),Z970,Z970⟩,⟨(R u71 Z2018 71),Z6780,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3446,(R Z7394 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),(R Z4787 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5392,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,Z6900,Z2232,Z2232⟩,⟨Z3708,(R Z7608 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z573,(R Z4950 u124 124),Z573,Z573⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5667 u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2610 u122 122),Z7061,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z4060,(R Z7815 u52 52),Z4060,Z4060⟩⟩,⟨⟨(R u7 Z725 7),(R Z5109 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,(R Z5809 u124 124),Z1788,Z1788⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7224,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4259⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42447 ok42447)
