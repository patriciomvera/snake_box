import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35285 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 90117) (lf 90117)) (node (lf 990879889489084564) (lf 9150422829054728552500) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907840311491) (lf 1130500274499485732) (lf 125907840311491) (lf 125907840311491)) (lf 9445746397715736690848)) (node (node (lf 1155085) (lf 6641602569237720039448) (lf 1155085) (lf 1155085)) (node (lf 55528894341157) (lf 126458871070816) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495237412451287052) (lf 5903624711100845686792) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763)) (node (node (lf 14161207443) (lf 15436283928) (lf 14161207443) (lf 14161207443)) (node (lf 130304007577741) (lf 136353669906516) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 5682272796012252938260) (lf 121510330671253) (lf 121510330671253)) (lf 3260681)) (node (node (lf 18143619751945) (lf 8043591158634331406380) (lf 18143619751945) (lf 18143619751945)) (node (lf 171531867422744) (lf 1130507969470382092) (lf 171531867422744) (lf 171531867422744)) (lf 52232909840411) (lf 3277119))) (node (node (node (lf 1335431) (lf 100065759780888) (lf 1335431) (lf 1335431)) (node (lf 10805829783) (lf 8412679166894570913844) (lf 10805829783) (lf 10805829783)) (node (lf 179226167271430) (lf 1130512369530224682) (lf 179226167271430) (lf 179226167271430)) (lf 13134604255219359170596)) (node (node (lf 918828891648401540) (lf 7896017195049270280216) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 161630826807302) (lf 8412679170193105797178) (lf 161630826807302) (lf 161630826807302)) (node (lf 8707854109071898083468) (lf 8191047997842755108872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712130775)) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 167129056116752) (lf 123159932829786) (lf 167129056116752) (lf 167129056116752)) (node (lf 135804653084887) (lf 8191075027137100775446) (lf 135804653084887) (lf 135804653084887)) (lf 3227925)) (node (node (lf 7969714099905612644488) (lf 8264979109117012951084) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124085) (lf 1130512368053829652) (lf 4094124085) (lf 4094124085)) (lf 15101305051) (lf 3457357))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884619280) (lf 918836590779400250) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14564335813) (lf 1130514569895690302) (lf 14564335813) (lf 14564335813)) (lf 135255433986214)) (node (node (lf 927837191354318982) (lf 1035930179077619736) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11812520100) (lf 8265105227498765598796) (lf 11812520100) (lf 11812520100)) (node (lf 14027432081) (lf 5682263784414951669772) (lf 14027432081) (lf 14027432081)) (lf 2105595)) (node (node (lf 7822230218758660702340) (lf 1116992773615976476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 8191327230915257237530) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 102815008792731) (lf 117659287601196) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248542897) (lf 1130512368188047382) (lf 17248542897) (lf 17248542897)) (lf 6376087583) (lf 3359067))) (node (node (node (lf 1630343) (lf 1884295) (lf 1630343) (lf 1630343)) (node (lf 2617548835) (lf 1008922876978135124) (lf 2617548835) (lf 2617548835)) (node (lf 113813212455107) (lf 1130522267282505802) (lf 113813212455107) (lf 113813212455107)) (lf 811059)) (node (node (lf 10805715081) (lf 8265105198911463276568) (lf 10805715081) (lf 10805715081)) (node (lf 102266125508770) (lf 8412679184486756958292) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430134419) (lf 7674521151578461880332) (lf 14430134419) (lf 14430134419)) (lf 2105569)) (node (node (lf 118209782210711) (lf 1035945572509073436) (lf 118209782210711) (lf 118209782210711)) (node (lf 134152566636692) (lf 1130500272620437512) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101272279) (lf 8191291210914331230250) (lf 15101272279) (lf 15101272279)) (lf 3244337)) (node (node (lf 15944730714125) (lf 954863188640956468) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1130525562596212762) (lf 14161584323) (lf 14161584323)) (lf 1585320401457315920) (lf 3408241)))) (node (node (node (node (lf 286727) (lf 3473789) (lf 286727) (lf 286727)) (node (lf 1302559) (lf 8412634130898297126964) (lf 1302559) (lf 1302559)) (node (lf 13758931077) (lf 1130525563267301412) (lf 13758931077) (lf 13758931077)) (lf 6778806307)) (node (node (lf 81000833945388945089052676) (lf 7822194189957278826520) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369281699) (lf 15302312036) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 666607518621007880) (lf 112713566560397) (lf 112713566560397)) (lf 958565)) (node (node (lf 1220629) (lf 819749700650762268) (lf 1220629) (lf 1220629)) (node (lf 1062946280693907596) (lf 9150566962934502342742) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 7969687075554907602964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149)) (node (node (lf 2214797321) (lf 98967589650476) (lf 2214797321) (lf 2214797321)) (node (lf 32439015923739) (lf 1130517865075179532) (lf 32439015923739) (lf 32439015923739)) (lf 1558297154224209946) (lf 3178821))) (node (node (node (lf 1597603) (lf 1026904284635267079) (lf 1597603) (lf 1597603)) (node (lf 12819095707) (lf 8265123228703135580212) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 1130525563669954602) (lf 15503777987) (lf 15503777987)) (lf 130307497435301)) (node (node (lf 253969) (lf 1035926880542687256) (lf 253969) (lf 253969)) (node (lf 12282290339) (lf 119859250413626) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 7305658325498614562824) (lf 13893198023) (lf 13893198023)) (lf 16577650871)) (node (node (lf 99516339658901) (lf 8264952078723155656732) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450157) (lf 9150612001129799385178) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 7453367393773962166294) (lf 122609976631495) (lf 122609976631495)) (lf 3277079)) (node (node (lf 972865490711117960) (lf 9150422824656682041388) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094074909) (lf 1103500665894404116) (lf 4094074909) (lf 4094074909)) (lf 15101305045) (lf 3293521))) (node (node (node (lf 11074117765) (lf 15436529799) (lf 11074117765) (lf 11074117765)) (node (lf 15100813471) (lf 1008908583326974010) (lf 15100813471) (lf 15100813471)) (node (lf 118761216065732) (lf 138001460822078) (lf 118761216065732) (lf 118761216065732)) (lf 15906676909)) (node (node (lf 3288473613) (lf 7896125281440327368728) (lf 3288473613) (lf 3288473613)) (node (lf 11812503688) (lf 119860458373196) (lf 11812503688) (lf 11812503688)) (node (lf 1728595) (lf 6272559594774731063308) (lf 1728595) (lf 1728595)) (lf 2105581)) (node (node (lf 10256524826167014998022) (lf 102265050841116) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 6863008549520194945170) (lf 137999045009434) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 999887085186564128) (lf 53332287348761) (lf 53332287348761)) (lf 3260711)) (node (node (lf 120409073885339) (lf 9150566939844758159404) (lf 120409073885339) (lf 120409073885339)) (node (lf 17181425840) (lf 1130525562327777302) (lf 17181425840) (lf 17181425840)) (lf 123710025162959) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 6346382606463792283672) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6644129827) (lf 1117009268035223636) (lf 6644129827) (lf 6644129827)) (node (lf 981897982156300482) (lf 138002668781648) (lf 981897982156300482) (lf 981897982156300482)) (lf 2056437)) (node (node (lf 14027071633) (lf 9150548914451132366872) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131661) (lf 8265123246295321624660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 8191075021639542636556) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 7896026205551489900678) (lf 123155772080156) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642742935) (lf 1130522262853320712) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384921) (lf 7969930285327948841008) (lf 14564384921) (lf 14564384921)) (lf 3424565)) (node (node (lf 10478020867438799962132) (lf 1026920782679015476) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 15235342531) (lf 1130496975696117792) (lf 15235342531) (lf 15235342531)) (lf 123710025212065) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 6375612447) (lf 8043735278220454035508) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 1130512369261789222) (lf 125908377247941) (lf 125908377247941)) (lf 15504007363)) (node (node (lf 112710479126669) (lf 8412490000317058220056) (lf 112710479126669) (lf 112710479126669)) (node (lf 11611185285) (lf 16644489336) (lf 11611185285) (lf 11611185285)) (node (lf 114912724033677) (lf 6272568599774962565128) (lf 114912724033677) (lf 114912724033677)) (lf 2007269)) (node (node (lf 46731190542357) (lf 8043555121041219354652) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 9150593984532266614870) (lf 11879702695) (lf 11879702695)) (node (lf 52232775720983) (lf 765693307493105684) (lf 52232775720983) (lf 52232775720983)) (lf 3162383)) (node (node (lf 88520954929301) (lf 963870387358842924) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584825526706189451290) (lf 1130491477332590612) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122610245066907) (lf 3260743))) (node (node (node (lf 1409359877) (lf 10201653272) (lf 1409359877) (lf 1409359877)) (node (lf 14966841503) (lf 8412724202890844700724) (lf 14966841503) (lf 14966841503)) (node (lf 127008023044291) (lf 1130512369932877872) (lf 127008023044291) (lf 127008023044291)) (lf 9003074083391570215076)) (node (node (lf 1433745) (lf 954863186761908248) (lf 1433745) (lf 1433745)) (node (lf 15503646887) (lf 9150611983537613340730) (lf 15503646887) (lf 15503646887)) (node (lf 6510223437) (lf 7969885227341442498568) (lf 6510223437) (lf 6510223437)) (lf 8121032793)) (node (node (lf 117110136316053) (lf 9150395794262824747036) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 1035953273653985376) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068439) (lf 8191327228716233981974) (lf 135804653068439) (lf 135804653068439)) (lf 3277083)) (node (node (lf 50029725442067) (lf 8043735273822407524396) (lf 50029725442067) (lf 50029725442067)) (node (lf 174826577149982) (lf 1130488178931875862) (lf 174826577149982) (lf 174826577149982)) (lf 14832803997) (lf 3473749))) (node (node (node (lf 13221798021) (lf 12482723851) (lf 13221798021) (lf 13221798021)) (node (lf 123705863938193) (lf 954875283403079756) (lf 123705863938193) (lf 123705863938193)) (node (lf 118761216065672) (lf 1130525565414785092) (lf 118761216065672) (lf 118761216065672)) (lf 860209)) (node (node (lf 5435957257) (lf 112160387203096) (lf 5435957257) (lf 5435957257)) (node (lf 1342104577746755594) (lf 1035953272311808076) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 5839151123) (lf 7305577262904345001996) (lf 5839151123) (lf 5839151123)) (lf 1941725)) (node (node (lf 10256777031044682629126) (lf 7896161312436369653788) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074917) (lf 1130480481410842632) (lf 4094074917) (lf 4094074917)) (node (lf 66526426865689) (lf 8191291207615796346916) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 981871590655615122) (lf 1035953270164324396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1597507) (lf 1130496975293464602) (lf 1597507) (lf 1597507)) (lf 1008928926708973774) (lf 3490145))) (node (node (node (lf 1122437) (lf 7526974227183351070744) (lf 1122437) (lf 1122437)) (node (lf 15235063971) (lf 126458199982166) (lf 15235063971) (lf 15235063971)) (node (lf 119860593516738) (lf 138003608305758) (lf 119860593516738) (lf 119860593516738)) (lf 2056439)) (node (node (lf 1812111379) (lf 9150566928849641881624) (lf 1812111379) (lf 1812111379)) (node (lf 90671650296583557193433100) (lf 1035951073825390676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12544308436063486623764) (lf 765688909446594572) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3293443)) (node (node (lf 13745439023113) (lf 15436316700) (lf 13745439023113) (lf 13745439023113)) (node (lf 855784546461073558) (lf 1130484879725854732) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711885013) (lf 8191327250706466537534) (lf 16711885013) (lf 16711885013)) (lf 3227961)) (node (node (lf 88521223397525) (lf 7527109350565335220276) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 1130512368859136032) (lf 1613893) (lf 1613893)) (lf 123709890961569) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 4228112407) (lf 116560312827956) (lf 4228112407) (lf 4228112407)) (node (lf 8412670172895966150788) (lf 1130525563401519142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731139264581)) (node (node (lf 112711552835717) (lf 819754098428903448) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369281669) (lf 8265096210403906191418) (lf 15369281669) (lf 15369281669)) (node (lf 8117504253868195217548) (lf 675614717875765256) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 991351)) (node (node (lf 83418980732527781374738436) (lf 94568469331996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 15436791894) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 7010456384819777716246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455)) (node (node (lf 119307817394327) (lf 12215222316) (lf 119307817394327) (lf 119307817394327)) (node (lf 1126004372998078634) (lf 1130500273425743892) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9224371956933029675162) (lf 3244363))) (node (node (node (lf 2483134469) (lf 837768490630152199) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 125356405981236) (lf 53328528777241) (lf 53328528777241)) (node (lf 13356277897) (lf 1130525564072607792) (lf 13356277897) (lf 13356277897)) (lf 135255434215622)) (node (node (lf 1695879) (lf 126456052252696) (lf 1695879) (lf 1695879)) (node (lf 11208532105) (lf 7896161338824648720460) (lf 11208532105) (lf 11208532105)) (node (lf 14027448525) (lf 8191291192222633558024) (lf 14027448525) (lf 14027448525)) (lf 140754200461528)) (node (node (lf 117110136283269) (lf 1008906382558887964) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550840499) (lf 1117019166458445920) (lf 12550840499) (lf 12550840499)) (node (lf 9076770979996205891734) (lf 8191075029336124031002) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 9150539918246993887276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819292335) (lf 1130496975025029142) (lf 12819292335) (lf 12819292335)) (lf 6510338139) (lf 3424599))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (node (lf 15100813465) (lf 126457528893516) (lf 15100813465) (lf 15100813465)) (node (lf 12175256454401242972170) (lf 1130522267014070342) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 974965)) (node (node (lf 9731940489) (lf 1035944472728993816) (lf 9731940489) (lf 9731940489)) (node (lf 102816082649251) (lf 1117019165116268620) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 8191020978444014092300) (lf 14295916739) (lf 14295916739)) (lf 778303)) (node (node (lf 118208171548823) (lf 116558702215196) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 1130491476527284232) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509781) (lf 972868785957175334) (lf 123709622509781) (lf 123709622509781)) (lf 3457325)) (node (node (lf 1286173) (lf 1117019162968784940) (lf 1286173) (lf 1286173)) (node (lf 5570650179) (lf 1130512368456482842) (lf 5570650179) (lf 5570650179)) (lf 1008928926440472734) (lf 3424613))) (node (node (node (lf 106507) (lf 8412417942723020161048) (lf 106507) (lf 106507)) (node (lf 12013887651) (lf 1026940574022533210) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 7674476113383164837896) (lf 42336231399437) (lf 42336231399437)) (lf 2056419)) (node (node (lf 12013707411) (lf 9150593950447406153752) (lf 12013707411) (lf 12013707411)) (node (lf 97318390292621) (lf 125358553464916) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 7969930265536739541004) (lf 119311307530389) (lf 119311307530389)) (lf 3514795)) (node (node (lf 48930482233367) (lf 6862999537914772619308) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220062870) (lf 1130493675819008012) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272217) (lf 8191327257303536304202) (lf 15101272217) (lf 15101272217)) (lf 3391803)) (node (node (lf 88521223348365) (lf 8264979113515059462196) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931139) (lf 1130525562998865952) (lf 13758931139) (lf 13758931139)) (lf 9445746397716005191888) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 155653) (lf 155653)) (node (lf 990879889489084556) (lf 7822338320538517733428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182403) (lf 1130507971080994852) (lf 125908377182403) (lf 125908377182403)) (lf 9445746396616225063072)) (node (node (lf 42334217707533) (lf 819749700382326808) (lf 42334217707533) (lf 42334217707533)) (node (lf 10773348923200854310916) (lf 15033876576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495239061920055308) (lf 7305577260705321746440) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691)) (node (node (lf 12013756563) (lf 1117019161626607640) (lf 12013756563) (lf 12013756563)) (node (lf 130303739076749) (lf 8412697199984778100822) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 5903633724897170210836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293449)) (node (node (lf 2214797333) (lf 8264952087519248678956) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1130511268005314572) (lf 1531963) (lf 1531963)) (lf 50033349713947) (lf 3309887))) (node (node (node (lf 1597575) (lf 100065758871563) (lf 1597575) (lf 1597575)) (node (lf 12819112095) (lf 1035945574119686196) (lf 12819112095) (lf 12819112095)) (node (lf 1468220762288046086) (lf 1130514568553513002) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 13134604253569890156580)) (node (node (lf 918828892453732493) (lf 8043591147639215128600) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 161630826807302) (lf 1035945574522339386) (lf 161630826807302) (lf 161630826807302)) (node (lf 14027448523) (lf 7969714090555602108424) (lf 14027448523) (lf 14027448523)) (lf 16712130743)) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 9150593986731289870426) (lf 11879702701) (lf 11879702701)) (node (lf 122610110881943) (lf 720658410730946582) (lf 122610110881943) (lf 122610110881943)) (lf 3162391)) (node (node (lf 972865490711134356) (lf 8412553061706957799468) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 1130514567077117972) (lf 4094124077) (lf 4094124077)) (lf 14832853205) (lf 3490125))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 11074084997) (lf 11074084997)) (node (lf 10625756950164750401552) (lf 954865387798429754) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14027366537) (lf 1130517868430622782) (lf 14027366537) (lf 14027366537)) (lf 1108012517094375590)) (node (node (lf 1187857) (lf 102264782405656) (lf 1187857) (lf 1187857)) (node (lf 96768164659336) (lf 8412679180088710447180) (lf 96768164659336) (lf 96768164659336)) (node (lf 123709085556881) (lf 5903624713299868942348) (lf 123709085556881) (lf 123709085556881)) (lf 2056429)) (node (node (lf 7822230220957683957892) (lf 7822257242551085383708) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388627) (lf 16644882552) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 972862188887408666) (lf 66526426882133) (lf 66526426882133)) (lf 3162407)) (node (node (lf 120407194837147) (lf 9150548925446248644652) (lf 120407194837147) (lf 120407194837147)) (node (lf 17248542881) (lf 1130514567211335702) (lf 17248542881) (lf 17248542881)) (lf 123710025195735) (lf 3391835))) (node (node (node (lf 1122313) (lf 16643981319) (lf 1122313) (lf 1122313)) (node (lf 2885984291) (lf 1026937275487649876) (lf 2885984291) (lf 2885984291)) (node (lf 120410416455883) (lf 1130525565817438282) (lf 120410416455883) (lf 120410416455883)) (lf 679987)) (node (node (lf 11879456905) (lf 8412679151501408124952) (lf 11879456905) (lf 11879456905)) (node (lf 102266259726498) (lf 1035945576267169876) (lf 102266259726498) (lf 102266259726498)) (node (lf 14698569923) (lf 7969687071156861091852) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 6715326495144419672198) (lf 117658213859356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 1130507969201946632) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 8191327239711350259754) (lf 136904298930391) (lf 136904298930391)) (lf 3309873)) (node (node (lf 18143888187405) (lf 963870387895713844) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 137999044902938) (lf 15235326147) (lf 15235326147)) (lf 1585320401457315872) (lf 3457393)))) (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 2214846491) (lf 1035940076561465396) (lf 2214846491) (lf 2214846491)) (node (lf 15369674949) (lf 1130496976098770982) (lf 15369674949) (lf 15369674949)) (lf 15504023779)) (node (node (lf 81000834017446539126980612) (lf 7895981166252251250712) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125905692565667) (lf 1117018064128245860) (lf 125905692565667) (lf 125905692565667)) (node (lf 130305886871693) (lf 5682272789415183171592) (lf 130305886871693) (lf 130305886871693)) (lf 958549)) (node (node (lf 29139004465171) (lf 6862963500321660567580) (lf 29139004465171) (lf 29139004465171)) (node (lf 1062944631225090188) (lf 8412724221582542372950) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 7969714097152671875092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244301)) (node (node (lf 48930482233353) (lf 9150395803058917769260) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834534455804051498) (lf 1130525561656688652) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1558295504352788506) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 1026904286984699928) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966579355) (lf 8412697181293080428596) (lf 14966579355) (lf 14966579355)) (node (lf 14430101703) (lf 138000118644778) (lf 14430101703) (lf 14430101703)) (lf 1099008066820260036)) (node (node (lf 1215988393138274310) (lf 98966247473176) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 15503515811) (lf 1035951072080560186) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 8191102041038283653128) (lf 14966972619) (lf 14966972619)) (lf 1117028512710705334)) (node (node (lf 117108525703317) (lf 8412526031313100505116) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686289) (lf 15436824666) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 7674728322658879438870) (lf 122609976631447) (lf 122609976631447)) (lf 3293463)) (node (node (lf 1269787) (lf 1035940076024594476) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 1103503964429336596) (lf 4094009373) (lf 4094009373)) (lf 15101305037) (lf 3375445))) (node (node (node (lf 13221601413) (lf 136351656763512) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 1026922981836488762) (lf 88521223381137) (lf 88521223381137)) (node (lf 972891882010476680) (lf 1130512371275055172) (lf 972891882010476680) (lf 972891882010476680)) (lf 15906480301)) (node (node (lf 5435957261) (lf 8265060162915189489688) (lf 5435957261) (lf 5435957261)) (node (lf 1400875) (lf 8412724216084984234060) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 6493920523659648335884) (lf 5839167571) (lf 5839167571)) (lf 2105565)) (node (node (lf 84023517438318590189256710) (lf 9150422815860589019164) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 137999716098084) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 765702103586127908) (lf 66526426882073) (lf 66526426882073)) (lf 3309863)) (node (node (lf 120407194820755) (lf 1035951071141036076) (lf 120407194820755) (lf 120407194820755)) (node (lf 17181425824) (lf 1130491477735243802) (lf 17181425824) (lf 17181425824)) (lf 123710025162911) (lf 3375457))) (node (node (node (lf 1188963496369373188) (lf 6641530511643681980440) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11208532131) (lf 981902378725490774) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1130525566756962392) (lf 113263389532354) (lf 113263389532354)) (lf 2007267)) (node (node (lf 14027202705) (lf 8265123213309972791320) (lf 14027202705) (lf 14027202705)) (node (lf 33538124898341) (lf 119860995244116) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 8191093036038052151308) (lf 46734814781461) (lf 46734814781461)) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 1035953269090582556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 1130525561388253192) (lf 135802505322663) (lf 135802505322663)) (node (lf 136903762043033) (lf 8191327243009885143088) (lf 136903762043033) (lf 136903762043033)) (lf 3522869)) (node (node (lf 10478020867438799962124) (lf 126456052482100) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14161633475) (lf 1130500274231050272) (lf 14161633475) (lf 14161633475)) (lf 123710025179345) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 2080595991) (lf 8265096207105371308084) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 1130514568285077542) (lf 117111747289221) (lf 117111747289221)) (lf 15504007331)) (node (node (lf 112711552868493) (lf 1035922482496110616) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369347237) (lf 7896125300132025040954) (lf 15369347237) (lf 15369347237)) (node (lf 130306155323533) (lf 7674521149379438624776) (lf 130306155323533) (lf 130306155323533)) (lf 2007253)) (node (node (lf 46732801155093) (lf 8264916049926136627228) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 1035953272982896726) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 792714905257377812) (lf 48934106488855) (lf 48934106488855)) (lf 3211535)) (node (node (lf 84122774184073) (lf 981884785868357676) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276715) (lf 1130493676355878932) (lf 105015911276715) (lf 105015911276715)) (lf 122610245001371) (lf 3293511))) (node (node (node (lf 2483101701) (lf 10469212167) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627843104918) (lf 1035951071677906996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489704943750) (lf 1130514568956166192) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1099008066820014244)) (node (node (lf 1695889) (lf 963870386016665624) (lf 1695889) (lf 1695889)) (node (lf 127005875298467) (lf 15436562490) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448785) (lf 891787499989942280) (lf 5436448785) (lf 5436448785)) (lf 13872496543863466164312)) (node (node (lf 99516339626117) (lf 837769596718497820) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959840803) (lf 125359358771296) (lf 3959840803) (lf 3959840803)) (node (lf 9076798002144061571270) (lf 972859989864153110) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3293467)) (node (node (lf 50031738724379) (lf 8265096202707324796972) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325111) (lf 1130491477466808342) (lf 12819325111) (lf 12819325111)) (lf 14832738461) (lf 3490133))) (node (node (node (lf 73735) (lf 14228185172) (lf 73735) (lf 73735)) (node (lf 15100813469) (lf 963882482657837132) (lf 15100813469) (lf 15100813469)) (node (lf 118761216049288) (lf 138001863475268) (lf 118761216049288) (lf 118761216049288)) (lf 663601)) (node (node (lf 3288604689) (lf 7896161310237346398232) (lf 3288604689) (lf 3288604689)) (node (lf 1342104577679573002) (lf 125358016593996) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 6107586579) (lf 7453151215494289850380) (lf 6107586579) (lf 6107586579)) (lf 1153058959936815324)) (node (node (lf 100615582834835) (lf 8265096193911231774748) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074901) (lf 1130484879457419272) (lf 4094074901) (lf 4094074901)) (node (lf 66526963769369) (lf 972867686445547556) (lf 66526963769369) (lf 66526963769369)) (lf 3244331)) (node (node (lf 981886983952629915) (lf 125355869110316) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4765294659) (lf 1130500273828397082) (lf 4765294659) (lf 4765294659)) (lf 8265145767599913156766) (lf 3514795))) (node (node (node (lf 10268844169) (lf 7822122132363240767512) (lf 10268844169) (lf 10268844169)) (node (lf 11476983971) (lf 14362787926) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 5460866824533992112136) (lf 1679437) (lf 1679437)) (lf 2023651)) (node (node (lf 1812127763) (lf 8412724187497681911832) (lf 1812127763) (lf 1812127763)) (node (lf 11068316684945203691532) (lf 123159530176596) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308434414017740820) (lf 7674638245168773726220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3318163)) (node (node (lf 1677910037) (lf 1117019161895043100) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974220161190) (lf 1130485979237498892) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368537) (lf 972881980096708670) (lf 14564368537) (lf 14564368537)) (lf 3277113)) (node (node (lf 88521223397517) (lf 7822257255745224917044) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1130514567882424352) (lf 55531042086981) (lf 55531042086981)) (lf 123709890896033) (lf 3408249)))) (node (node (node (node (lf 1335429) (lf 774702701744422919) (lf 1335429) (lf 1335429)) (node (lf 6375596055) (lf 9150539922645040398388) (lf 6375596055) (lf 6375596055)) (node (lf 1630279) (lf 137999850209318) (lf 1630279) (lf 1630279)) (lf 55531981545509)) (node (node (lf 112711552966797) (lf 6862999526919656341528) (lf 112711552966797) (lf 112711552966797)) (node (lf 125905692565637) (lf 1035944475010695226) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 6272586614173472079880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147479)) (node (node (lf 86321931657363) (lf 9150359765465805717532) (lf 86321931657363) (lf 86321931657363)) (node (lf 855780697969082534) (lf 1117019165787357270) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 119311441748167) (lf 7969687076654419230742) (lf 119311441748167) (lf 119311441748167)) (lf 3326223)) (node (node (lf 88520954912905) (lf 1116992774689718316) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078618) (lf 1103486372243030036) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9224371956933029609626) (lf 3293515))) (node (node (node (lf 2483200005) (lf 837768490630152203) (lf 2483200005) (lf 2483200005)) (node (lf 53328528744465) (lf 9150611980239078457396) (lf 53328528744465) (lf 53328528744465)) (node (lf 14564335815) (lf 138000521297968) (lf 14564335815) (lf 14564335815)) (lf 135255434215590)) (node (node (lf 1433759) (lf 12215058456) (lf 1433759) (lf 1433759)) (node (lf 11879637129) (lf 8412670172889455689804) (lf 11879637129) (lf 11879637129)) (node (lf 123709085573325) (lf 972852293282758664) (lf 123709085573325) (lf 123709085573325)) (lf 2056411)) (node (node (lf 6641530511650192507012) (lf 1026920781068402716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170915) (lf 136354475212896) (lf 12148170915) (lf 12148170915)) (node (lf 9076798002144061472918) (lf 8191120065332397817882) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 8043744281021662281772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819292319) (lf 1130500273559961622) (lf 12819292319) (lf 12819292319)) (lf 6510338135) (lf 3490135))) (node (node (node (lf 1122439) (lf 1117012563415990362) (lf 1122439) (lf 1122439)) (node (lf 15100813457) (lf 13691699276) (lf 15100813457) (lf 15100813457)) (node (lf 1486229663507824650) (lf 1130525565549002822) (lf 1486229663507824650) (lf 1486229663507824650)) (lf 974947)) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (node (lf 837765199746654370) (lf 136353133035596) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14295916691) (lf 666609717644263436) (lf 14295916691) (lf 14295916691)) (lf 210014640521278)) (node (node (lf 118209782161559) (lf 9150539909450900865052) (lf 118209782161559) (lf 118209782161559)) (node (lf 134152566751396) (lf 1130493675550572552) (lf 134152566751396) (lf 134152566751396)) (node (lf 14564384981) (lf 792726999885283370) (lf 14564384981) (lf 14564384981)) (lf 3522861)) (node (node (lf 18143888236565) (lf 136350985551916) (lf 18143888236565) (lf 18143888236565)) (node (lf 6644392003) (lf 1130514567479771162) (lf 6644392003) (lf 6644392003)) (lf 1004422578034032798) (lf 3457381))) (node (node (node (lf 221195) (lf 1035913686402957336) (lf 221195) (lf 221195)) (node (lf 15235113123) (lf 14631223386) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 630578721601978376) (lf 44535388872717) (lf 44535388872717)) (lf 2056403)) (node (node (lf 14161191059) (lf 1035953268822147096) (lf 14161191059) (lf 14161191059)) (node (lf 95119232770189) (lf 9150611997831264501844) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 8191327223218675843084) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 1677910025) (lf 7527082324569524437036) (lf 1677910025) (lf 1677910025)) (node (lf 9076653868811560468630) (lf 1130494775330652172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 972891875701358672) (lf 16711884953) (lf 16711884953)) (lf 3522875)) (node (node (lf 121506840682645) (lf 8412553066105004310580) (lf 121506840682645) (lf 121506840682645)) (node (lf 14295802051) (lf 137999447556128) (lf 14295802051) (lf 14295802051)) (lf 8302034753247350751392) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 990878240020267148) (lf 7896125296833490157620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295867589) (lf 1130512369127571492) (lf 14295867589) (lf 14295867589)) (lf 1859683)) (node (node (lf 42334217805837) (lf 6862963498122637312024) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185315) (lf 1117015865104990304) (lf 11611185315) (lf 11611185315)) (node (lf 114912724082885) (lf 7674512142180183867400) (lf 114912724082885) (lf 114912724082885)) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 136349643374616) (lf 14161240211) (lf 14161240211)) (node (lf 792728653582860428) (lf 1035947775424675926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 7969669061156398088212) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326217)) (node (node (lf 1677893641) (lf 8412526040109193527340) (lf 1677893641) (lf 1677893641)) (node (lf 33539064422427) (lf 1130512367516958732) (lf 33539064422427) (lf 33539064422427)) (lf 1558297154224275530) (lf 3350935))) (node (node (node (lf 1335443) (lf 954846689523597319) (lf 1335443) (lf 1335443)) (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (node (lf 13893165251) (lf 1130517867088445482) (lf 13893165251) (lf 13893165251)) (lf 13134604255219358924836)) (node (node (lf 918828892453707908) (lf 8264952076524132401176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 19730325510) (lf 9150548933142830039098) (lf 19730325510) (lf 19730325510)) (node (lf 14027448519) (lf 8191075019440519381000) (lf 14027448519) (lf 14027448519)) (lf 16577781975)) (node (node (lf 117110136283283) (lf 7896017197248293535772) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 1035953273251332186) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 8191120063133374562326) (lf 135804250415303) (lf 135804250415303)) (lf 3211543)) (node (node (lf 972861642219094152) (lf 1035930180419797036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 1103496267847827476) (lf 4094124061) (lf 4094124061)) (lf 14832853197) (lf 3178833))) (node (node (node (lf 13221568645) (lf 12080021515) (lf 13221568645) (lf 13221568645)) (node (lf 10805829789) (lf 963872587053187130) (lf 10805829789) (lf 10805829789)) (node (lf 14564237449) (lf 1130522266477199422) (lf 14564237449) (lf 14564237449)) (lf 8121032805)) (node (node (lf 1140957193) (lf 9150422813661565763608) (lf 1140957193) (lf 1140957193)) (node (lf 11141415048) (lf 1035945575730298956) (lf 11141415048) (lf 11141415048)) (node (lf 15101206673) (lf 6051198665889813790732) (lf 15101206673) (lf 15101206673)) (lf 2056413)) (node (node (lf 7822230220957885309060) (lf 8412553052910864777244) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550824099) (lf 137998105485324) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 999883786651680794) (lf 48934106603545) (lf 48934106603545)) (lf 3211559)) (node (node (lf 102814874558611) (lf 8265123224305089069100) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248428193) (lf 1130517865746268182) (lf 17248428193) (lf 17248428193)) (lf 123710025195727) (lf 3440987))) (node (node (node (lf 9739988966106397196292) (lf 16644104312) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2886000675) (lf 126458065764436) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1130522267685158992) (lf 120410282221763) (lf 120410282221763)) (lf 13651122103079349665842)) (node (node (lf 14026940553) (lf 1035945572240637976) (lf 14026940553) (lf 14026940553)) (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (node (lf 14698569875) (lf 8191048000041778364428) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 119857237147676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642841239) (lf 1130514566271811592) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509721) (lf 972870984980430890) (lf 123709622509721) (lf 123709622509721)) (lf 3375413)) (node (node (lf 33537319477269) (lf 981884786405228596) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 1130493677161185312) (lf 13624729795) (lf 13624729795)) (lf 1585320401457250336) (lf 3482023)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 2214846487) (lf 112162266251316) (lf 2214846487) (lf 2214846487)) (node (lf 14295801989) (lf 1130500274633703462) (lf 14295801989) (lf 14295801989)) (lf 15369789635)) (node (node (lf 81000834017453136398098442) (lf 8043555118842196099096) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 125906229436579) (lf 1884342) (lf 125906229436579) (lf 125906229436579)) (node (lf 121510062301381) (lf 5903633718300100444168) (lf 121510062301381) (lf 121510062301381)) (lf 958517)) (node (node (lf 46732801122323) (lf 7822194192156302082076) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062946280693858444) (lf 1035951073959608406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 738671709728833556) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 5972959257) (lf 837769597792239660) (lf 5972959257) (lf 5972959257)) (node (lf 11584834534455804051482) (lf 1130485979774369812) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 122610379350171) (lf 3211591))) (node (node (node (lf 1089541) (lf 1026904284635267083) (lf 1089541) (lf 1089541)) (node (lf 12819095703) (lf 119858847760436) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 1130507971886301232) (lf 15503843527) (lf 15503843527)) (lf 1099008066820260004)) (node (node (lf 1187975) (lf 9150395792063801491480) (lf 1187975) (lf 1187975)) (node (lf 12282355879) (lf 1035953271103848506) (lf 12282355879) (lf 12282355879)) (node (lf 14966972615) (lf 7453367386077380771848) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 99516071190661) (lf 1035926880811122716) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450129) (lf 1117019166055792730) (lf 1450129) (lf 1450129)) (node (lf 135804653068487) (lf 7674755344256643710998) (lf 135804653068487) (lf 135804653068487)) (lf 3195163)) (node (node (lf 32437673631771) (lf 112161729380396) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 1130525562193559572) (lf 1564735) (lf 1564735)) (lf 15101304989) (lf 3391829))) (node (node (node (lf 11074183301) (lf 12482723847) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 12483739706) (lf 10805813401) (lf 10805813401)) (node (lf 114362498449544) (lf 1130517868833275972) (lf 114362498449544) (lf 114362498449544)) (lf 130307430383788)) (node (node (lf 2214731785) (lf 8412634115505134338072) (lf 2214731785) (lf 2214731785)) (node (lf 10994520700901422022666) (lf 1035951073288519756) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (lf 2007277)) (node (node (lf 10256777027746147745798) (lf 8412634117704157593628) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3557187621) (lf 138001460928574) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769429) (lf 792723701350400036) (lf 66526963769429) (lf 66526963769429)) (lf 3326247)) (node (node (lf 120409073868947) (lf 123156845821996) (lf 120409073868947) (lf 120409073868947)) (node (lf 140750240481440) (lf 1130493676758532122) (lf 140750240481440) (lf 140750240481440)) (lf 122610245099727) (lf 3408225))) (node (node (node (lf 1188963496839159814) (lf 819740904289173528) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11476967587) (lf 1008923976489762902) (lf 11476967587) (lf 11476967587)) (node (lf 119860593524939) (lf 134704670769240) (lf 119860593524939) (lf 119860593524939)) (lf 2007251)) (node (node (lf 1204243) (lf 8412697165899917639704) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 9150566961834990714964) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 738667311682322444) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 1253401) (lf 125354795368476) (lf 1253401) (lf 1253401)) (node (lf 135802505322647) (lf 137997836943368) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 972874283515314224) (lf 15101272277) (lf 15101272277)) (lf 3178809)) (node (node (lf 10478020865789331144716) (lf 12215287860) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15235375299) (lf 1130507970812559392) (lf 15235375299) (lf 15235375299)) (lf 123710025179297) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 4228112411) (lf 8412670159695316156468) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 1130517866820010022) (lf 125907840311429) (lf 125907840311429)) (lf 1035953273856082082)) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148056197) (lf 112162668904506) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 7969669054559328321544) (lf 130305886822541) (lf 130305886822541)) (lf 2007221)) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 8191327227616722354196) (lf 52232641372183) (lf 52232641372183)) (lf 3244303)) (node (node (lf 119307280507029) (lf 1008906383632629804) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015911276699) (lf 1130494775867523092) (lf 105015911276699) (lf 105015911276699)) (lf 120410684874907) (lf 3342663))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (node (lf 1318945) (lf 123157382692916) (lf 1318945) (lf 1318945)) (node (lf 14027382981) (lf 1130517867491098672) (lf 14027382981) (lf 14027382981)) (lf 127008828350631)) (node (node (lf 1302663) (lf 1008906382290452504) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 1117019163908309050) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223377) (lf 7674755336560062316552) (lf 6510223377) (lf 6510223377)) (lf 1153058410315284696)) (node (node (lf 117108525670533) (lf 954863187030343708) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840787) (lf 9150612004428334268512) (lf 3959840787) (lf 3959840787)) (node (lf 8191327264458147414166) (lf 999881587628425238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490077)) (node (node (lf 50031738740763) (lf 1035944474071171116) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 1130493676490096662) (lf 12819325103) (lf 12819325103)) (lf 1826911) (lf 3359063))) (node (node (node (lf 188423) (lf 126458468032602) (lf 188423) (lf 188423)) (node (lf 10805780625) (lf 1008918478931624012) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 1130514570432561222) (lf 1663051) (lf 1663051)) (lf 7047094321)) (node (node (lf 5436088337) (lf 8265096191712208519192) (lf 5436088337) (lf 5436088337)) (node (lf 102816082665643) (lf 9150611993433217990732) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430150867) (lf 7674512144379207122956) (lf 14430150867) (lf 14430150867)) (lf 974943)) (node (node (lf 118207768879251) (lf 8412670146501176623132) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 1130485978969063432) (lf 3557072917) (lf 3557072917)) (node (lf 12691792317210438565912) (lf 8191147093527231856678) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3309867)) (node (node (lf 981886983818403986) (lf 9150611975841031946284) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5033730115) (lf 1130507970409906202) (lf 5033730115) (lf 5033730115)) (lf 1008928926708973726) (lf 3375461))) (node (node (node (lf 1187977) (lf 7895909108658213191704) (lf 1187977) (lf 1187977)) (node (lf 12013854883) (lf 1117010367546851414) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 7231754255613330292744) (lf 44535388921925) (lf 44535388921925)) (lf 2023635)) (node (node (lf 10134659219) (lf 1035951069798858776) (lf 10134659219) (lf 10134659219)) (node (lf 11068316686594672459788) (lf 9150593983432754987092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308436063486509076) (lf 792710507210866700) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3350935)) (node (node (lf 18143619768329) (lf 136349911810076) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 1130488178260787212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762026649) (lf 8191291225207982391364) (lf 136903762026649) (lf 136903762026649)) (lf 3309881)) (node (node (lf 86322065875085) (lf 7896044232040197341236) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042021381) (lf 1130517866417356832) (lf 55531042021381) (lf 55531042021381)) (lf 123709622460577) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 774702701744422923) (lf 1597573) (lf 1597573)) (node (lf 6375858207) (lf 8043744285419708792884) (lf 6375858207) (lf 6375858207)) (node (lf 1468220762288046086) (lf 1130500274902138922) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 57731139018789)) (node (node (lf 774704907479523460) (lf 7527082313574408159256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125906229436549) (lf 9150539925943575281722) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132620) (lf 7305604282303086018568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 974935)) (node (node (lf 99516071190675) (lf 819754098697338908) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 136353804124246) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 8191048005539336503318) (lf 119311441748119) (lf 119311441748119)) (lf 3178773)) (node (node (lf 119307817394325) (lf 7822257251347178405932) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998013082) (lf 1130507970007253012) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 9224362949183415074970) (lf 3342667))) (node (node (node (lf 4630683653) (lf 963869282075574279) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 15436513332) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027382921) (lf 1130511271360757822) (lf 14027382921) (lf 14027382921)) (lf 127008761233574)) (node (node (lf 1695903) (lf 1116992773347541016) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 1035944476218654796) (lf 11879620745) (lf 11879620745)) (node (lf 15101206735) (lf 999873891047030792) (lf 15101206735) (lf 15101206735)) (lf 2056379)) (node (node (lf 7822122132367603810436) (lf 126456052285468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170899) (lf 15436906596) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 8191210137324945391642) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244321)) (node (node (lf 85232590957989897477251082) (lf 8265105209906579554348) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 860289795624386718) (lf 1130507970141470742) (lf 860289795624386718) (lf 860289795624386718)) (lf 6510338079) (lf 3227993))) (node (node (node (lf 1237127) (lf 1117018059967332359) (lf 1237127) (lf 1237127)) (node (lf 8264866511433774596240) (lf 1117004869988712524) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1486237360156401674) (lf 138001997692998) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 974931)) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 95669055742114) (lf 8043744303011894837332) (lf 95669055742114) (lf 95669055742114)) (node (lf 14698602707) (lf 7231799293808627335180) (lf 14698602707) (lf 14698602707)) (lf 17249018081)) (node (node (lf 100615985488019) (lf 8265105201110486532124) (lf 100615985488019) (lf 100615985488019)) (node (lf 134152566751380) (lf 1130494775062216712) (lf 134152566751380) (lf 134152566751380)) (node (lf 136903762043093) (lf 7969849217236121141290) (lf 136903762043093) (lf 136903762043093)) (lf 3178801)) (node (node (lf 18143888236557) (lf 837769598329110580) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 1130517866014703642) (lf 13356277955) (lf 13356277955)) (lf 1843297) (lf 3506533))) (node (node (node (lf 352267) (lf 85772107743256) (lf 352267) (lf 352267)) (node (lf 8338730055520019054755) (lf 1117012566570106970) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 5534689829625983565832) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2056371)) (node (node (lf 10403111059) (lf 125354526933016) (lf 10403111059) (lf 10403111059)) (node (lf 130303739125925) (lf 15436775508) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237781) (lf 972854492306014220) (lf 121510599237781) (lf 121510599237781)) (lf 3211529)) (node (node (lf 48929945346057) (lf 7822230229749414133804) (lf 48929945346057) (lf 48929945346057)) (node (lf 8120606745) (lf 1130496974353940492) (lf 8120606745) (lf 8120606745)) (node (lf 9150593986187843240088) (lf 999917871512141912) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3162431)) (node (node (lf 121506840682637) (lf 1035930180956667956) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369543875) (lf 1130494776941264932) (lf 15369543875) (lf 15369543875)) (lf 9445746397716005191840) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3441021) (lf 548869) (lf 548869)) (node (lf 990879889489035404) (lf 8265060178308352278580) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369609413) (lf 1130514568150859812) (lf 15369609413) (lf 15369609413)) (lf 6778806339)) (node (node (lf 80999653353768227677749252) (lf 7527046284777389129752) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056227) (lf 126459139506276) (lf 12148056227) (lf 12148056227)) (node (lf 114912724082829) (lf 7969660047360073564168) (lf 114912724082829) (lf 114912724082829)) (lf 991349)) (node (node (lf 7748434236364146507923) (lf 6641602571436743295004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062946280693907620) (lf 119861129461846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 675621314945531924) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178765)) (node (node (lf 5972893717) (lf 1035926881884864556) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 1130514566540247052) (lf 34638576050203) (lf 34638576050203)) (lf 1558297154224275482) (lf 3547567))) (node (node (node (lf 1597587) (lf 954846689523597323) (lf 1597587) (lf 1597587)) (node (lf 10671579287) (lf 9150548929844295155764) (lf 10671579287) (lf 10671579287)) (node (lf 14430036163) (lf 1130522265135022122) (lf 14430036163) (lf 14430036163)) (lf 130307497681061)) (node (node (lf 139271) (lf 8412526029114077249560) (lf 139271) (lf 139271)) (node (lf 161630826807302) (lf 1035947773545627706) (lf 161630826807302) (lf 161630826807302)) (node (lf 14966989007) (lf 720650714149552136) (lf 14966989007) (lf 14966989007)) (lf 16577781943)) (node (node (lf 86321931657349) (lf 8043591149838238384156) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450159) (lf 125358956118106) (lf 1450159) (lf 1450159)) (node (lf 135804250415255) (lf 8191210135125922136086) (lf 135804250415255) (lf 135804250415255)) (lf 3227927)) (node (node (lf 972865490711134344) (lf 102266124582956) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 1130517865612050452) (lf 4094074925) (lf 4094074925)) (lf 14832853149) (lf 3211601))) (node (node (node (lf 10000375941) (lf 125356540198919) (lf 10000375941) (lf 10000375941)) (node (lf 10805829785) (lf 981886985562701882) (lf 10805829785) (lf 10805829785)) (node (lf 14564335753) (lf 1130525565012131902) (lf 14564335753) (lf 14564335753)) (lf 15906676941)) (node (node (lf 2214731789) (lf 7822338305145354944536) (lf 2214731789) (lf 2214731789)) (node (lf 11812520072) (lf 117661435084876) (lf 11812520072) (lf 11812520072)) (node (lf 1008921229322190992) (lf 6124985642184786214924) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105589)) (node (node (lf 1237015) (lf 1035930179346055196) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 137998776573974) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769431) (lf 972865487422292000) (lf 66526963769431) (lf 66526963769431)) (lf 3227943)) (node (node (lf 120407060603027) (lf 119858310889516) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752126112) (lf 1130522263792844822) (lf 12752126112) (lf 12752126112)) (lf 123710025195679) (lf 3490139))) (node (node (node (lf 9739988966106397196292) (lf 16643981323) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422904355) (lf 14228570196) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 1130525566220091472) (lf 120410416439491) (lf 120410416439491)) (lf 2023669)) (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (node (lf 26941055131685) (lf 9150548947436481200212) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 7969714092754625363980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195139)) (node (node (lf 7896026202252887867526) (lf 8412724189696705167388) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 100617327796375) (lf 1130517864806744072) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 7969849220534656024624) (lf 16711885015) (lf 16711885015)) (lf 3391797)) (node (node (lf 33537319477261) (lf 1008906384169500724) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161600707) (lf 1130494776672829472) (lf 14161600707) (lf 14161600707)) (lf 1585320401054597152) (lf 3506545)))) (node (node (node (node (lf 548875) (lf 3359103) (lf 548875) (lf 548875)) (node (lf 4228128799) (lf 7896161325630509187124) (lf 4228128799) (lf 4228128799)) (node (lf 15369543813) (lf 1130507971215212582) (lf 15369543813) (lf 15369543813)) (lf 15369789603)) (node (node (lf 95118293082253) (lf 8264916047727113371672) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148121765) (lf 136354878374008) (lf 12148121765) (lf 12148121765)) (node (lf 130306155323589) (lf 6124994647185017716744) (lf 130306155323589) (lf 130306155323589)) (lf 2040053)) (node (node (lf 29139004497941) (lf 7895981168451274506268) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 123159664394326) (lf 11879702699) (lf 11879702699)) (node (lf 52232775721031) (lf 747678908983590932) (lf 52232775721031) (lf 52232775721031)) (lf 3293453)) (node (node (lf 5972893705) (lf 954863188104085548) (lf 5972893705) (lf 5972893705)) (node (lf 11584834534455803985946) (lf 1130488178797658132) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 122610245066955) (lf 3227975))) (node (node (node (lf 872488965) (lf 126454038847512) (lf 872488965) (lf 872488965)) (node (lf 14966579351) (lf 9150566944242804670516) (lf 14966579351) (lf 14966579351)) (node (lf 15503909063) (lf 1130511270421233712) (lf 15503909063) (lf 15503909063)) (lf 1099004218327990436)) (node (node (lf 1302673) (lf 918834389742878744) (lf 1302673) (lf 1302673)) (node (lf 15503581351) (lf 125356808634426) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 7674728314962298044424) (lf 1712209) (lf 1712209)) (lf 8121147481)) (node (node (lf 117108257235077) (lf 98966515908636) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 136354072559706) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 8191291199919214952470) (lf 122609976533143) (lf 122609976533143)) (lf 3244315)) (node (node (lf 32437539397651) (lf 7896161321232462676012) (lf 32437539397651) (lf 32437539397651)) (node (lf 4228341791) (lf 134700107366420) (lf 4228341791) (lf 4228341791)) (lf 14832804045) (lf 3424597))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (node (lf 10805813393) (lf 1116994974384062522) (lf 10805813393) (lf 10805813393)) (node (lf 118760544960648) (lf 1130522266879852612) (lf 118760544960648) (lf 118760544960648)) (lf 860241)) (node (node (lf 3288473609) (lf 1035940074682417176) (lf 3288473609) (lf 3288473609)) (node (lf 1342096881098178570) (lf 123158993305676) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (lf 2007261)) (node (node (lf 10256777031044749778950) (lf 112160655638556) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3557187605) (lf 138003608412254) (lf 3557187605) (lf 3557187605)) (node (lf 53332287332377) (lf 7674728330355460833316) (lf 53332287332377) (lf 53332287332377)) (lf 3162411)) (node (node (lf 837756402579759250) (lf 9150593961442522431532) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17181311136) (lf 1130494776270176282) (lf 17181311136) (lf 17181311136)) (lf 122610245099679) (lf 3440993))) (node (node (node (lf 10268778629) (lf 6862891440528599253016) (lf 10268778629) (lf 10268778629)) (node (lf 12013838499) (lf 1026938374999277654) (lf 12013838499) (lf 12013838499)) (node (lf 119860459299010) (lf 138003205652568) (lf 119860459299010) (lf 119860459299010)) (lf 2007219)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 747674510937079820) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3285391)) (node (node (lf 18143619768341) (lf 9150611967044938924060) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968320663) (lf 1103463281961631756) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493337) (lf 999895881279586352) (lf 123709622493337) (lf 123709622493337)) (lf 3211577)) (node (node (lf 10478020867438799912972) (lf 1116992775226589236) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8338874188302428700867) (lf 1130511269347491872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123710025113761) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375596059) (lf 1035944474608042036) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 1130522264866586662) (lf 125908377182341) (lf 125908377182341)) (lf 1876069)) (node (node (lf 112710479093893) (lf 9150359763266782461976) (lf 112710479093893) (lf 112710479093893)) (node (lf 15369412773) (lf 7896161328929044070458) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898132676) (lf 8191029983444245594120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023543)) (node (node (lf 83417800140907063963435012) (lf 1035922482764546076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 9150611998930776129622) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151174) (lf 972858890352525332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687)) (node (node (lf 88520954929289) (lf 1026920782142144556) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911211163) (lf 1130496974890811412) (lf 105015911211163) (lf 105015911211163)) (lf 9224371956933029675210) (lf 3195211))) (node (node (node (lf 1409392645) (lf 11543830572) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793625) (lf 1035953270701195316) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564253893) (lf 1130522265537675312) (lf 14564253893) (lf 14564253893)) (lf 135805189808295)) (node (node (lf 1433735) (lf 1026920780799967256) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 136351925076026) (lf 11879637157) (lf 11879637157)) (node (lf 1513262256791060496) (lf 7969903241739952013320) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 140754200477940)) (node (node (lf 117110136348821) (lf 963870386285101084) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 15436873824) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 7969714100451206758426) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522845)) (node (node (lf 50031738707987) (lf 116559775957036) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325087) (lf 1130494776001740822) (lf 12819325087) (lf 12819325087)) (lf 53332690034775) (lf 3408215))) (node (node (node (lf 319495) (lf 14630469639) (lf 319495) (lf 319495)) (node (lf 123705863905425) (lf 1026932877441138764) (lf 123705863905425) (lf 123705863905425)) (node (lf 50032947060803) (lf 1130517868967493702) (lf 50032947060803) (lf 50032947060803)) (lf 202317119488048)) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 102815948431523) (lf 15436709964) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 7969660049559096819724) (lf 14698586323) (lf 14698586323)) (lf 974911)) (node (node (lf 100615985504407) (lf 1035944472997429276) (lf 100615985504407) (lf 100615985504407)) (node (lf 93091568025196665124454420) (lf 1130488177992351752) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900407449987481624) (lf 8191327237512327004198) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3375405)) (node (node (lf 981886983952621714) (lf 15436447788) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 5033746499) (lf 1130511268944838682) (lf 5033746499) (lf 5033746499)) (lf 1008928926708908190) (lf 3391845))) (node (node (node (lf 1253513) (lf 8264843990133075312664) (lf 1253513) (lf 1253513)) (node (lf 15235080355) (lf 1008926175513018458) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 7453115184498247565320) (lf 44535388921869) (lf 44535388921869)) (lf 2023603)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (node (lf 97318390292645) (lf 1035953272848678996) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 7969849200743446724620) (lf 119311307530437) (lf 119311307530437)) (lf 3482023)) (node (node (lf 2214797335) (lf 819754099771080748) (lf 2214797335) (lf 2214797335)) (node (lf 1107986125593821334) (lf 1130491476795719692) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711950553) (lf 972886378143219782) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 121506572230805) (lf 8043618184630142189620) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953868503918561476612) (lf 1130522264463933472) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 141302345375905) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 100065758871559) (lf 1204359) (lf 1204359)) (node (lf 10805829787) (lf 8265105214304626065460) (lf 10805829787) (lf 10805829787)) (node (lf 179225160597510) (lf 1130507971483648042) (lf 179225160597510) (lf 179225160597510)) (lf 13134604255219359170628)) (node (node (lf 918820095555379332) (lf 7822230218754297856024) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8412526040113556504708) (lf 8265105217603160948794) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 7969687068957837836296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130791)) (node (node (lf 117108257235091) (lf 6862999529118679597084) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288702993) (lf 1035951074228043866) (lf 3288702993) (lf 3288702993)) (node (lf 122610110881991) (lf 7969714098252183502870) (lf 122610110881991) (lf 122610110881991)) (lf 3195157)) (node (node (lf 720660063086346376) (lf 7896044227642150830124) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 1130511268542185492) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 9224371956382669815962) (lf 3391821))) (node (node (node (lf 9463472261) (lf 126455917895732) (lf 9463472261) (lf 9463472261)) (node (lf 87046200935750735069642768) (lf 136351522422836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564253833) (lf 1130512370872401982) (lf 14564253833) (lf 14564253833)) (lf 1108012517094375590)) (node (node (lf 1695919) (lf 8412553050711841521688) (lf 1695919) (lf 1695919)) (node (lf 96768164659336) (lf 116561923440716) (lf 96768164659336) (lf 96768164659336)) (node (lf 15101206733) (lf 5534689831825006821388) (lf 15101206733) (lf 15101206733)) (lf 25502318652)) (node (node (lf 7822230220957885309074) (lf 12215091228) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550856883) (lf 1117019166726881380) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 8191291202118238208026) (lf 1777753) (lf 1777753)) (lf 3277089)) (node (node (lf 85232590957989897410068490) (lf 1035945573582815276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819243169) (lf 1130511268676403222) (lf 12819243169) (lf 12819243169)) (lf 6376087639) (lf 3342681))) (node (node (node (lf 1368199) (lf 1117018059967332363) (lf 1368199) (lf 1368199)) (node (lf 1335331) (lf 963886880704348244) (lf 1335331) (lf 1335331)) (node (lf 1486237360089219082) (lf 1130517869235929162) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 811091)) (node (node (lf 14026940557) (lf 8043744270026546003992) (lf 14026940557) (lf 14026940557)) (node (lf 102266259734699) (lf 8265105231896812109908) (lf 102266259734699) (lf 102266259734699)) (node (lf 14430134467) (lf 7453160222693544607756) (lf 14430134467) (lf 14430134467)) (lf 2105593)) (node (node (lf 118209782145171) (lf 8412679153700431380508) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098977826827436180) (lf 1130496974085505032) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441764505) (lf 8191237167718802685994) (lf 119311441764505) (lf 119311441764505)) (lf 3211569)) (node (node (lf 33537319477275) (lf 918834391621926964) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 1130522264061280282) (lf 13624713411) (lf 13624713411)) (lf 53332689952801) (lf 3285391))) (node (node (node (lf 614411) (lf 9150287705672744402968) (lf 614411) (lf 614411)) (node (lf 1351717) (lf 1026943872557416544) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 5682263782215928414216) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795)) (node (node (lf 12013723795) (lf 9150611964845915668504) (lf 12013723795) (lf 12013723795)) (node (lf 97318390243469) (lf 1117019165653139540) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 999876090070286348) (lf 119311307415701) (lf 119311307415701)) (lf 3227913)) (node (node (lf 5972893719) (lf 7896017206044386557996) (lf 5972893719) (lf 5972893719)) (node (lf 20938391576) (lf 1130500272888872972) (lf 20938391576) (lf 20938391576)) (lf 1794139) (lf 3244351)) (node (node (lf 720662262378037388) (lf 102266661453876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289283) (lf 1130496975964553252) (lf 117111747289283) (lf 117111747289283)) (lf 9445746397716005126304) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p35285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2275dc02d1cde38c460e8b7d1d7639cc064807906321af411183bd06d22ee40048eb505de2d7c15c8bfe9d7700b47378e31183a0c6435e86bb04120ef41b48e731772086c6148da31d73194c6124eb781e61c9275ac055019e05ec05587110e2a1b9437586fb0e4e3ace032800302913ac604383211d5f1c243ff875e9d1b128c060402d8d823a340164ead9d1602aa392c72501553a3e3f787269d171c9c3f787148e4b1c5c6e38148805b0c64734802d1d16017c36086bd077a03041e783691cfe1c941728e8e9d57145458347638de61d8a747c6bb1d1e3aa47528da31d56084c3298bc49d57194c5ee4ea59d4a2f8410d8bb09d4b084c10b8bc89d1f3a3c5e98bbb01e63a942528ea7986a193c61d4ea580aa30c415c8b6102f6052439187290dca1bbc37d879100d63a86003841e9d1f2e9c00480cf057219445b64009864238a43ae800900aa1b945dc874f059d2e9e03d807d17a12d4e06b80cf16cd1c9613580490d8619f433d86790cd20284751835d020e0a7c6e084010c5500b618c8e8b00be1b0c36086bd0cfa19a41838e8f1d220ef41b4835b1cd20f3c0608e7f1d4600b4392898906aa19f433d810717322e345c7821300f601540798e2901ae033c750867b0cf22d4c5d3803f094612940508dc109220fba392cbcd1d4a1c92016c02d1d4a3a9c1738ea997a6084c5dd4ea797a2084c5dc4ea5976a084c5e6402d8d860c1c36083cf1d4619f4334835b1d4a00b45e6872580f61c92752cbd318022eec5cc80f31d413a8e0fc8e249d4301541aa81731c970dfc0a48e9b0ed900b61738bd1177201540798ea1013a00b4023803f172e392c5af4ea183f209345cb83551d3b05cc45547258d860c1c33e867b18022ed45e6805501e63a74050809d08e607e40838b931b8205cc1e884610292301c39286e91d3f1e5c22d4e9d80aa00b4023803f17262d6c725c1731c953a6e3fe87229d3307640ed809d008e2e4a729c0551ca53a5e02a8033019a3a560ba8e9380ca389e0558e270df53a461118e728e631f7c3984e8f86321b0435e82a9077a3a3611183ce9d171af413982e29d131bac3a38e2c9d0f14cc0b24e8580ae38a2741c2e506413a0610981489cff07cc72b4e7d8eba0c8273dc031030a019273cc057054139de1dc80c09ceb1ff43a14e738d820f3a738c7ff0e5939be36186bd06120c3418b8e6a9cdb0c34735c26d05c539a636080db079d399e3fe878a9ccb016410b80ab0e221c5437286eb0f4a1e3c25b85b70839398e39687ff0e2539860698e5a9cbf02ac72ece3b0e31387e3608e1e9cb708f40558e599c4e1ce272bc6bd0d76074a72ac3bd06260f3a711c67d0ce2017402f83771c45394e07980ab0e221c4c38a86e50dd21bac39c872d0e4e08fc0dd85b7029539461148e189c9f03d40b14e4d8e521f7c3a44e4b819e39260a480651c8f1c8c3fe86fa9c8b1cec721c7ff0e3d39060698e289c7f121c2364e3d8e56099471dc2a11c731bcc3a54e3786320dda71ac74b01561bcc38c4e338d7a1aec7154e318d7a38be18b82de9c5b09941504e2b81fa075a714c32101561d74713c7fd0e213896023809c9c471af405a80b70779388605787e381620ef237bc6f70fc5387e07183ce9c371b1433d86691c35387614b8dcc9c37102c2814e198d7a1aec0eb4e178cfa19c41bb4e158cf219c431d42778d2610142d7850284eb09d413b86849bcb16cc6f24e1384aa384619683ce8df31be43fd4e0f80ee0b1a706c2390bc501ce0398255034d382e0ad83769c1306cc0f44e078d321b6a3b3c8050ecd38160948e038d2a0cdc1ae4df98d7e17946fc88029c031a8c6fa4dff84de00aa6fec5e30d16132c3e787af09e137ee3d68df9900a1f323b4c69309aa157c2d8812b0a0909c635f82710ed137de35085671beb1b7c6f747ed8fda19923d7c7f70f5d37ce07483ce9be31eac3e0c8110f8137be34786b49bdb094c30147b590221ed26f5c6bd07360e741a282dc9bd31fdc3b44de7804a009c30a42518b66024412882029bcb093c04882029bc719e43358d9c9bc30c5c16d4ddf862a0b726eec5af0c8e104424b46e387ee005c3c487fd0dc5376e2f08dd98fea1fdc3e74dd78d2218ac36885029bab0e6c1cf826d1ba70c5c16e4dd18d9616a412e8223079114ee1f2853a9b9f12a41f284709b9b1a541ad4ad9832203d409d4ad195a2191456c46b98dba1ae21cfc6bd073d1df63fe877c9b9702cc05e825c9b931e446e3c7df0e51371619c835a9b8708942eb4dc1817200aa6dfc6890c4a36f635f87d904e31fdc403426f84de09c43424dbb895611c26dcc6a10ba136de2d5849c9b6b08942e94db38dbe1ae26d8c5b90bc936be0708221032e09726d6c57f1b46369a6d5c0f5027936a62d584a08bef15dc35c453b895211a229ac53b0cea14d22f9c5f70be61b4a6d3cb650b022daa6d2c22504ba1b842f486d29b3f10d429a45d587be367a2e8c5d5017a17426d1c2250bde368625385d69b3f12142518468851b0a74146802a8cdb19ec3368d9d8b661b4a6cdc5851b331afc3e08d97902220026cac27305b5364e3f987d7900a1f5a6c8c6bf0eb21f944044d8f8cf619b46c6c64b0b561b4a6c5c4bd098a03026c4c7f11b0f20444074d85820a07426c1c4d909b600aa6c0c273062a0ad26bfc5b7099e1612359c6870d65) (ReplayFast.packedGroup 6 0xf5474f4dad80ae38b2627c581179d2f662568e5c96a701f45bd8b7517163b047164b518416077405580890e221ff4383478b809602823afc03f01391bbe35e8ab2814f00b40538e6f1c621bbc3288c2a8ddf08b471980a71cde002433886790c8600b4377875f189e1e2c17489d68f172fec5bd8b8516a2314c716475f8d76034c06780c916ee2d446d1875e8ddf1bbc06b80c91711029e00486710cf2190c1168e33005a029c7548ba70f162f645a986ee97b32f644dfc4a3137d2f6635d8bd901a6033c5ac8b571b5a2caa5eccbfb0d7a1aec3798c1117b238b43a38ab316561bac0da8eba8de73b0c716874b18a61bcc5b287931cad3b0e35e86bb179e304c1eb8ab31656107c0da86f58f2a02ac37a871a98a71d0c3a586e50de61bec3c98c528f1700247548bfb005a302c6108b5f019e3ae406f8ec3017e26fc61183d7083e1e2c3c986e50de61bec3a580691d8b00141514ec3845a38cc5e88ba700ba030425382a518523b063a382171d7f1bac75dc71501553aa635e831705be0bec15f4ea181561c4438a86e50dd61bec3c78c539d4201a2053c009045a38cc01680a7189e314a753c0ab083e1c5462ec7ef0f1d314e01680090d7a19447548c2a989f1bbc221865117f631746298c1b07a638b420f8c4d8e961f243c946ef80fa2fec3778c4d1c5a1d1c37587150ca62f746338217015531363298c1497f7015c02c8c108ddf194c35d8c4e814f036400486710cf2190c116802d0d76029c06980d70dde31345fd8c4f982a315c716874b0de61e4c20f842107ae143462f84ab0bb52fee35d8da30ca22fea626c22d00ba1aec62684a71b46030418b8be8989b08b402e8c25182a315c18b80c109560a9462f874b07ae1bcc3c9841e8ddf035c05386bd0ebe31343778c4f184a305418b8c718546319612f82e2989f01dc01f822d00ba1b0c33e867b0cf219c43348443088e18ac2998165004a03d415282c106ba302c17d829e989b1af47548c288ebf1d7c617c65118e11d7e06b80a70d8219ec33886690dde38b460a8c11088e306c35b8c170a661ac42878b1a8ddf035c053874b0de61e4c377865118b91bbe20f842107a6143c3778443088e313a377cc4d088a3192016c009181a015c3af86ef045a38cc75d8bd3183a0994163802d18720a8c3a586f30f263a9c618841f08420f4c2878c2f088a30da753c6bb0cf219c46e78c331d2318ec634c581165500b6116802d0f261bcc3a58c68805b015c01684ad095630c46198e5787ae107a71fc3d7084526fe35d8e3e8ddf26fc054875f0012303402b8bbb1d223aec60e82651cae2d840668beb1cfe2f4c15080f30e921bbc394817b0291395e0048c0d0ebe3a4475d8c1d04ca2eec4df80a900ae1af435d867d0ce20ddc73983bd1cfe0a8405f8bd30e9203cc3778729029205440bf850d186e176c21f8c390a2a30c270ac3d70a2a108a4dfc009181a015c4df820904522f4c03d8e14937f1d7c0048c0d1d4e3aec60e8ebf017e3b044df8e569d83099402b8ec10545397635d8e5c9d8338cc5e980570e8e1d2c37586f30e2a1e4c0558217005a30e275fc009181a1d7c75d8c1d04ca3a9c02b86bd0d7619f433c8671077a388c734837705420304719874717a61bac38a80ab042e30e42568643156606d45954ebb8d7a3aa618b82df05f60b02753c6bd00f601f45e98c1d1cef386418b802505c5395e02b8e1581561c54375874718d3015c35e82a11c5a097c60e8c3b862e0b8a4dfce771d5239fc5f5475f8012303402b86bd0d7639bc5bf8e3100f230744df8c3b1c2a31a405583bd017e39dc5f5875f17763aa410d8e571872094c2eb475f84ca015c35d8e3317a6085c61c82a31b461d7c61a4e77841608345e98e331775397629785da9c2b099402b8e5c98772dfc00486c10ce219a406580c5186a2d8470a86b71876111c61b86b1168526fe0048c0d1cde38c460e826516fe015c15087470dd61c544df8c6980f2082411180ab018e2faa4dfc9bf186a30347378e31183a099402b82a10e8e1bac38a87450dd21e5c5bf80790cfa19c463480ab018e2fac1bb8e3317a601745bf80790d76368c0748c391cee128c2528c331862385e1eb858108bd31a635d8e171c662f4c10b820b1872368c5f549bf981a39bc7188c1d04ca015c15087470dd61c545bf8079019602ac1048e171c662f4c10b8c390ebf015c03c87470dd61c5406580ab04121d2c37987930e8a1ba43cb802d095612b46198c3108ee0f5c22d402d80ae1aec2ed850d0a5e108461840098d8a1b0c36086bd0d760c640168ebb001208241de8369079e1d7c5bf8bbb1d52086c72b81f1187209341298b991b46175c0b98c35095630cc24e847711a11d7e36083cf041202a403e86bb137e0ba4190875d0ebe1b94374874f0e1231a46d18ea51cae07640438005059d31a6329865118d126fe36083cf0d762dcc10d8b8b1b46194c5c440099d7601f40168e6f1c620c6402f86bd1ce6088c1de8369056226fc0048b731d4e0b9c5bc82b91d6a2d42753cb730d7619ec33886531712368c0748b8b018212945c2853d0a2a27024dfc6bb16fe26fc6d18ea6937f2eec03e8ebd137e2d8275ec055005e03140bd8e92937f30e45dd86c30cf619e43388669057230043168c3b05da274c30e8c2f087230c429e8515137d002603e82e90192)) (q (ReplayFast.packedGroup 6 0x5361408aae81af00b43d4403b8cfa19c401d877710221d5c3b280d7029a1c7c3cd8377005a1aec35e822903a607643cd82b11dce3b8c38f86c50cd219e436183bf056e0aec103862d01023a74178828116790bc6198868d07462ed4178835717ca2d6c02a820d00fa05cc0668e5a829b00ec3bb881110020e8c0a643338d3a16ec36d414d96921afa06bc0d717aa1c7c5de805505ca0ccc60f8b75181e38b43a587c90e561aec33e867106f629ec0a68e19041208ac10f8c4717da16fc0bb814e829b035c5ea871f177a01541728333183e2dd46078e2d0e961f24395803b0ef61e1c40c80ed01ee2e740b98149029a086c34e86da96eb1c7c33e86710d820dd41e486690cfa19e436182b718060d6c31689ed05022a22199c6bd06651e6e35e8ef1072308a41de438f861e0f22199c2e105be009405d8e1881af0e3c1d682e50d7619f433886c10d7a035c38f837507960f2410f832703ae074c16f80f7049a2ee47608b9681af0b9435e8bd101ae097c170403b874600ec1d6838f07220ccc19880d70e3e19a435d867d0ce21b0435e837513da0f2c1ae821f0e3b03dc0eb40d785ca1aec35e8bd105c20b7c00d802904da09cc05880bf061e11c45e68bcf17a62f6c1778057054201fc5ba874b01421f2423987190f36116c1ea8bd709222f7406b83af01550e3e1d6838f075e1c725c7c03500d11c7637e86690cfa19c4360871d0f520af415b8b5706e62f3c35b8be300a638b454883cb0e960df435887c911762f7c3958199033a3b6c5d847a98d820f2238ec6c1079219a433e86710d820adc1b986b717c627b454882970c8a2a2237ec2e50cd219f43388bcd05da2dd41ad871d06e60ac451e82e50d821bf238ec6c113da1bf61e583551d462e3a1c7c3ad0e3e19a435d867d0ce21b0435e83750796087c35b81d703a62a4407b824d06ba0cd645d837d13d900ee1d1838d071e0cd4198803a846f3a8c1e7403b85ca1bf401d8e9d16ae1c7411b8b7505da0ba45e682bd17a51c7670f82e50f520efc5e982e916ea1c743af47a99c3e1b14334867d0f5208041ae875f1dbe24ba3d4c7a9041208b45d880551c951ea677886690cfa19c436086bd077a0f3c15d82bd06ee0d6c0c988aa8e3b19a433e8ea306ba09344554237807e0364050847300b63bc403e86bd0e3a2ec411683bd01820da425c8bcf17ba015c716874b0f921c643d4823717961dd61df802c846f03540558237096d1c760b98b8f1d4605dc5e5403b85ca2f545b1871f177a1dd45c080d90ebe39a40f98b9d17da05bc38f8bbd01b21d7c0f98bed041a39a45ce805502921c8c39487fd0fbe1c743a48ef31c5a00ec60782b918051dd617682e918060af461646fd8d761af43ba8bd50e3e2ef47198bed043e075c73f80f717022e7406281710df938ce38f8bbd019a05d437e471f844e38ca37eceed00a60b9403286fb0dfa1ff43ff87430e3e38b46078ef317020bb41748c03056e30b2779c6bb0d7a39a45ce811703b2074c0ea80af00320272734c6bb0d7a39a2776c6bb0d7a00bc0188b81173a39a607b81f503a91dd674e80531cd20efc5e580cd03120dfc3ba87730f921f7c381874900ca38b40198bcf056e2f32734c2e517a60ba41738b75179a0124334867d0d820f3c7348ea3013a2e3c1ae824d030a22aa74ec6c50cd21aec33e86bd04523b8c71981d31dce0d747768081040e0efc1268b991d3a2eea778c31300593bb61148e331dc619a433e86710d7a3bb419383bd06ba0ddc777c2b114793bb611486c11dda2dfa751c0db1d453bb673f83ce901f20444078e069c3f038470f4da79b4e2d5a775c0f31d953ba600280689dcf0c740164ee581b21d7a771c0f71ca13b860578e249dbf3b7c7708b7103b62dd2770c1e303ba2e3a76fcb91179607845bb4ec39d862ec41058bb29dbb08245f4820b041a2f447198bb89db7052407980ef171d3b6635d8c231b9e308276bc6bb08da1d3c239802f01113b5602b82a49da71fbc3a34ed18e7a3b3e3f786fe9cef1af403d807d179e302c1148e769d9b05d411e4ecb80aa02ac74581509d9320443bb4ec7817a0ef273ec51516311d3e35d8dcf08da2e142438c568dcb0b3c3a786e51cf93b0e106821317953b060b988ba9d531444583402d801200b4338867d06ee3a7e33c86710c762a326cbc6bd0cfa19c4111837707791fa633286bf1b2e1fa2375c6eb0db53a463438e070dd71afc6cb880e8b7b315c5ec8c66814f012404e402d845a38cc01680090d76029c6e785bd1d22302c5e88c23045a2f64614821700fe015c37580ab01ae033c612843d16bd1bae02b87150dd61d1c1524e918d7a0c5c16f82e316a70a1416045bd845a029c5ec8e33005a00242de8e85179e2d4c60c4e8580fa015c1328e2d059e1d14627c7ff0ea12d4e004802d014e08b42de8b530d7619e43388e90983718ec5954b5380fa08b45ec86bb1b9e38cc5ed8c1318c6085c74280d7019e317c21e8b648b7b01f45ec86bb1b9e38cc17282e705d2194c328831f0b7a2f6c6098c63042e215e02b86e99c6a38b22dec6bb0dd216f402b8c4f10ad16f6374807d16a616f437587471c5a306a72ec253079d16f635d87150156085c2de82110b822f345ee8b211796012406f825301391ba603e8b8b18123064633804900ae037c0508e2d08e612443a28c510dd2) (ReplayFast.packedGroup 6 0x291606b8221045a291436c8bec948b0f6c104805300f602ac52287110ffa1c1c06b822d0db201ec05d86bd183e0b7c5ef82e51d122e02523c6d9183d29161ed820900a601ec05587150fde1e3c38987ff0f2e1c443fe870701ae088411680bd0d7629146e7847107a2291c25789bf14ee2e545c281dd1dad2e56029841e94ef014c53b4a47817a1aec06b822d04420824029807b01561c4c3ff8797148a11c41e88dcf0e2a1fbc3c78a4714ef107c5f84a4781ae1aec05e822d0412014c03d80ab0e261ffc3cb8a4508da11cc38887fd0f4a1b6462185df096d291603d86bb0d7a1b645a68c410b021b56554838588be0e141c483d98daa0f6217dc6bb0d7a0bec5f643db81ae088411682a31cd202ec35d86bd019a033c06280d117962fb45fc8beb16ee2fd45ef89bf17d20bee5f983870b022aa206bc0d71cd2082405d805317622edc03d8a4505f62ee472f80cf018a38cc5dd42fb81ae2edc1518bc91cd22ec403d8b47041202ec02986bb0d7a0bec5e1858115521b5436c838507122ef46cb8bb3019a02ac38987ff0f2e117c1ecc3d907b61fa217dca45017a014c35d8dcf08e22f041e8841f1c761e4a151c0d7045e2edc522805305f60a8a522c0bb0d7a097c13282e317710bee11780d7044a2ecc0668e69176201ec10480531c69035e10480bb00a619f4338814705f62e5406b83ad06f6291c7148ef5018a29141128ef318ca2ddc3a38bdf0fde2fa43bf8c0c948b0eb40a38e69041202ec0298233148a30e45c5817b17be2f4c71e8c28948b03cc05d80530d7a29141c38a770542097c13082e317ee2ffc5be8ef7848a029a53bc2090d761d2c3e4872b02a216ec2df824914ed3bd6104817b1c9138a617d80d7028e19f433883ad06f6291c029831d019e1b647148ef3875a1b0411283cc9c5301ec35e8e2918520e1c5264e29841202ec35e82df05ca38a2523ce690db22f3a522c6bb0d7a291452340d79cd23bcc5ea82fb17da2e540a3867d0ce20dec05d87eb01ae3bb2779c0bb028e0bec3f58eed172a365c7348ef317951fae112823117d9199640287eb0cc9035e06b80f300f6082402986bb05421d2c3e487190e562f4c0a8817d0a2a311461f8dcf1882160405580d10b76310c2fa8a769de7014c079807b028e08240318c650e961f2438c872b01562f4c0a880d10f8614545fa843b17e13bb66238d9717f13b8e0bd8bd29cff09941c38e7785ca0b325e7cbe1044a2f2a522c5b5028e19c435e867b0b7216fc5248a450ac214da5cac2fb17ce089460c80bb028e365c36c8c0e85f739a4066817505f608c473f8bcf1cee306473983290412394c0ec81db03ba2e547708b7a9ce708d47394edb85ca3b82747c0531d390bee1048e8f046a051c734823302ea033410480bb00a62f3c60780f317a63b6c5a4872716f607640ed87ef172a1dfc77082fb181630361c383b085f70b940298bdf05f630345fe80330642019476787609db739a45e7807b02ea033410480bb00a61af40ee823d0e761cfc1c387df18161c3416f82e5005e021a39dc0f300f61cec0dc4e279c4e01b206bc0bb0d7a097c13280d69da3124404f473b8d761cbc39687ef0ffe1c9c39d814b1d8308fc759c50d0bba174274ec03300c93a260178e889d1f05d40668e489d1307740434e7f82ea03341048e489cd7014c0334e69843e08a40a64e63806a019a632c0bb0d7a38b41508c6517d139260298e630f921d2c1508011000a3922731c0530e061cac7594e5997d22e4c5f24e4b815639641204e3397be2dca70fc6bd1c330c4c1c84c019d1e1cba3aac7c90ea92fde35e8c011cd630725c9c26d17252f8e3c7841c97bb085403d8bdc8f2b1e143ca4bdf8d7a0be416f4bdd876206e43c187c90e652f6e3ff871301552e661c380ab1cc606e25c9c6bd05ee0b823faced104791f0e3fa87c2806300bc0188b9316e2029c5cc4bd381e605225e6c38705992f1e26785b70b0d2dd603e82cc96b70c34185830f05c52d5635e887c8ef320143bc4b4980a60334106823d02923a3c39e48db8f1e107a387c7550f921c3a053c0dd05fe029a43ec273062a0b8a428c85111562864088892e90a32144087811312b1214646d811510f9213611a83ca8de31d5400b87c90de1206636c8bc890231afc3f9880510051fd63fa8bb303162d523fac17d02f22d623e1cbc717ee05d45b447bb885e14f237cc6f90f651eb6409879b900a1f0a3bbc7f70fe91d9638c80aa8eaf0efc73746fd875a0f2a2b2c7bb0fa6205a178c8050f59053636083ca81af0b8c60f403b81ae1ea406b803b029a3b9c5e9414d9de21aec36086c30d7a1c7c77182291ca2074c01283cf05c639fc1268ee7061222545dd81731731035e01d867d0ce20534178871f0f360ddc19480d685e300ec0a683bf1de21aec35e8bcb0dfa0ef4194822d0462271c7188bb117c22f440bb85bf0b720bc444a89c1139a0aec2b281a68dfb00ec0a683291c622f4406b82f19d0a2f3a0a6c3290cfa19c44cc837301af0ac44eb403b8cfa19c435e803b05e2035c38f879b06ee0ac455940d785e20b9471880d70d7a00ec428884d17a205345e7826505a63a243a9414d8cd219f433c86c30d7a0adc5e6835b0c5a05344ff42f181ae00ec17882e50d7a0c9c16f8bd10cfa19c452686fd056e0dca178c6bd0cfa19c438f83751499))) (q (q (ReplayFast.packedGroup 6 0x1ff439c803102e22f845f44171806239a406b8b55174e082402980ab0e261ffc3a8872d070e05c40dc40b588e611b2018ce6901ae2d545d3820900a602ac38987ff0ea21cb405781d9006202d476f8b51070e0fdc0df801101e20b345cf82e51723012c04e4b5197d2076c5cb40b5806239a406b8b55174e082402980ab0e261ffc3a8872d016a0e1c0df817180220b341728b50816b07640ef8e6901ae2d545d3820900a602ac38887fd0f4a1bec1c280af184a2fa40ee8b7d014e011c04f8bff08e600cc25b823900cd00c60ec8e6901ae2d545d3820900a602ac38987ff0ea20e1418e81b317a23a8405a8005006600c45ff8b791db60b3205ac1df1cd2035c5aa8ba70412014c05587110ffa1bec36286c1016a17fc1178ef51d2a2ecc5c8817100cd3a560ed8e9517193bd60ef86c10d8a02d42ff822f0bba035c5aa8e69174e082402980ab0e261ffc3a881b3070a2f4475081d90e221ff43d280af1da23be474a8bf516ee027c23984b69d2b39a406b8b55174e08240298e94816b035c5aa8e69174e082402980ab0e261ffc3a881b3070a1c543f78bd11d4206c40ec87270d7602d411785d10a1a3bd477d8bb3172205c40a54efb83b63bcc5c64ef59cd2035c5aa8ba704123be47798b7717d23bd45f24ef997722dcc5da8ef59dc239de1318e769de7014c0ba814a9d4307745f48be504c60bb416640b5870a39a406b8b55174e082402980ab03be06cc5e881b103b21c4c3ff87510dce0eb405e80b50d8a19a435d86c30cf608cc75081db03ba3bd407a8ed11de63ba477c850307fe11c4015849d04be3b8400b82e507ae0b346114ef981ea19a433e835b02853bd636c8bac9de719a433e80f5032a3b441ad813a9dd302f405786bb08da027c5c3858117153b4606b8b551cd22e9c104804f008e0fdc5c14ea181ae2d541d68e69174e082405e86bb17d22fe41fb82fb17de3a661ef847097a30adc06b41df9cd2035c5aa8ba70412014c05587110ffa1ce40ef8bb117d22f445f087110ffa1bec1c280d716aa014c0ec80a717fe3146019806883bf00ec73480d716aa2e9c104805301561c4c3ff8751070e314416682e503bd314673480d716aa2e9c104805301561c443fe86fb1dd1077e0ef803b070e2d4673480d716aa2e9c104805301561c4c3ff872d0e221ff437d8385015e0adc0348003005e00cc0dc8be51d322de21fbc05316a1077e1fb803b070e39a406b8b55174e082402980ab0e261ffc3cb87510e5a02bc110822503be1b646288bc918c60f5407981b905a2116c0ec82e508e602140518b8a83bf0894110803b070e39a406b8b55174e082402980ab0e261ffc39681df009e012c731c6d917922eb45c580f303c206e20efc03b070e39a406b8b55174e082402980ab0e261ffc3a881df04be0b4a0efc2250db20fdc01d8387041239a406b8b55174e014c05587130ffe1cb405a81df005603b40dc81d91d421e5c3a88c6317160f5c77941df87ee00ec73480d716aa2e9c104805301561c4c3ff87510e5a106c33c867b003a0f441f78e63070e1b640ef8221044a2f245a78c6301e606e40df82d305a20eac2c186d7168f09a413387e883bf0e1c73480d716aa2e9c104805301561c4c3ff87510e5a1aec35e8b47045e2d3c63181df17f12d1e1c38e6901ae2d545d3820900a602ac38987ff0ea21cb435d86bd1da22f0c5d98b4703bf2aa416986d70b06004413482670372077c3f44ed1870e39a406b8b55174e082402980ab0e2a1fbc39387130ffe1e5c3a8872d01e606e40ec8ea11da22ddc5f98ef385a2021422d4ed18412014c6cb4ea1815e3b42731c67908360fdc33d83ef003a39a406b8b55174e082402980ab0e221ff439c80af17622fa45e88491013e07645f0cb8f17af035c5aa820917ad2f4606b8b5517d239a45e8820916fa077436c8c2917af08bc7668bb8976308945c7c6d918510fde05e86bb08da11c424289bf08e60fda5a8c78901550fde1e8801d004e1b641fb47898e221ff437d8053171d0fde73480d716aa2e9c104805301561c443fe86fb07ee08945c78c5087ef39a406b8b55174e082402980ab0e221ff43c486fb0e0e1b141018b5117de2ddc01a83f70112019c2748edf02da04f25a8ce6901ae2d545d38053176208bc5f08c5116a22e2a5d8ce6901ae2d545d3805317ae2efc5b98bb116a300d45a84bd79cd2035c5aa8ba70412014c05587150fde1c9c38887fd0df605d45e98e6317ad1cee0ba873a9d1305ec0a54e738fd6311c1118bf89c6b0e1c5eac01505a52f3e36c8c388f03014c75043859ce639a406b8b55174e082402980090f021fac5f68bd5169a307c6238221177a02ac07987131c6a1ffc2c0872d0f2e0e140df478181ae002436083cd044a39cc06b8b551cd22e9c104805301561c5c3ef87810db22f3c6068c289c7702ac38b87df0f020ec271ac2090d7631046e78c3f1c6714547654e2981ae2d5460f8e69174e098c1674b4982ea2d226cbc17517a52fde623822f1779291638880aa87b726fc62042a380a601b206bc3db01ae08b41518e69148a30646238be117ee30a41c38bf7185209947348be100f608240298c6581561c4c3ff875105a52fde7348be100f6082405d80530d7a0b8c1368c09179700cc53b4a4581ae088411686c1079a291401d4a7781561c443fe86fb00d1) (ReplayFast.packedGroup 6 0x8bc5d980f303760adc5f241bb80a600cc13186f105a500c601d80311cd2035c5aa8ba70412014c0ef82cd0442088c11280ab0e261ffc39687510f2e0e240dd81bd0f110e2635d845d1b9e2e845c180f3037e0e941c38389169a311c62083d908bd11765e08c21187e03cc1c2c387037d0b360ef8e6901ae2d545d3820900a60b34118822f070a11740de8bdb0e5906f60dd81bd01e60e1c5de445d81ae39a45aa8ba70412014c5c680aa870b117406b8031059a08c411781df070a39a45aa8ba70412014c35d80ab0e221c4c3fe87ff0df61cb43a887970e76373c5c180f3037e0e1c5f68c4102ea2ec422f4b83977a2f0c71a845e8e7730fc1c38b9688bb0b341178b82859b035c01881df1cd22d545d3820900a61aec05587130ffe1cb43cb845d045a0b340dd801301e62f046e7845f17850b3635d873b1b9e39a406b8b55174e082402980ab0e261ffc3cb87110ffa1bec0ef82cd17662fcc0bd8bb508bd0b3635d8dcf03b239a406b8b55174e082402980ab0e261ffc3cb87110ffa1bec0ef838503ba0b340ba8bb508be2e1c0538e97180d2ed60298bb1800e019a39dc1d900620e1473480d716aa2e9c1048bf11782077439d445d8e261ffc3cb872d174e082435d845d037a06ec0098ba1070e30fc6e7845f1881117605786bb03b22e845d68c3f17da373c0ed81dd18822e745c0804708ba11cc04f4bad8d761af45d1c38715512e865c78c1e8e371c6c05541df806239a406b8b55174e082402986bb03be08841118225035e05c41c380ab0e261ffc39687510fd6373c5cf8ba101e606e25d0cb47169f1b646314b47870e16042c182d105a62d3c36b83ab168d2e7e5e4858117851fae36c8c5a83bf1fac0ef8e6901ae2d545d3820900a602ac38987ff0e5a1d445c6881903be1fac5c687150fde1c9c38887fd0e7208c42da82090d7606dc1c38b9f17d92e3638887fd0e72035c5aa8bd717d11fae0ef822f0366076401883851cd2035c5aa8ba7041202bc02986bb01561c4438987150ffa1ffc3f787390ea21e5c3938b83172e373c5c687eb17e638d422d82d108e6021417280a316ed2e360d881b303b208bc1c28e6901ae2d545d382090d76076c0ee8b8d02ea3bcc28685d10bba09025c6cb8d16e6029c77c4b9783b22fc40ed81dd17422e140538ee11cee30125c1ce6901ae2d545d3820900a602ac38a87ef0e4e2fa46cb8bb88e772e140538e971809077e73480d716aa2e9c104805303be02ac38887fd0e721cec5c18bc91d9a2fe25c1c73b01ae2d5473481df174e082435d8581172e373c5f98b8317852e5e0188e6901ae2d545d3820917e22f045c1c1751ca51cee73480d716aa2e9c018820900a605c405587130ffe1d440ec81b30e7606cc0ec8e6901ae2d545d380310412014c0b881df01561c543f787270e261ffc3a886bb0b022e5c6e78bf303b607745d18b8717063b825cbc1b104122fc45e085bf1de5077e06b803116aa05c47348ba70412014c11681af070e02ac0ef87130ffe1cb43a888198372004416941df83b2035c5aa803102e208b40d783871cd22e9c104805301561c4c3ff875103be1cee5fc81db03ba2eb45c58ee105ca0b420efc6d9035f1aec61f8c471b9e160462041719db21604614403180761aec35e8819035e2aa440c81af172e00c4104805302e2077c11887eb0e762ef20efce6901ae2d545d3820900a6077c055478981e62ee20efc1711032077c079878882e320640d8817090332e5c018841b0d7619c433d8235044608947398819177a14f428a8c410b022c1a0d7c1af1cd2035c5aa8ba70412014c5d880ab172e39a406b8b55174e082402987110e261ff43ff86fb0e5a06ec00180f3176606240334bb1835e39a406b8b55174e082402981b70156077e01882090d761c4438a87fd0fde1ce439381df0b6a08c43f58b9f97ee05d47608ef283bf1c543f787270e221ff439c8b97006208240ef8ecd0f132e5c05e86bb179216045e184710f120f7c5df4b97806239a406b8b55174e08240298147045a2fdc05587130ffe1e5c40c8e171881206673480d716aa2e9c1048053006202ac05e86bb07ef11c43c483df187906be018841b0d7619c433d81b3035e05c411a8221044608947398bbd0a7a3aaa0b8c171046205c4116838501ae07640188e6916aa2e9c104805301561c4438a87fd0fde1bec39381df03ba0b3477985151716029c74b8c08859b014c5b98189014e3a745da41df8412014c7398bb30a2a3a220b8c1d900620e1473480d716aa2e9c104805317da076c0ee80ab173a2e0438980a71dc21ffc60182e50ea238a2018c3851cd2035c5aa8ba70412014c05587130ffe1cb43a8803b0062088411281df02e20fdc0dc8b8f002203c407982cd171a0b9415b8ea3176a0bb45b943f781ae2d541c38bb083bf2e9c0ef81bf01e620620efc387171d05c60ec8e6901ae2d545d3820900a602ac01d8031044a08840ef87130ffe1d4439681b3171e05c473183f717070b945cb43f7817a02bc36286bb0d860274051801d009611c424b41718412035c7348b55174e014c055803b006208945c783f703be1c4c3ff8751017a1b1435d86c302e23b447748b9705ca3b845c18e9909392e5e73480d716aa2e9c1684171805e39a406b8b55174e08240298a76806339a406b8b55174e082402980ab0e22)) (q (ReplayFast.packedGroup 6 0x12b42ed85d70182147c075877581ce180a0b8c7130ffe1b9c38887fd0e0e01ec0298c05170a00cc0b840d780f6014c05587130ffe1b9c38887fd0e0e1dd4019884f18262dec1eb80d6909f014c72f47758e261ffc37387110ffa1c1c03d8053180e2de41eb802f01af035c043438980f6085402980ab0e2a1fbc3c780310d76308c3c48c2117b212b45dc85db01e6077e2868eca8377039c06040b5816a06ec0ef83890e86311c3a5820b0eea2fe23a5c07b0062014c35e80ab0e2a1fbc393874b18320c6400483bd077e0da440ccbf91b2e2f223a5c07b00a61ba23a1c38900f608541c387428713031406883888e871aec6e78c5b00a602ac38a87ef0f1e1c4c3ff875117aa2e520efc0b5037601ec61481df05f6311c10a874283bf02d461481bb019e077c1878c388e871aec6e7878118b506ee05a80310cf219c435e81bb0186033406780c501a22fe461c8b8b18ce0efc623845d18520e1c427874306220304252863915651d0e33c86710d7a18ec559473b8cf219c435e87198c862aca22ec30f17bd06ee05a8c6300f606ac01880530d7a06ec623845d18320c6400483bd077e0da45fc81891d4a3adc5cf445d816a0bec614802d08af01ec02983bf17f2082c37442fb80f6014c35e8b55062e38c460c82e305ca097c150874b0e861f243fe87190eba02ac190820b18720efc5fc41bb816a01ec029821501561c4c3ff872d0ea206ec5aa8c29070e2d1c40c41bb816a01ec10a805301561c4c3ff8751183206ec614838704ca0b4a0ddc0b500f6085402980ab037630bc61c41bb8e261ffc37387110ffa1c1c05a807b00a61af41878bdf05be0b8c5c582e504be00bc0b8ca77010e115c06bc1b1002d02d601880d708ba1b6405a80cd018a034417d83191186002205ac17101ae117436c821700f6014c35d80ab0e221c543fe87ef0e0e1e943c7873b001230b40d781bb188602d417d473b80f6085c06b845d0db2014c05587150fde1c9c3c787110ffa1e9439c80310d7a0c441668a9518860ef446183690de306245e98bc48983130406040b585d2128c05a8a7688bb035c22e86d90e76033c06280d105f60c4c378473b81ae117436c86bb017e11c41e88dcf042e01ec02980ab0e2a1fbc3c78b7306261cec5bf4b7380a6107c0d7445d81ae00c436c845d019a033c06280d105f61bc4461c2cd077e2fd222ec1710db21aec06b8dcf042e01ec02980ab0e221c543fe87ef0f4a2dcc5bf87470f1e1aec0dd88c3094611c41e8845c96ff00b461f4b7380f6085c0b886d900a602ac38a87ef0e8e1e3c38887fd0f4a1ce406b8031059a230c54ac6bb1b9e16e40dd8c3f077e2fc446dc18904810b3635d82cc9187014c7168c14859b128c07582cd08e106ee02986bb0b7e16e420e84b707a211cc237417181ae085c03d80310d7a1b640dd8b5502e2307c18c83bd03be0da45dc80f31c6506ee36c821700f606ec46d8317061e06bc4618c2c91b706ec06b81df0d761af4171802908de11cc16f82e50ce2373c33c8643042e01ec02980ab0e221ff43838a7711b6026c4dfc6ef036625c20ddc0d7042e01ec0298c0b0376077c1edcebf137d06ee0b880d70d7602fc236847108e60f440dd83da937f1d1c76a46f18de226fc61a41df80621af406180cf018a03440ef82e3004203042518c3517be2e2253bc02f0115236e3c08b8481af160406b86d916e5035e2c0821700f6014c06b80ab019a033c5f98c33077e2a5206bc58101ae308c10b803100a61af438a87ef0e4e1d1c36c8c41077a236c6098a770011035e2c0821700f6035c06780c518662f7c5c34b739de2310254ac6d9188129de1b483bf173e365c5f940d780a61af4171826d01ad236e0298e2c9187033c3c0478980a6395a39dc0531d7e1172378c0cf018a2dfa22ec05311b50f6e10b807b00a6077c062802f14ed06f635e82e300421b0c35e82df05c6030413681bc859b008c06041bd81be0c320ddc07b01a2399206bcbcb180d00c601d86bb0d7a06f41118225059a035c0188ba3188d00c616686bb0d7a2aa406b82cd037a089411182210d7619c433d8387177a00c429b8ea9188900c60de8223006203440dd80d7070e310c21d8c3e81af035c0de822504460f665aa8ba0859b00c406280d1017a06ec3a781bd044a088c0d78b4f037606f411280d7006203140688b5502e2088c0d7838704420b3435e858118b60f64635817d048e230a1ecc03101a2089421d8c66837706f411282230442035c5aa86bb0d7a06ec5d08ba30cf619c420d853d0d76311c7558bbc837706f411282230062034406280cf05f60f645a78581037630e21ecc6d907132e2c4df8c668377035c5aa8031018a03440de822503be088c17d838704420b340798e69174e0f5c2c08b8b03763bdc60442fb988e310c5c0858107b50b365cf8b73137e2f120efcc2916fa30942c089bf184506f601880d1018a033403186bb16ee2fd44df8bf303be2fc40de83ad045a39cc5d9858102f623bc21d81a6837b00c406680c516ee03445fa89bf17e6035c5aa8be90d761af45f681bd070e0f545548bef08ae124454a41df806203340628b7701a22fd44df8bf30d7619c433d841b07ae06f41d6822d046239cc5d9853d0b023aaa0dec031019a03145bb80d117ea26fc06b8b5517d2033c5f58e69174e2fb417d838717f2) (q (ReplayFast.packedGroup 6 0x6dc0164b7781e63bca0dbc70b016a00c406b8b49062606da5a5cb4b16ee0026004870a96ef022c06b80b50d7600c42ed85d7029e2d2c257850d00f61b1436086bd06221c2c1de83bf06d22d1c5b9c6030a3e3bac5e04b518ac214e25a5c4af016a00c406b870b005a2d2635d85d70bb61b1433e86710d821af418983bf077a180c2918376918730fc5ec851f177a3114079821302fa1e9e0558e8b02951c2e0a780b50d7600c406b85db011601ec0298c3f17b2147c5de8c45042605f4713406781561c4438a87fd0fde1bec3c78067000e10720a7c14f0e16035c04580b500f6014c2de878f0fde1c54055820b005a097e35d8c431b462fb20a7c70b0116097c0a7470b88361aec05a803101ae175c2ed808b00f6014c33886bd0cf6053c5a283110e161bcc5a380ab118631043d38c5e968f06ac35e820b1d862fb454ac3690779230e1eb850d00a61c543f78be28f4f17ac1de83690a711dd62b086028e17035c05a86bb0062176c2eb814f095e1b14360875d0ac21dd2384c31311851bce35d8da3077e310a2dec6bb0062176c28683db80a610820dbc0eb02e3388c060414f80a6035c05a86bb0062176c286841b029e19c433c864300f606da0a7c7150fde1e3c21040d7811602d425680d7187e00b401880bf0d7a022c05a84ad01ae30fc1de807b00a60efc5f8820b0312053c1b48eb71781053e05a84ad01ae022c61f83bf17e2082c03d805307b6304206bc08b016a129c0a78c43005a00c405f86bd011602d4253814f18860ef403d8053077e2fd4105818901ae0da475b8bc481af053c05a84a70116310c1df8bf5041612ac03d8053182a035c72f82651849053e0458171029e097e0048653185906de2de80aa82e305c405a84ad0d7a2acc33c86710c7105c60a780b5095602fc04580310d7a06cc0db817118820ef41df836917e62d245e1417180f6014c0da80ab0e2a1fbc3c78788829f02d40a784ab095a01ec0d5805300c619e433886430de5053e045814f02e22d540048c1e82e302d4253814f095612b433c86710c86097c0b885bd836a1bba0b8c1710ca630ca12fceb91839053e05a84ab016602fc045803100a61af40a78b551846307c1eb83bd077e0da45f48edd177205ec0798b49029207640ee8b510e461ca45be80470ffa1f7c04f87a50f2211cc12f414f816a12b433c86710c861bbc04580b500f6014c0da81b3029e02242de845d183e0efc5f481891cb516f605a84ab01ae2df20a7c0b50956035c6114089805e0f5c23b80890e161c243f787ff0f1e1e9c12f408b816a00c435d867d0ce21af41d6808b0186033406780c501a21d3c3838387029e06f43ae85bd1b462fc45ec8a948b7b0eb42da867d0ce21af42de8a9586f629320dec4a7095a315a0a7c0b50116033406280d1019e1d3c3838387018600c40de814f0ebb017c18880c0837b02d425581bc8e9f1aec5f58da318691c1e35d82671b462fa422e8b7684cf2e2422e8c24837b022c06880c5019e02d402984a718be30d45c483d708ba30940d887ff0f1a107a0d8c72d0ea21e5c133414f88361cea045c6bb016a00c454a84ab0bae17742ed850d08e20f7c1e8846d08e6373c0a7821500f6014c05587110e2a1ff43f787070f4a1e3c393875d189600d40d881bd168a30c425b874f05d2022a5a2c6bb08e20f7c011846d0d860c4416680c101ba36a20d8ca950d7602d4255847107be373c01885d708da11cc1e885db0a1a053c03d821500a602ac38887fd0f4a1c543f7878f0eba312c01a87130ffe1b9c38385dd04ca005c0d884b71dad2a560a78215016a01ec01880530d7602ac38987150ffe1fbc39687510f2e1c9c168826718aa2f642568bc30bb603cc286851f029605f463046d78b7a2f1222dc21500f63baa168c07b042a1e02134c053000e01a2133c387042a01ec2c18e3508b60b4c16884730022098c134826705ca1b5c0dc81d9075602143f48b45169629de02480a484bf014c35d841d1d6612da0a7c215016a01ec0a786bb006212ac2ed850d08e20f440148dcf00a61af412f8b5505c60c3c05587150fde1e3c3ae8b4718211d76029841c84bf1aec255847107a211540298ed90dea097a0a7c215016a01ec01880530d7602ac38a87ef0f1e1c9c0a78b5518461e246108bd9095a2ee42ed80f30a1a147c0a5817d184d097e01880530d762a520a7c215016a0e2406b8a77016a085403d805301561c543f78727029e06f601880530d7630445ec84ad176e176c079850d0a3e052c0be8c16829f014c05587150fde1c9c38887fd0eba00c435d86bd037a02fc2ed850d168e2f6428f814f04be3a0c170425f8e2a1fbc3a3805304bd053e0298c37177605f40a74b478e2a1fbc3a387110ffa1d7402986bd18620c8417282e104bf097c15041bd80621b1435d86c10d861af416f82e305ca0084136830d168e12b42ed85d7018206f428f80db0c052d1e38887fd0eba0c846184a7780f6085402980ab0e2a1fbc3a38171054a304a0b8c07b00a602ac38a87ef0f1e00c435d83d702e229dc05f8a958bb6143420e4a778e221ff437d80530d7a0b8c1368c5117f905c61eb805301561c543f7878f00621aec35e84230a1a176c05f82e304be397a06bc07b00a602ac05a80310d7a0c3c5c9845d05be0b8c172802104be035c427817118a9213e36286bb0d82) (ReplayFast.packedGroup 6 0x22435d86710cf6106c03681b70e96176c5a885d6836f0e140b8803106221af41de8369077e06da1c2c08902e20c4402f807b0062014c1c280ab0e2a1fbc39383f70daa311c4278c3e8dab2d5400480310d761af420e85db174614340298c210a5e147c5dc8c2701e605f40a5441d8d761af45d18c2887ef01ec0298171070a02ac38987ff0f2e2d5400486bb0d7a1b645a68c1f187e373c36a8c40870b02240b8800900f600c402986bb07ee02ac38987ff0f2e0bec62382d10bae2d1462042fb8e2a1fbc3c787130ffe1e5c396817116aa002403d803100a61aec2ef85db0bae14345a2841d05f6004c1c245df801201ec614874305a2318a1fbc089001201ec02986bb01561c4c3ff87970db20b441fb8c40811305c4188807b0062014c35e8089075a0efc1de8b4706d2177c0db80ab0e2a1fbc39386ff095a1c2e5e08d9717e11bfe0298818836f01ec02980ab0e221c543fe87ef0e721c9c77181b68bbf02240b8803106221af41de8369075a0efc5a38b55001201ec02986bb0bbe1b5c25580ab0e221c4c38a87fd0ffe1fbc39c87970f1e1c9c37f850d0ba217741688bf3178605d412046ff883a004c1eb8151178501b60b8803106221af41de8369075a0efc5a38b5500a62fa40368bb88daf1d2c61445df8836002403d80530ce219ec2da853d01561c443fe87390bbe14540dbc1b71765177e35d8b0680db05d45e987230ffa1bec03640898112177c10a825f095a30fa2efc08902e22d54004807b00a61aec35e80ab0e261ffc3cb85df169a307c61f8dcf095a310436a8c468bbf05c45aa808900121aec35e86d9174606b661484ad184102260b88311001201ec01880530d761af41528215168e097c2558c4107ae117c5548799035a1fbc04489650dfe2e040fc8e7b173912de1688c4085f71c543f7878f16aa1e2461142a580f61e0212fc215042e311a0b8c171062600c471182a504be0bec22b8c1485f7097c1528171062600c471183bf05f6082c5fa845781d6030217dc70b02e1097e152817100620efc00486c50d761b042578b490bfe097c2ef8be684bf0efc12f82fa854b05c41df82a508ae082c12f84a717e9115e152817100f612dc22b8c15094a304225bc2a502e20c4c01884b7182a0b343a842a582e20c4c0188e23077e0a9436b820b04be213c5f846d7854a12bc0b886710cfa1af41898031077a0ddc1df80090d8a1aec360870b18222f9c5ec86d68e1701ec22bc05301561c4438a87fd0fde1bec3a382a103123b1403242fb80f6014c05587150fde1d1c15084af077e1b1436085ff0e16115c17d8c2885430efc02982a11c5a098472c470b80121aec2de42a582e20efc029870b04162f9c62982a48e1705c41df8009096e1c2c255875198260f5c004807b00a602ac38987ff0f2e117a385cbe7095e1b1435d86c10daf17fc2efcc190b7b177c59044b780f62e22134c32905bd097e10b820b17f106de2ef88da82e306dc0b88c43001201ec01880530d7609a4623825f094e082c2ed870b0a1a02ac61f871517b21fbc5de872716ed09a60db8171188603ac5a6800900f600c402986bb0d7a085c13480ab0e261ffc3cb870b187e01846e78c4101820c3c36a8c1e84d306dc0b88c4300f6014c25184a5188230fc11fc3d71d4d05c60b881b704d2085403d8053006202ac38a87ef0f1e16f438887fd0e721bec35d85d70bba176c28685b500c6116c36b8da30bd608fc5ec8bb30f86090211fcbf118b2062c11f8e8f03b2077460280a7170909a600486bb0cf219c425680d682e306dc13480090d761af40b88ba300c200c422ec6d918ce30a4075845884d306dc13487eb094a1b6463342698cf219c420d864304d21b6460c4269842a01ec02980ab0e2a1fbc3a380bf00121aec35e8aa7070e1b646388c28836f09a40db800900f600c402986bb08ba176c286870b11851176004807b095a12ac61f8c4107ae1e2422f83db8f1a0e263ff879684d308540db84af001201ec01880530d8a1aec36082690bb6175c28680ab0e261ffc3a8879707b601846e78bd90a3e116c5c186030712039c22cc30f01810f6e35d80310bb6143403d821500a602ac38a87ef0f1e0f6c38987ff0f2e1c443fe87a50df6175c2ee84b708e611642368c5488b3002403d8b7a84d308540db800900f6014c25684ab01561c4c3ff879704d2304460982d187ae117a134c07b042a014c05587130ffe1e5c3a887110ffa1bec25684ab00120b4462a8b4b04d211620dbc00900f6014c35d81b708ba311c61f82171b9e310405587110e261ff43ff86fb0f2e2dee134845e88bb06dc3f5807b042a014c05587130ffe1cb438887fd0df60854004807b00a62dec22e8387037e000c034445d8d76373c38987ff0f2e002403d86d908b92e2602980ab0e221ff437d8069000a397a5c3c0e704b911766318c2908b2117423b8b8a96ff012c04f4b7b8e221ff437d8268969702cc03d847308ea11dc6258b8508ba012c6108e7f01411c2e35d86790ce2106c06b41b7883605c6004814f8d7619e433880d78c862caa05acb8108ba307a045c67d0ce20dcc0b44009806202d404580090186033406780d104be1d3c18983bf17ea129c0b84009836e00240db8b4b029e1aec05a803101ae175c2ed808b0de61c2c5bcc0eb0eb91c2e36286c118ae147c30141b78e16))))) (q (q (q (ReplayFast.packedGroup 6 0x85460642a18c960c1a134c5670d421ad2069c0d30641099e37083c884bf1b846c6423f8fde1d1c6d641df842a015c5e941b7844a17b412e419380c210ca0b8c7c90f05053636583c881af05ec10c8e488113022c33e867101ae1c7c04440d7811605c435d86790ce2306c01d808b06261af406b83bd045a05341188209075a2e7c2c08eed183230a40bb8e3d17a5038e2dd89ba81af022c0b880d7011619c433e8377045a0efc362867901c6080c01d819317b2190c35d89bf1655064e01d86bb0cf219c415e863b18d230646148b8b18120bb474240e381c6022c338867d06ee08b471183bf062619a401f80c10652064c5ec814f057a0d6c0db4193807e022c11680a10972064a0ddc7850f39035e04580d702e30ca471840d780122d7402b8b5701160efc5ac820b062619c433e8377045a388c03f8b5f01ae053c0b886e881af022c00483bf06261aec33c86711b4e06ec0cb80d6837700245b58b590d8a1aec3608b670bfe16f20d7c0270831022e04581ab0075053602a8057176d022e3d4814d0116002415d8b56829b053404587a900120aec5b1414d8f52022c0a681bb05760e1c188805f0cf219c40d78225109e18e437741bd844203020ddc08b16aa002415d8b5e836f036436286bb0ce21b04361867b01421d7c24b820100ee111420281410c0603d429c85d0836b160c3f441b18d861af473682de81571c5c055408b81161ea20c9c03f01b2016c36286710d8619ec3af80a10402125c07a8193088a10e4743408b8cfa19c4045837b1d3d06be00486d916d506b62bc86028117022c36082210795065e07584a50181053e07580cb894e0302045c08b0d7a0c3c134408b8cf219c435e808b00760854109825f177a2f64321814f036a2aca045c67d0ce2022c1bd803b0196065c0d68c0f177a03cc132805708361aec53d81af095a176c28681510e521f7c3a482a6835b19f433881ac832f19f4338808b06f619e40cb41ad86f60e1c35e8a4c819700ec33e867101160dec00486bb16be307c5dc81b1171e12b42ed850d08b610f40048b5f00b61b143618c2501962df442781ad0872125a0d6c03f01c606b20d8c6790ce2065e3218a8c816b038c060408b816a00ec04581df01c60174133408b816a077c0d8808b0856077c045819700ba1aec33e86710542368c2e48daf03b20dcc0b180ed036e310c3278c48836f0e1c5ee41b1816a2e9c0d88bd9094e2fec0db8c13037a1ba20dbcba7016a06c45ec8bfb094e0b3461f81bb047d06c6150841b094a0bec36086c50bfe06dc6238c1917f2319c20e805701aa2f6c0d841b78d7616040db86d90b7a2fb2150c2a105f72d3c62042a18542311c166c3870e750a862c0814e83bf002435d86790ce21af45b183871552369c5ec87188117065c02e808a837b317c06a8bf28377310c06a8bec82e300245ac80d516cd02d605a86bb1742368c612864f185502d66118c0b00ae00245af80e300ba2e9c35d8be9016a05c405580c701aa2df4612803f0182291c61485d7097e06b619180a082e3302c02b86bb0e2a1fbc3c78ba117b2176c610850d1c7d02d65f48c231816015c05a80ab01aa30942538ba0816b302c02b87150fde1e3c5238e57035902261bb8e1e80db014c7494009801200ea018ce670df50026044802d011201b406880cd0152030c004807b0062014c35e8313077e1c241de8bf517e6388c06084a517e20b443cc87ef0e4e1d1c1508be706d23b8c5d9408980da034406780cd011200c4004806d019e031406881710d7619e433881bd00be0c4405a81bb094a18e459540b580122eb405a41bd8062002403680cf018a03440b880c30d7621640a784a504cd02d603680cf01a2033405a80898e9e022205ac06d018a03440668707016a0f6403680c5019a03443838031001206f40ef87eb00c21172133c3270181077e35d86790ce2106c321885508b906f6004806d019e031406881710cf219c425286430d762caa0b8c6bb0d7a30d46218ba304cd01b6036802d00da1ea2044cbcf185901b60b88311006201b40448215168e0efc379825e811301b40b8831100be01ec01880530d7a02240de83bf077a0da416680ab0e2a1fbc393845703bd0b3603d805301561c543f7872703be129438541df80a61bc45fa41bd811201b40b8831116aa017c004807b0062014c0db80ab0e2a1fbc39381bb0db21b520ddc457188506de0de81b70db210720dbcc43094a30fa044c17106222d54004807b00621aec35e8089077a0da40dd82cd01e606dc36b81df0bb506ee044817100620c4435e83bd06d201b45aa800900f6014c16681b70dae129c25581bb18bd06de20d86710cf616d429e81b6859b02240b8803106221af41de836900da002403d8053178a0b345e181bb81560b441c48712836f1aec755408980da05c4188800900f600c402981b701561c4c3ff879701121b6417d41b780da01ec02981b7015606ec62184a7188d06ee38987ff0f2e01b40b88b55001201ec2ef84a709560b4462f41b780da05c4188800900f600c402980ab0e261ffc3cb86d90113310c16684b680db05c4188805f00620224036821503762d1a036c089095e05c4188807b00621b1435d86c10d7a0e141df83bd06d201b40db83f70bb6175c2868b7287ef01ec0298ead0dfd01b61c2817100620c4435e83bd06d2) (ReplayFast.packedGroup 6 0x3f40b543018602308e06e80a098430f2c0fd86d2983f0ecc19f8398983b362436d4c1b8b66026c1034c198af217f260bc31307790b3e16783ce982b11d42f04c138af618ba608c5bb180a303c426c3ad10992f6612c85a917b10b3e1678602981f15046fe4c0d899615042784c0589963012605c7d70c4130262a085bb0666301e2f188178e16205a602c541066613c43d7881498070a3c6e64bff82520d725fec3fb00552fee098835c97f316a45a54bf78b52140a5fac4dd0b31051607b81ce827f051400c813e97e7101c3154bf18c560fc42774bef8a062fb633f862a97d7135c13b4be989ae140a5f3c1c917cb0ce45f1c73708b92f8625f8dec97bf1b7c3694bdb81be131a5ecc6030bfa0f3c16783ca97af140c33a8dee97ab1adc5e9c6f70cad2f4606f80a0979f1c1c36b4bcd8d4237ba5e5c69916bd2f262dc85e2978b168c26b850497870964370860297830bc43eb861f0cbe13ba5dfc4d70a112ef619c835c97771a1c36a4bb98d520dd25dbc40b176b13542834bb38816142a5d8c6e10bf12eb603b81a8974f13542824ba38ada140a5d0c4110b3d2e7e354815b06e92e763708b998d2a1b4a5cbc2cf079d2e56370825307952e4e2d38b80971f18343154b8d88ca165a5c5c6a902b615a429b4b858f9a17825c1c6a902b6157c29b4b81839216625bec40b1bad16262dc858896f701dc2294b778f8a2dce3d784f096db1c4435f4b6b851e11725b4c28f0fe92d9e09a850896cb183c306802a96c7135c2cb46678cce1b4a5b0c12b0a092d7e32286b296bb12bc5acc56d0bf12d5e40886b296ab0ce41cc4b5184da0b725a6c07f00f22d325a7c32907912d36258847e96971b84369458b899a162a1c8c317072e0e425a4c0570f26317471c8ebb001a39e25a3c07f05992d1606d80c0956716942ce4aa99566084c5544ab39566346410d8d3c9567086410a821d1a392aa610b82151a4d2a9e06880c5019e33ca523c3d7148b107c0188068937f089407480ca92cb015428a8e151b92054246dc035019e01a2461c5ad040d215e0188e6a90ab00fc04f484f8b9a13742cb4819844e03f40e7480d8c96127a405c5911b0918062bc85fb8c021b2c2fd480984320522403c4dd0b42170c2cb480581ee087c0f881ce90071854342480187d20f9c34247ff80fa2e623efc07d0fbd077e3fb81de8ffb098473c47518ea239e23dec20b0f791fde3958e391cf11fd619b8dcc8fdf12b40c9427184e20d5a3f6c05d045a03023f5c22f02c51f961e286d28fbf0e1c63241bd80ba06f23a5c74b0e791f6e06287d9805e39aa3e9c20b00c91f461c3821503711c7e1db80c0859f0c4c118814e85070f04369426384c60b3c38f82828f9304f40a280f91b991f1e2ad84d504ed1f0e1e984228f7f03d40b547bd805e077403247b9802a107a3d9cdf512091ea625385d88f0f1e1c6d647a580fa215a1c5c33107151e8e38485848f4314540a8479f8d920f3a3cec121050e00aa3cbc3dd03251e3e137829e863f0c7c742478d894a064a3c4c0bf07791e1e3a487858dd20dfa3c1c02501fe0d7414f477b880e191c6f1862a8ee73a6c319474b9d9e39aa372c2e900fa1d2c00286e48ee303a412e43e187c60f84342476b9cd6391c319475387861b4a38fc71f0ea51d7e36b870b0bc11d6e37f86d68e0739e471c870300d1097e02381f904bd1d660b283798d520dca1b8c3710cee0de23a8cc4d083d1d3e1e9841e8e9701e4758474780b2314a3a1c0791d791d0603e8bcc85a301fc168473f80b238b239dc5b11ba11cde35e8dd4832f01840cb45f78d1e17da034c05300d101ae029806a8c471a2431141b980f606e2167c07d059d06fe03d81be883f016420f408780f2021a211c0590845108602c842082a301540a8414b80aa052a0a4c0550291023603c808c88fb12c423e43578d1a0d5a27ac68b09e913ce34584f289e31a2c27842d380fa0b4a22fc07f08bd13be34584ee8c4b1a24312461f8d12187a310c6890c4109a634782688e6b1fdc3f6472d8fee1ee2394c7f70fb11b5640286d48e4f20143cf47238fde1ef2390c7ef0ee11c7e3f787408e331fbc39047178f0e1dea38ac7870ed51c4e3c3875a8e231e1c39b470b8fa61f42384c7d30f8d1c1e3e987b28dff1f4c3d146f38fa61cd2378c7e50f411bbe3f287da8ddb1e143df46e98fbe1dca373c7df0e7d19a63ff86688d7f203435f46d790161afa36ac8030d7d1ae640086be8d6f202435f46b5900e1afa00bc6ed002d19a6373801680cb033402980648c8708541d8463381e60154740435b84160d6a318c68f0d7118be3478db28c5b1a44316435f8d2a0d7a15ac05f05690e6e35e839a8a0b1a4c28245998d7616622cdc6bb0b35167635d859c8b2f1aec2cb416380ba058a0b4c05d02d105ae02e816a82cf01740b3416580ba0592315c6910c55177e34886328b7b1a44317459f8d2218c2285c6930a15141e34985068a071a4c28145098d2614221aec69506b90d8634a83608b071a3c35b439d8d7a0e721ccc6bd073112de35d859e81131154044445d8d2a371222dc05f1b0100260048b6888af00245b2443380122d8220ec00916d90fde32386d287b3015c72f40658fea01921c2c22100ba0644727435b80f603c40ed81b885f71f943ac42cd8ffa291212fc0db013e027412f825c854f)) (q (ReplayFast.packedGroup 6 0x3dde05c84709e6b0fb42384f239e6a3c8a7bac6a50a653dce35085329ee309ec136862c9edf13342a68f471ec33d843e24f6d8cfe19cc2994f6b880e391a7b4c3f10c553d9e1ba8f65844e03f40e84f638cc613c26f8cd7f1be230327b0c7af06a613c27afcf33164d3d767a98b2e9eb73d1c266854d16ed3d661d68f5783560e6a7aac60b1e953d4e6cc8f469ea30cbc1cd4f4f86520a4c1864f4d8d42159c2994f4b8d3e18e27a4c5bb0a312b762dc85bb15b93d1e2668e3c9e8b13843424f438b7e2c327a0c0f506ed2f7e2a684f482d305a40d3468f8d1e2f7a79fc26d0b3d3cf638387fb1cad2eae0a3851897372eac36c8b9a9e771a1c3458a1a9e73087c0604f37880e167a79ac3a107522522799c6451e631b543f98e569e5f0a4c2ef4f2d8fe61aca795c235078d3ca6194830c9e4f10ec31e48d38a8e234a204c4090941349e34583a9022a349a792c9fb074a24aa791c9ff074a24ba790c7771cad1c762d6871c8f3b0a543ce47ff842a1ffa3c1c0f50f05097e361825e9e3f13745c54c51894e31424b2c21b12c91b9606486e49c130e947044eb981e23ae2743c2171d0d39963498e649e3b16a45d14f118b4e3c42782c5a31e093b661158ed89d5316cc754419184420642387c22d0e1d2e062d38b808bef1b742fb470d84561c322b1c6dd0ac5202e115880a9b2b0c546ca4f0d9e1a3c540504f1b80920a7a78cc24f07993c5e236846b09ae0f7c2844f1580360074789c2dd017e11aa788c1c90b353c3e0e485990d060e7a786c0b101660b74014846a9e1712c42f04f098ada180a783c2531cbd3c160e48ee29e071adc378847e9e0336441794eff867e0dca77ec11319cd3bee71f83849df3156c2814bd78ae22f5a42bc5690a69019e0338001001e215a77bc6810c7d1efe19c839a82d305a43df81a8948b037c0514747948a1d1a77ac2310bad3bce02681429a6f0c8c14f4aad8c8a2ab259ec6451679315e1d483ab1315076e0ed8c571a6d3bb62d485049dd7061c63e4ee98c1618e2386c1050e19215606c88549dc7135c2cc4ee18456051276fc68507c23b76309802a9db715345ab4ddf873e0ef2139c2731bbd3b6625585930bad3b5e13582b49da3321c0bd8d049d9b15142a4854b15e91bd603d80590a1e085c37a87c29d8b2d2c12e4ec38b66081a760c5af0a113afe26684ee985f30bc2f34ce38bd615fc2e941db83c6076c6714ebd843614540a54eb9806e078408c472f8e321cba759c62b1d6319fc2844cb580c2017433f86730a7931e60bc820d048111e665a847918f11d060e487409d5b182c3164eab8cfe19cc29c46418d2a36721c4c3890e8918f632086730c793a4e0178e929d53192c04d84a0988f084c6234ea585021892522c015000a2912750c109046a067a74fc6490da53a7608984f49d37132c2774c8d82fe323274cc17718f9320664681731901340e0c4818502f6340a74bce791c9a054274ace8f1092018402f869f0c813a3e3518df49d17018402f8e898c1618fa54ac20f07611d1e3a38e788eab19fc341827c8e830cfc1cd47338b4e081a387c31915291c362c881d6810f0e1c17480870372000c008870e810f1ccc39887550e1a1d0400280869d0f16040df4e85842603cc0a84e8381b607cc04e4e8189be39fe1f68684832306440b24e7b8b4a118c427431f80fe099418f83d89cef105c026859e986715842fc8c331b1539ce12d84c30bfd1c76101871d118539b67368e7310f2044c4aa4e73821e045446b4e6d914e24ac0888a149cd3220c042886c9ccf1af43694e6589aa1aa4342478d889e1e342294e638ae209da72fc5ad0bfd396e1118c2c9cb3188432f84f09caf1a6435944eb8cbe13ac3114e538756120a727c6d11c93080c10080470141391e305862a8907021435b86f1090538fe35485329c7b16e42c2475b8eb611f271ac64b01360c22719c3fd081e00aa0d7c019035d38c602580a49c5b1a7c6fa4e29851e0c12713c3ab0da9388e03b82c89c3f1eac70bc7b50a3134ae12c83ca99c315ec6f74cdd9a56338423a8cdc9a5711dc23c8d2a9c2b1b7c1e54dfd89621d7a6fac6df0b05378e61785e2979b15dc6f745638ac62f326eac259079d374625f86029b8b0fcc30f4db38e0e13ba6d7c5b30939369e2da8e909b2f15cc2824d8d80ee15a4217844e9b1301dc0d34d818212081269ec5a90ab22e9a693c6bf0e2207b268ec54f1a3313342784cf39a0232fc0ee8d0299cf132c2a284f098e316d42c34c6b86520532634c6cb18cf0e141e54c6589e21eac3e08c638b72161a630c4dd0b39317e12683ca8df31be42784c5b86520f3a5b9cb730d6931665e784ee96af1a1c5ab456b8d4215ac6fa4c5783c2339a13cc27904f61a1262ac68504f60e7a629c7cd0bc531462ec80af098d0f6e1eb842307b6117a625c0eb098d31261eb8422988f03cc3d3412d825a0d82622c0dd05f20282621c0e7188308940604c3f861e0bdc61ec26d05b530e640787f0986f109c0154c3380ba30ca5c0c4dd170130d622d82c290af215c211417d99ae05f465f47ad8f5a161a376c6ed0e0930ce0308534986303a406d8cd48e1f0ba43874b75809a0502387c0870e1e2dd2617c70b0dad30b618b80c0985703bc0798cc08f4f01543d34c2980a200aa613c6110d4e1a12612c32b0c96024c184416b844e) (q (ReplayFast.packedGroup 6 0x3542563c68d2046133c5634e3d87520e9c34785b112312b1e58a89c11f422b1a3d1c68d1642273459d83a70f45353e2028d4e9ac31a3481186b50cbe133c3948b1513820a043114d4f8b5e008c0418d4f1ac2142471e8e63165d3d7e11c8de29c7b042422a8e630d1a276c5a083a705021ad435c8de90f8240641ab4d6188aa358459786a314f53586264868d20460e9c4ed86a31331353e011886396761ffe3518a828107020c20884d387be11ba041cdcf08aa353c7af846d08de02fc251802907d6020c5978f551655020e16e868d01060e9c4ed8e2d13ad020e35c87c11afe020c7aa8f731631020e36b86ff0d721f044ed886315b612c42dc8e3d0b1211fc6b0865d09a6020c04287ff0dd53d7e6a786471ebe391c5954f5f8b5e3d7c2848503021240ec1d39020a07715c44ed50218d1a1ae43e086b51bd2191c22a8e3d0cc60d5c13f90211741400639687c49ebf191c5f64d4f9b9e1a3422a8b21139a2cec1d38d4f08de0fac3d1cf73161e133c36b85bf0f45353e3238e47166d008e01183df080a11ba613c1ab1fa5008e6a7802308aa0df46138f5f08da11bc05f84a30052007414f82dd183e2a2452d899914f63e8614084b120013d7e34685af0a12140c7af83a9074e246409588949ebf14fc7af853f0dae1c246bf87c71e662c52613c68d099219d434184d51f420e9c61389989f4311548118fa0a073307c1d9812b04e6142433a8efe9f433e847af50238dae1c2471e40239a9e1a3422a802308da11bc05f802905ba307c1be8a5b133229ec45d84b1074e1b5c37f870908fe35fc0428a730ed224fa011c6470822008c810862a8047104432380230cfe1a0c26c84db0b3e1cdc23880bd0946074481182891b0540862d784110a12191c01186810c1e0fb46e9847101ee02f4251902103a1353e6a785af080a40e423883eb0a12140c1be8a8311ee307c1d9819504e60dc281cc0bd207214241be8a8311ee3f4c08f812b03a140e633a86831506309e60f83b3184d353e236846f017e00a416e8c1f150533ae59789db16822b6c1408d4f0b7233ac6a8503786fa225281ac575112940ce1d49031874e24622cac9710b2a24fa240cacf12d212044e650178d7a405a581c5b916053dce2ae8f72a05f37a4816c66106ad40ae1d3891aa0533f7c1cc50278d4e184c34250258b7e16e458850238b5e025c20984a0a04316bc7c8802b07be128480fc1f50a11374e1cf8dd3073540761be88b6a0370ea41d38914a033198c71e50138cc6404a80bc33f1cc90e760d583ad0739405635a90139bd21ca41ab90090c45402e1d5900aa0230df4436500f8c1e0a24316500d8d4a1a12240c6d7010a1bcc37f8480a0170214240c48103da40261f881090a11401e2d184d700a23e0602685089eb33d6470344eb89d60b727bec2dd1eb70edc1cc4f3f899e26ba675c47b19d5376e6ed8e569b673e0429947dd9b661f726a7c3a70502353c3278dbe8c331a2c4d68acf0c322b223f4c68b164e274c59986199e8e0e9c6cc44eb8c1e3cfa1a7c68b138e28b45938b2f16420e9c14086990a9a3d6c36b86b7200e1c1c377834f1efa13ac30c87e8a00f271c5168b2f16420e9c802c6991db53fe63458ff913b60e9c7ae500382120d5a6cec6bd1b3940062dc8d509fff1b5c3f48707069e13c27fec4cd18b13fee1f98bc09fa30ecc1588fd09ff31a2c7a38f6f1b313f5e03b84509be311544e389cd1be227042b38f889eb71a2c7ad82810d6a37a439487af06ae19843318fd70c413d6e4e38f5b13993fde04281ee9feb153453f4ff38c7a0aec2264ff18cc60d5a7bac53f1ee91a8e19f8c1f07661a8c613c27306e5165635386bd1fa6307c2ca8f1504f2309c0154fef84e6307a7f6c5a5039a118c0e48f0f0b3219fc34187370736167c18b8489082a0b74101824b0042396a7f5c6a706ed3f1634586bf0dae1c5438384f109ea198c1f88fc506ad3fa626e8e3e98b31a2c62c4fe18d163f8436b4fe7983e0ecc7ef424b8122080c12582049fcb3d8c1ab4fe3961e23dc26e86a902b614da7f0c7071df93f7e1398efe9fbb09642fe4fdb8cee37d2787c5a71e1d39fe1f58e7e9fb3150c2a68b0a9faf1ac42784f139e263c5478681c90406081412681409fab0e9c4844fd3867e0ecc1cd4fd18d4e3bfa7e7c6bf010a1c440f74f01810a3c02789c025004e3c4a7e6c0850dae1bfc2404fcb8092027a7e0cfc106ad3f2625185f89f8f128c2ff4fc584fe177a7e1c293060d3f0633184f29f7f1b5c3838bde9b27364c72b4fbd85923eee42a830c9f7338cc31541cd89ca07342cc4fb787660f227dac4a308d52f3e5e784f49f670fcc74d4fb18d4a18e2613c6bd067e309a7d7c5bb1bc53eb61f284a908d53eae2a1895c9f531a6459f4fa78a862c3a7d2cdbd0c413bee77d85349f4702cc2384fa19642151c5834f9f824600aa7cec5730a053e6e34e85bf0dd53e661be88f69f2f11c425184a09f2b0df447e4dd98bc637643594f93804e11c2581c5bb16053e462d7841316cd3e3e07b813a9f1b1a1c3448a3a9f1716bc20282770a1215cc09d4f898d4215ac6e78e010a6614d426f84e108e23e1e05e81629f0b094c25f8e5e9eef1e6c5c2402380463dda7c1c68f16013e0633f86389eff137c0154f7d89ea13bc1aa84ea9ef7056c42b424b849605027bcc1c10405) (ReplayFast.packedGroup 6 0x16c436b837d0e1607cc45d85e1025614fc2854acf8d3e391c3648582938f0ecc77f49638b6219fc307860d1f3e142247bc5b11fa6307c0fa84eb0a120b646c148638d920f2a0f9cfd3183e0ecc0f984eb061e0f1a429c85310c5157626a855d0a05214e20585b106fa2a0c81c88f68047008c2558ed90bae20d605d82311bd5008e1a580228fd3191c7b5475b8d22191c6ce46ff8d523bfa37ac647082218aa30cc44d0aeb0ae431e434f86fa22d20e6c33f2051008e0e6903300461a342ba8ceb069e246408a86b50f5e30344e0899909670ecc240cc1f0d523f7a1a7c023090207342ba8ceb20661a3422a834f09660a0435a90331bd21ebc37a8619022a0d5c606866314e613c454684dd085e3dd230cc9711c5a186237ac7af1bd240cc3518619022a3dcc1ab854d1ec518664ba8645200912ce346896d022a1ad436b87af0de61bfc606847f162a2b4c26e85a50b3206ac0f4823911fa2e2c544434f804612040e6857519d640cc22a834e85f7169c10282011e1a118c5a242f38d1a1ad435b8de905f60d5c17980811b01092e084823504010736240802319d61d6c0e684b307d60f7c5c9846d0496128c1d389d3135a271c25883f30b7235d2125c48108aa20d43f483f30c310736011848119d61d6c35e85b3039a0e9c41b824b03923c3c23185991bca1a0c37a839a84970e9c2d984551cc6276c3478df1091604240898ec3049a22520e6c5b30046214c0e48f0f039a118c2cc86830736374c18b801b0042092c38f485388aa008c2408ceb0eb60d3e34686b90f823d1c5958e2d069d20d62408853106a271a429c68d08aa3ff46b0853f0a9a3e247ae48359b9e115434687e90d6a1ae414087290f82188c7a38b2b0c0a3d2c1a7475b8d1a26dc57c83a7050220d42d38f0f0eb63c4a41ac4551b9e2bac35a86b90dae16e439487c10e162bf42c28d7f0992197c57286210d4a14cc327853f0bc11d6e2d9885303923c3c23181cd0b321a0c1cd8dd30036092c37ac3b7185916567168b368b1719fc31d44818b1640cc24083df07e2008c34684550b2a11bc37a8edf08aa1a34819875b022a3efc41a46f5939a25a47e68ace8b2b101c24044b388de169c7898f0e8903162c81980230d1a115425984810dea3b7c2ca88359f5a40cc34684550d6a1b5c3d786ff12c6045441a8c0d0d46296c23f89c109ba3d324b1c6d70e1625d44a786df096209a44b18f038a8216ec2f0483593b62b6c23fc4b1010a11fa2cac54d20661a4434686b50dae37a43d786f31e061b2436881cd0b2a045427884c90cc616641ab81ab04fe07a42de82350c160f2c1d98a8c8b2b20d42ca4f039f8a045472389709dbf26dc55f8959096202147814d519dca113237ac0230b1640cc25984810b4a191c37a8d510d1a1af435a86d70f5e1bcc3478975022a303458e8bf5035607a411c89051e3e2a426a8c6470b4a1af47c146f5a06615d42a686471f8a04547b589708aeb299c1d98c1f04e63bfc3538afc890312cc2c5903300462bcc4e689690aea2b3c04284811a4d15d635e85a50c8e15d43478b3a8aeb04547e2853f0a8615447f18a828967162c01184551b9e15d4236846f016602f42518027003a02740e8814309663b7c7e98f54896740cc3468af3164227344b48acf099a045404286b5199e349c66a8cd919a21ebc25986f509e115d62ba8dcf20661a3422a8d511ff23d743518a7b0d1a11547a94575a0661a3422a8af30aea2c822c5c0230b163dbe2d38f0f1e26191c7f6458b804611546e7858b1ede3e84236846f017e00a416e8c1f1eab1a347fc8f5520170e9c4cc4f558d723d743e08f551e8e2caa7fccb011eaa2bf27d0c58b0d221af432385b30da6115436f8b011ff22cba7b7c0230b16354476fc45508da11bc05f802905ba307c3568a671ff229ea6a8c4551aa1398e1d389b71ede271a6a8c6470d5a3dac57e8ff91655162e57989cd08aa2c841d3868d0aeb1ae43e0858b090306ac23ecfd31505020e35e802b068a3b7a011c0231e0a40cc2d186930d1a11540418d51090215d41f884050c9a1b5c37f847d1cc62b6a3adc75b129d3e761408dbe9cc71b7c73345758902020c0118f052066168c26b859903561a3422a85090a0604242ba802309ae020c7318f7395222d0c71ec6a71fcd120604180231e0a40cc2d184d70b3206ac2404d518816008c78285a309ae16640418d51206606ac34684550a12140c0848e3d0aeb1b5c37986ff0e163dcc0f482390aea402c81a89da8aeb2b6c2ba88d09ee714fc4a78975096215742f085bb12c538f601184d70b463c142cc80831c7a354278ac5bb1c1938f626b85a30a06191c29f8509021240cc0d5868d0dae1bcc3858e3d03da020425084af0bc216ec3e38e63163938f673189749aa340cc0d585a309ae120634684551676398c240408380463c142d184d708aa020c6758d5107e21014819868d0d6a1ca43ad8ad3135a19147524d51a0661a34281853f06fa3cc43228d4f8ae623f2675ca830766307c1398eff0d4e2cda041c40b00463c142d181cd0106168c26b850906fa3e7409d88bb1e2a307a563c3b307951e8e0ce83ca8107135c20886471f16401c2ef40238d7a11546e780230106353c236846f0166128c014801d07d60f7c14f80a10c9a1e8c6758f731c7a2b1c4e38b2715922c1c14084b10b76)))) (q (q (ReplayFast.packedGroup 6 0xd7a3ffc10906b902b6011834b015a1b7c3ad87ff0392169c7ed8dd31e1a006c0128c1302813bfe235801d02823d1a3ffc34b015a3a3c8058f1300460d2c05687ff0dbe1d6c747868d0daa1ad43e687af1e063bfc5754f038d1a1ad43d786d50f9a1b7c134875b1d1e3c0c77fceff0c5d3c0e58384b11e053c4e1a580ad0dbe1d6c7478a5a8fcf1c2c3f3404b9e8e012c1024eff8a7e09a42bd8a5b14ce1334278811311ce16dc7854c15881e16f205bc647016d1ffe3ff8b2097e3101c24b4b21821a072405686199fa627b2056c10d03923f4c0568a9088fb0e9c4cd40ad804604340e487cb0b6a3f4c056847d201607247e9868d1dbe169c0118a670a9a1ad46f187af046a08041018109008e13d405083f101ba18641e7447d821a072423e4b0f895611aa3e5c1c90b4e3dbc2cd410d821a28b408687cb147d2b4e3058f528f9702b40868023146a28645068bd7099a153425885e10f9a1f2c51e82f10f36361c30584f11d7e2fc46318e0702120fc436881ab075a16f456982048373044c68e410d815a043459781b911df0e9c4ed46ff885e11420dcc1b90dfe1a3436b87091676153c2a08905163a318c0d58a91067e1aa41cf82731c151bfe0dc868d1ffa1b5c3858b3b15b63d742dc8c148373008c580410d821a2c840dc83a71326008c1d389b10766307c13988ef09961bfc4dd48ef8d320e9c1d9854d06a63bfc1b884f10d52051c3d589bb0f6a3d220dccb21037229ec2a6868d0dae1c1c1be88ef0766307c12684b304e60f2c58389c70d92132c3398bf08373008c575410d83722c3c086900b1fa606ac789410d821a2c3a5eec60b0b7904360ec83830a9a133434686d70e0e1c242788c630d3216e40868bdd0dd53d361f884f102123d340d58c629ea710bc7d843798d4e0de2587ca830d1a27341d386d70e12133419f8fd30766307c0d582730b0e0dcc2df86a9161d0de6217863e8373008c53381b900460cfc34689b7074e1a642dc86d70dd61c241d6839b073206ac1398bc706f22b920dcc02315e5005e0dc8731002d3d3676f87371ba6167c00d86d11e8d3d2e26685869e8f080410280db01413c4e266854d1ec2318a71ecedf0e6e18b2631c4cd18c52fce14c85de882b183c3068e3c815b191c05680b79dbe2fca056c647016e072420a80ad17e510562d98647003a025c20a8ace815b07140e081c90c1e18346e080ad1c79367e1c28d9e9dbf1a043078dd2816f02dc0e480231dbe20d42d986470bb2101c7894f1f866629d2789c4a71e1f118c24b4edf8c8e3fb47884e8b8956176205bc407016d20de2658c5889cf00942738836971f36041cc42d9804209f416c80c083e7017402d81a4816f16cc32380230fd22e3c5678097016e07cc60f857d0d563b7c02d878c83e7191c5c785b3159e3a2c3f4824d03e61aac76f883700b601740cf81f50c561a046e94edf8b66191c5678e8b012e20dc71e44eb9fa60ecc0e0816506e102de27580b705b238f2745c67f0d06139c2cf8cb5838a1cda011c40b00452f5e2dc8a2c92c72f1c2db8f76804716c401184d71e0a0724281859d106a12ac2ad85d890c70ce441fc13706b91866364862a8047008c2d8857117ae140c3648bec817316ec2dc8a1c804716c439c8022815b175c65a402380463b7c7458135026e02e4056833f0d0219dc4f58f1f1b0102e676f8e8b026a048c41f80ad01720ecc4b186910d7a1a142de86ab051200ac21483ef08da128c30c40b9826a048c1cd81f11e26218a056c05b00c202b405c8f0e9e3f10a431c4f138c1e183430589631b82064c02d8f129e333c64452854b143d20fe745867f0cea008c09b883f0b79218e431862a9e33154c2a388a09d1716c4284868306ba3a2a786cdd30402081400d824f01413a2e01185b10a1219fc2de8675107f3c34745883e9e2702b4787c4c708993c3614482991b053be618083ce9dbf16c43238edf0c56177c340860d0e6e07d45674edf8c8e16c47594eb782d6067a74acd810735398e44b8549138538f66c0802b1be307146e94d9d93922f1c4e14d81868a0d1c0154b8b9b9e11b47c3853c959f3e5c24f485b861e0b72011c5b10046135c78281c90b3a12ac41a85d910b63be2564c37d1175216e208885387be11aa41bc6910d7a0d1430786848f6713542d88ef88e73135477c455d80aa3ada011c40b004508f61d8823d0efa1ce2011c8370f66008c1d389c90d46264a011c7b3106e214c34685b10046157234fc4b314f915765978ac90aba1b5c2588b070e1616ec2f08b2b0a7e1a7c72386c91bdd008e01185b10c8e127c04b885b1d2a2e2a42dc85b17151ece41b885300461ecc1d389db11ef15c431747b38b721a3436b870b11ee1a3436b870b0b7216c456784b11bf2178429f818d0a06142c33a812b0f652b3e56d8acf15ad23de2d886471bba127c25785e10a7e140c285867f0d0607d439b8ba0906f214c41b88f71ac20df447748f791ee0e9c4eb8e3d133135862d8812b0ae6142a569c6c9009202841808f1891ef16e434686b90f823a441d6837d11ee1b241e58235049a37e425888d091ef23dc7238a8c91ef3f4c60f81ab04e62f1c77f86a90d4e2c6242cc6a70562182c31d48378046214c2d886471bba127c2578837012e191c42c88f714f520de04b864715a60e9c41b8b8b92c618aa569c5b90d1a) (ReplayFast.packedGroup 6 0x92c67547ad8c260aac31f427b84f620fa2b2c5bf09d511f61ff850885f7159428c424b88fa092c17d87ad0a8e154c2a685b91796270444a8769136d2f2e34c868905020e9c37586b50dae0eb43948709073606ac2c3865f0d6218825c2c6630b0d1eb617d824b08fa16e45c2835b17961da44db84cd0f592f2e1ad9036970b16e41ad89c1099e1eb62758bca86b71a241d38f3285f711f43d682fb0a8e154c2a68a2511561da450c42fb849611f43d682fb0e5e0d6a595c4cd09d51cbe25989ec89d71fcc3f8879b1b0e3d642c3435b8afe07641c18a2501720bcc0b6824d0c8a395c1ad87f314321e6c2d8812b16062f1a1adc4cf1cae1fcc3fd82f10f362f0438584f1178e0fd42f180f1022e1cbc1ad42f3947a27b415884ea8497092c13d84b314f5092e125883f05e5092e12582f394f6307c13989c70d4e2caa125c47d0f5a07241cd839f05e6092a4e1c5470a9a297a179c1c91fa6266416582f2849707242d383ad049523be2a3854d135d0bce1d382810b4e072434482f30d6a198439486450c411a7e70b87f088fb1eb40da82d90d3e11f4259869309aa16c434485b913de23bc0d5899b05020e9c35a86d70e122e142c348ef8d120e6c62a83ad0d2e23bc375447d8d3e15fc16c85b1036a1eb4344847d183e3f4c13981ab138e19d42dc8a3f13861c246ce858705020e9c32f86632029270e47786d688fb1a7c0da87ad08fa06ac4f789c314e911f6344839b075a3c7c40986d508fa27ba4e1c57f13852e1632f90128d3f06d45c2869f04f7072439b8dd3073e09cc13d4b8585b206d4597883f89ae31923d6c83f05b21eb440a8b8514f229ea5ffc55b174d2f9e143829500552f9635382b10c2210a431f47ad94f2299a16cc023036a0b6457d868b13aa2cd45f28b2917ce28ec1d386b90f82318c0d587ac97cf29e45454be585b206d401181c90f5b3f4c54542d9836a2cec3d681b513b509ee0e4839f04f600a41cd83b70b4e2e0426e85cd0b3a0b646f2846a8fff0cfc0da8a908f5b1eb43ff81b50d122f9c51f8b2f074e1ae43e08c6303562f925d6c56917592f9e0e48be59fa62a42575c42f08912afe3548e0a8fff1ffc0da8b3a8fff1ffc53cc33917fe0bec53c47ff836a1eb419c8bff157e117439b81ab18c61f143d787ff11792afe0da8be714f91eb634481b515ea26e455f8a1b074e29a47e987ad09662b9a55fc1b506720bec5ff8a6914f3307c1d98273039a1aa427549e59ff61fca4e1c68908fa1b5c3848bc714f9258e14089c28f5b06ac0e48d9915d91cb62a8854311c11a8e3968518873b133c4b18586836b06d42ca438f8d3a133c2df87ad0db50bee0128df08373025c76141b59bee27943518023036a29e40dc89e90d1a2c9c1c78b1483730bec0dac9e5157e2bac35181b90b6229ec53986890d721f0436a8813178e35fc1ce81ab036a0b2c33082f3133106e634486a30dbe1b5435a88130f5e29ec60483ad071e2b940dc8c5f11cd0e3e35186d5102630241d686b90f821b7c5e3839d03560e3c6f54aeb83923194341839b075a1a244f286a30daa204c6044abf95d62afa583c5b50dd52bae36f833917ca0d740e481f1021204dc1e583ad18222c1c6028aea960706ac10049e59bee279217dc0230d463b7c53c86df18ca19d434184d709ca33840e48dd30042006c1cd83b5076e0eb41cf85a70dbe160c0a082351bde0bec29f8f110b6a301a53cc6a30dbe008c19c8be506ba06ac0e4813703e20f2c1d68a7916063b7c36d88130f363d2c5e38ae0980f301c36d49e593ca3044351900b13d9304635186df06722f941ae81ab026e07c41e583ad0b723024409879b1e96299a604c33314e527966048c110d4627941d389929823302436f833906ba042409b8b0718222baa604c1c918ca1a0c26b839b075a07245f285a70d46402c125ca25143230241258c04836b1ae43e086d510261a741998bc7036a0eb40d58f50873b2f1c1ce83329e9312c46174f378356161a77fc27f1b9936666cc8bc69dbf1a7453742f385020bca071c5b901c5237e2dc85bb11bd315635e8c551ba531962d381c91726167441a8e8a97c7122c1014b8583922f8a590c4051ac1258e8008518898312e426047e79002064a3e5c5370a7212b42eb45838402080c023814089cf2f4405080d9089902de01484e6815b132c70f4023815a072405b87e7015a008c3e58b2103923b7c2d386910d7a160c350856b09ba1734342859d068e3bfa2c1c5a70dbe072441a85d90956167433a85828fcf2f9c056475b8c8e3cda146c7e70bc109a605e84c6821b137c21383ee815b02b43568f54815b02b40868d1d14690436134875b0dbe0434432828c84d309a40868339165e16e40118b0115b612c45ff89050a9e3d245c24269804602b44b18a2d15d60ce436f826906ba2c1c0848c1092c702b44b18abf8d4627b24b1c3390046319455f84b10dbe09a46e6862f15ca1cdc29f81ab12c5319619c84cd1b9a0d743178737021214fc0d58c649eab043468ec3391c391ffe3ff8d1c9e9b12ac2364e3d852e16f220ac4df0d090a76251846c851b0ce43238e3d038a0a7420a862b0c5a100414648158b72133419c854d1e261f1440a8c631c0e06ac1d687be9e271ebc7894f49899a0bc43cd8f4d09dd3c4e3ff84f09e1b36647a54f038f82161a14ec133053a)) (q (ReplayFast.packedGroup 6 0x313476a4c4780f6311a40bc5e1102e1b6a7b1c42f0ad21142195c6890da90c96195832501813d862d48f089ebb04445b94f598ada17f27abc62b201e38ca7aac33d06b93d462b78eec9e970e9436a4f458ade3f7279fc07702b615a40d24c399872395a5c0cb0917013cee0a983769e6719d433b810681b303640504f1f8c1a100c31540878192021a789c5a71e253ade75b81fe9e2f094c4614f1390c61674427822b01813c46353863e9e0b093c1e74f0382b2069a773c4d709b6075a76fc60f051618b276ecf7105c53b4610f81d696eb081c10180f716e93afe027814096470d0c0eb4adda04a2b745914e8b8056071474a4e6389be0fba722c155020d105635484149c2f170c5fa4e0b9cc6273a08cce45023110ce77384329be3100c26c85089bd71a947a24841838e210216fc30f05bd37961138164830b3b440c281731929374611481d69b770f7c0154d9d88de18341ef859e9b330e9c1d089a087170e841c54d978d060d72670c37706e631c61168164868f02bc1a34c658d1a3cea631ce8b0b39307628a8c469823381419b87598eb20dc25f1c5a709ca071c5f18bfd961e16725f1c5a710c6166423581c71b812f860e1859897af1a9c5848684979b0f745a84b9986ee2e4e080868497031aa47a24b5f824200aa5a8c33b067a00aa599c6991cae0eb460e4b0986822c22597c22f034d1476293851d0d092c261a1802a95bb16ec58448e195ba2382593c1630a692c5635484e106861a12585c5b11b0600ac091850495d7026c6d74ae982b60dc2475c12906c1238656f85bf15d1237e46f88eb0b7e2382033c05900cd2b6e2d38a798386167207cc0f901f61a12261c699098526b61a183728ebf1a2c3af480d8b662032432c6cb0401218e2d38596908b03fc29c484189ca166238fc3b50e3d20c62d68b4a811f023c19583088043005c2d680210a7e1b845f04815874e3e723ffc4ad08a11fae3f585430aa2222a3f5c9af0a962222259cbeb09651f16213845084a32d445aa40218d7a005c2d680210d261b84369864d002e15b435e80170b5a1a4c37086d304a6180c2fe848f09261ffc281820309ae135412846dd8a721fac29945b782d60802259c5ad080a12fc13b850b09b212cc36484a1092e07e46dd85fa896716b430185f903f236ec24c42518b5a1b2425985ad04a207c42fe42518a16123c2fc40219082005c370825304a216b435e802114ce1a6432286b30fe60bc43cd85b70d0619bc369864d0dba29ec26684f1021220522dbc6990c8a1acc3f98a67106229ec2db8b5717820fcc4d683a7141916de2668699002e1b8432285b70d65008600b86e104a216b435e869506722e6432680210d32299c53d84cd1e261f1440a810909e21c1c3fd8b5e902b1b8412985ad0402081c0d58c71102916de2db84ea9083005c41fc6e104a62b1a418c1c9004220c241ac56115d51dd6353863a88c72f9c6e6425188c6094433780170b5a1af43ba864d16951dd600b85ad0eea094c37085611ba120562d686d30926397a3bac33f0672005c2d682530dc227bc58089db163a0e9c7f081ad12091b760e48be30b3913be1ca83ca84a3005c33b825088c71a2400b85ad0d7a118c36e84ef0eea205456d8b2f07e63afc3d786e113b619345cc86b5074e28fa40ac46309de2c023bac5c317011b762318017097e1b8412985ad0ee913be2b1801688c7118c36e8835102a2c7456d8b2f09960fcc2df84ef0f561f042c381ab1061205600b84630dc2094c2d681c9102920d636e8b009063005c37082530b5a20566e9839f0406006c62283ce8dbb17dc00b446388c61b723ffc1c110691b76010868913b62c745978c11074e28fc53c8a908ccb3c0c35c45b78b6a3e12261c69d14e9118e00b85ad08c512ce2ed84bb0c05118e12986dd0aee37421a3c0b30bb500860e4839b076a0edc01042518dba2f32010c0170392374c12880210182118c2e28f10835b12fc0d642f3899a3cfa13dc4c3097603020dac37d11e5008e479854b1615005e00b80231666008c00b81b5067e2a220dac023002e0d1c51c82f3036a2d0413d8b150ed23e5213dc023002e274c1a38a39074e0bcc13d8b27036a2d0434385b7107d0d1e43182f284f716c401181b5002e2d0426b81c91e0a16742558ce1026e28e4332827a85e7008c00b82f309662a22179c023036a005c5a08af90d0e274c58a85bb068e0cfc3ff8b27102a0bcc51c47ff868e1cbe0e48fd2868f008c00b8a888497151c125432fa03a27a2179c3a7107d092e2a988e281e3151c570401784960cfc541824b068e0d1434181b5002e16c4078853f0a0a140c095813505e6154c1fd88311b010bce4328bfc81e3092c17980f1065d19962d8833f0d0607245c9859d095633840958ac8865f1ffc12542f3802e092c19c872f067216c41a3868305e60b660958d96802f092c19f82d9002e1534533401784960b6400b80f1867e0d6c4cc401784960b6434c8339065e1a240ec8383108a210450c8c65145a2f5c26686451cae1fcc3f882f10f3619945e08d8709e2318c303860907ea381c0788215002d319612586831b3231924f2c9e51cad366619c872e97173d345c54d7f886218e2675c0a1040533862d88509040a122478b4c118b7e20fa604c6a50d0a2f2e3088edc907f133c36b8f9b0e120eb47ab85868497) (q (ReplayFast.packedGroup 6 0x415e3278cda8cab1954665479987ae0b443cc8c5d083d0fae25583ea9713194466d4703971200040068702a0ab194c66550538c9e194466a8ccb0626065a5b0c50516c20512828c87310ee153443f4d1f9b9a380c651c04d027914b62a8855315dd14962b48d888a37149428d86848a5314a42968274991b3234651817b1a3d32360c78c8c939f3b5c1644897939e225a5dccb091771413e0b0904d8d5214da825d04b209a24340898906a09b043c088897ca0972224434811511012f862d38be0a0930adc1e35047806a1daa822c22102c9410e0238142a083013c0a1503f9b8e40f6380806a9a070dd41148106990321ec4ab811312592dde115858d03a516162668b770b09040e08181ce8233340c08c8c80a07709641e3503980ee3d82391c4070e4540d625885e683b7132c2a184f0806f076c01b502988161ce2704c5a90ada2eca5b6cb6d1c113fb633b86810c713d8615882c69e9f19247a74f59888a177a77bc6771ded3c2626e84b69d73191c3154eb1823e05542af81a49d3316bc2088eb1174105be01384e3156605bc2cb4e6b8616037404f4d1b8c1e0a2c5d04d0b877e0dca684c42b0a7134162c98db49a03094c2fe4c33864e0f22367c6cf0d8e30cc0604031806201aa679c49116fd30ce2e48c32996f2bc42a988d8996715342a888f49963256c0898930993f058c01282b4993b09340d4458f8aa2238a1f5c3eb0b1e11c264ac0f90055322e349837306ee08b45cc8e6502c9321e770859699072f047964c7f808e029263ec29318f319243164b9781c209725c1c5af0822140a5c0cb8100552c6e109820b042e3482429c6d10405212e322896a90571354354815b0a710bee34e82fb0db503662d88fec807f00fc06c480b80922f423ecc4d517051f4e69e85a90ab21cf602785028e47191c2ef471981ee03ec2cc46ed8b6214222abcb1b1206151457f455588ca0fba155c6a50f5a10c4015424385620b020f3c5af0a1507762fc80e90bf9060634586d4806f335c68481dd1a1500be814802f09fe00dc0c081e382ee06240c68c948317009409d4181830217740f180c704861cf47678037046a1b842d4802f09fe180c027902907f6102c21a87d9034e13a42ee82430e7a1c8c0c58c5d03ce13a42ee818b0aaa20ac58588fb055618f22aac6450aae32c43a58cb683cf21e4322862f10fd062e64c8cbb0aaa32ca0c0c5a90dc208d401784ff0c0605e6242885280cb03e409d4037846a00bc37083cb0dc216a427f85fd045e017437085a909fe180c2fe83cf0626053a017c02f0306031c81481e301023c5c01784e90bba00dc03282351ec21b84121873d0e323ae42b685a90c0617f40f386ed191501962ee80c7005e078c0c082430e7a3b3c3ec402f846a1b842d48f090dc240a40f180811e2e08d47b081790b5200bc7ac8065046a1b842f586ed03ce3414680818b0fa50196106817500c905e669e8235101617ac3768179086a320a405c5a91eb105e66438c7d02f2144c43a46ed9a7a16a42f5822f0a0a136c0b241e78b52079a120c2e90641079e2fe880b0a09078e11a86e1079616a4370823503c613fc2fe8231075a3a6425385b503ce076481484e9098a10d4120814507661c7c3188e911095090611a86e10bfa077406385dd18fe2e5c1208c791916062c3ec86ed0aad2e5e370805d172d31fe37082350bfa0eb42da81e71d2131e6063817918f11fb618987ec8aab144c2aa4c7998f21cf476787230fb215542898c9c8e970f5c20f4241818e327c68d802f041a05d43a5824083c7078c373c56d1dd9078e11a80c720523d8469e81e303ba076404086e10b52177427b84db0bfa202c63f8d09005e062c73587010dce31e41208cf3041205927b0c56f0351214e25188529d3308d43708f6082df08ac0e74119830608d46818e9881df0da41e3403781de08340b781e3006e046412050298b521b8411a8443088a180a6d0c22f1b410be605382f904f9379607e8de4a04b01040a0502396622bdc2a68b3ea04312a41f2819287b30cdc026835c801f003c00a83d8a03303d40b34fc98b8a3f242cb501582b6069a028c051053d3d8e5a8802b023a0d7231fc0771ec510c630884310c7d3cf626585431e7a13c2809c64520171a245ab865b1f49400609885730a0d2c3e33f85990b3a0fb458749cfa002223c2a68888912f26e44e7854f112d40062a985511365383e18c8e0e9ffb0e8c1954ff985620dc27f6cd830a053f8e15887749fbf091c7eec3bb078d3f6e14b87f49f9b138429c4fc588b60b027dfc24d078d2f6e0288dba890f121c5ed4fa18f9a193c2f04f9f937e12942994f9d85aa005a746c21f01d23a327cbc21f039d032e072805b0462032a7cac31501811e8610d87a09bf312c46fc4f8d877e067a771c5a31dc5391e20586491c8d1d463808e6a89a303bc268851884c309843a84b618b622d827c4c06100be18f27c3c1b3178d0b662d882d89f0b0cc41d0838c9f07132c28b4dbd875636f27bbc6810ce60dda7bac5a30b2d1be637c86b29ee7027c1864f718af638027b7c6491d62167a7b5c40b1c8d097e366825e901b026c4064f078dc23c1a797c6491e5d2e863238ba09c2f168470b48418b4e210276fc6491dbd2fa62d18be897b31a347c6419181ea0642392c0550e49126e3708bd88933126c3688498989b) (ReplayFast.packedGroup 6 0xc646668219062a332403e80b1001633640558cc101da1e9c0b6817d036e41540e38da319a9019e82b806681cb12ac68240678016336400780ab198200046688057197e015400f806d19aa26fc2538cc3018208340728c7302ea019c286851319ae17ac2e9859319a601fc16686fb20e5019e000806719a1003e00f806d018618cc06084a719a9002e0058cc720c60c6402b8cbf0436000466885150156330407680ff1d9601f4664839710f9002e0078ccb000233440df8057197e086c28a80ed01fe002c76541bf8002334402b8cbf01da0c3c66480e70f4105c60bb87a6801f40fc02b8cbf0436000466885151692003c21140ab8156085c66540ab841602fc0008cd10156331c02b8cbf042603b4036830f06263324666826517260e1c3fb850d0a261cfc0b88cd919ae1d143198e7119aa338c0df420b81fe05c60008cd100ae32fc109807b00aa1c6c3ca87651c7202ac1058cc681ff00046688057197e03b400f806d018618cc0608cd5094e03fa055c00119a2015c65f80ed003e01b405580c30c6640fc66a8ccb06221d740a780ff894633644b28cd2815702ac18a8319199205c466640ab80f6015c65f821300aa06ac07f80ab1b8e000466880ed004a01b415a8343054a3b2c3d0810719aa14342898cd909ca335c25385eb0ba5085e02b8cbf042601ec75a8e8481ff06ac02b800101fd05c602b8cbf00f6084c02a817081ff3ccc7f686390cfe041a000c001094a416a000c05701fe371c380821718e60004665823f02fa10dc46d8cce847f40fc1514217887a08fa07fc057197e01b41698ccd070608346618217186203fa1c1c057197e03b40a48e9718550b4e02b8cbf01da08640a48e9718e605f421d823f99aa085e66d86550003015c65f805501da00041888313061e331c6668cc9043201f411f8ebb0c66335421d8dad1c7210f43958c7302fa2022073ce4d1b59000602b8cbf01da007c03680c1016a030c0738c73198605d410681490e4a371c000875080af015c5c48ccb061e0c446648cc7042e1d146d6421781fa330402b8b8919960c4c666830f19920e1c1888cc704ca313c16941018e8e334207fd06519b5015e036805719a203fc666905319b5015e00f806d00ae03040808cc70186077e74b81de80af0404663841b00ae03f4660807b0706334425684a919b2334c10b8581168e1c6c37d81bb07a90e0e0808cc708360e0c664826501fa330473c874d0f4a1e5410b841f19b20f5c2558cd2883703fc6668e9718e6033c0668ccb077e330a1c1c101198e03f46608383042e33642568e9703be33421c1c101198e015c07e8cc100f61d9475d8e3918ba0e0c254841a870703f4660807b0202331c02b80ab0e623aec62e80ed004a334c17183831d0e3364256874b19a10f5622f83d707aa33446678439086e31cc83882a286df11c423585a50b3103fe00f806d06de03fa31bc52f188d106e668820b8f7239e207fc0fd198208541d68101198e015c07f80250416332413287de84170e6c17141718eca05c4153410184160da4666801f00da04041b7c0c30c660dbc06041018202334407e8cc104160da46668059042a01ec00f802500da1d940b88763054a33541b780c1186203ac6618ccb01a62a5417282a707060b6c664436f99aa129c62342a5a0d61e04639410184160da466680ff02022dc45b7836f0d0a057c0138635032612b4623420b820203fc0128b7116de0ad41058cd10c6a18dc342420b804a0ad407e8cc10836082c38182a5042e336425584a719a6335482e90548e0718cc66a84a3094e334c66c85810f310a9638182a518e51c0e20d87030021082e00f806d0182082c639906b01ca3352105c01f00da030406180fd198201ec3c0801f00da030410b820b19b2330c6188c4320a941ce66a8c3101ca330c63981750545417666882b5056e1c0c662905d18e541c60c78cd6a07b0fc422947f78a2a1fda60ec2b71989001e3a68e750f2a1bec20f800700d51c0e15d863c8c67034474242f784da0bdc16e41df8e8e31ca036ce8500da331c38180cd1986088410f8223197e33046668c1d0c66077c6e3800520791c0e0368cc704121c0a837c27905c540fe0678e859d2e31ca036c06d197e08b4117906e8c67088410f8cbf0c663302615c17b18e530760c48cc304421dae0bd8cbe8a231454210406d8a22088c661806d02ea3a1463945119d0a31cc0bd8c73199a1dac661821f198230740198cc5056e14440678cca983b087c615903f101101b6742823119b208a4660807b041231cc0668c1d00da33423b5cc73019a1dac660822b20df3334623c6d919b11dae6398c47198a00cc3b5506d886a333a623c23520911446079807b04121c92036c07b188e01b4288803519ae10dc667506580c203041899064806300c4210506b85764152834c74b19a5419e15d83c6a0cb19446654e979d0a3a5a831c6d919993a5e74b8cdb0886416274bcccf19b6331c327865119aa332c15e8cc50ffa1d343ca843d0e9e3342742c2bb00232e24665400d843201540058ebb1d963b4c008400b8016003474b4b938622331c13287f79cf23934742414b997e0da4666401581fe2e4a009c013002a1fdc0a550618f221e4c6e38e39029600460088e78816b016c05a4c2987c230a282fc22f02c941760198a46a0b7336c82cc64f19a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24ba396c6911d3d1c96265868b02223cf45b98645147a0eac392472b915612bc72f892f0222193c79e472593121c6e0078a388b1b16345fb4705947a1c0e3058fe313d91bee2d48f44807724bc35e86bb007627fc0d98a2c8cc7096c301465593120e8c1d589ff002e24ba062c64906523f0a03cc51508b60e62029c07900a603147494637901230043e846338d4a14e22f2c211041e30e22eac5cf17c1174e1d580851b220bd22dbc5af0a0516362fc8d9f0bf9160629c80f50db915fe19883a106ad159615f851586320ad2289c03f033d07960f285e28a230ecc19f8b9e8a1f3cac2f2447785021f5c3b3902d0c4109c6346854f022611dc346811304e111de3318b7288bf004431d4459831e18546f3801b0275108e8268e3f02be30da210ce0710261de43cd8b850719107e1d583a5135101860308bcc88371a2c5e741cf839e0754115859687b732bc23b8cac87b3337469443d7826604845e543d599020f54088811511510f5646c810f142d0e2606d80a2870f1b84733438381c2396a1afc0fb1efd0c568338370861f0ab41dc8ae885df18ac3068ace85d3109c35484d50d26103421c8b09083a3ac455f827500550b9e6438c6085a70e945b642d181ee0742166c0f7043e0742152c0db008e027a135c02905c109965b285bc81fb0ecc7e980fd06e9095e7ab900f16ca38cc5f9423f8b7a1a041af421b88263b0210cc60b1829085e36584a0841b0f643fa420b885e078a0f3c65d16e5078e158863c83bf18446bf41bf885e3a220ddc5a90c05066612b8600831f009c00e813a82a33b340a885510aa62b7a0c2ccb3196d05f62558c40800f001c67a8ced05ce33c20bac6c9079105467668151162105c625f8da882a33b342a78ae6829f2c142dd8b1e8203040447c88dd0a8223a20a5c33f16450406080872d11a904062a688d281ff03fc690817b194903fe0c48177192d03b66e585d881d719d43418374800b017c00240e783c63232072c3ab1e01035e20281e6815719242cf40a98ce619d45be407f899e159203ec5431f6501b63438f3106a63cf2034c865079d019e1d189f880c716dc0cf405d8462176202bc64b002d015636586c9092e127c019c0df013900c63458f0c8027192c57540118d0219cc1b9400f8c920a4c756400d830a05fc0c78eea8017016c2228b0a800f001c6ad82ed1a99001e17782e91a9500161358c28800300040098010800716340e8400199b619446658cdb0002000c42480011d2e31cc001805f00ba32fc1b8817b1f1a20ba001c00100c2017c02e8ef71fd600040018e9718e6017465f817b1f1a2082001ce9718e6017c663805d000632fc06b8ccc80033a5c639806d000a0004663863d001a11640608cc9001e0c4c6d68ccd1cea1bec151816d00aa035c65f4001800a3a5c639800100da1d742168cd10016335425184a719a633641eb841f0f2a1c1400382b7198a00cc033806b000605b40b140079d2e31cc03f80570f02001c001400b8c66019c60e400580da018c663803106220adc662800500ce33440cb905a800b3a5c639806d000600140b68c9f06d2002c66640679d2e31cc0198a4719a6128c82c40639d2e31cc036800d08b20304664800f062636b46668e750df6040474b8c73054601a40b6803500aa333c21b817c801b3a5c639806d017e00343a38cd1032e4162006cc4d0019015e10d821d029500c6036875d002703ac82d400786d2418a002c05d019a330c031903f199618cc66a806d001e065c0a7800d19a233643c98e39000e00c400280331cf2331415b8cc6800f0004036850d0a1e05940cc8cd6800740fc665863319aa01b4031800f032e334465f876b0006145466c814f00be331c0038ed480071dac65f903f199618cc66a806d00c6003c0cb8cd10152000c66c814f00be331c0099061083d000e3b58cbf207e332c3198cd500da018c007819719a214443c887951b8e1c140018ebc801f31cc81f8ccb0c663354000806d06220c3c6638cc91b5a1d343ca800f19a2107c210800707a614340b68ccf02ca11040be400f98e640fc6658311198e0c3c6648dad1cea1bec1898ccd0c663354007805502da01ac01a906c80ab0004036863702c9003e65f903f19960c44663830f199236b473a86fb0e92371c1898ccd02f62024001c00300d5002e0058cc7207e332c02e8ed50e9a1e54193800d80da030c3198cd5207e332c0cb80c119a2128c834400ba07e332c3198cd500da017c188814f188d0006033800f00aa331c0008cd100ae32fc005807d001a33341898317199633243298dad19aa1d343ca8c490f86334c2ea8cce80fb003c02a8cc700ae32fc07680a9207e332c187815101ce3322005c0ab1982002c66c859319a615fc007800107b63342007c055198e002c66c800119a2015c65f806d0a1a144c66b807d0c6640fc0078cd5199602fc2f5830f0ba633246d6838901fd01f60008cd100aa077c6634055801633640338315199201f41888ccb207e015c65f80550632333410c871b037603fc05f80ed00da039466181710a1a176a07fc0ab19820004668857f0b260b4466940e580ce0c54664807d0622332c81f8057197e015418c8ccd04321c6c0dd80bf001633640558cc10002334407f850d0a26335c2f680e51b6a334c2bf82d081ff3a5c63980670622332c81f8057197e) (ReplayFast.packedGroup 6 0x4060a8810080b301647534a958f4e141a51fc6bb147d291e6c19000947f1a14272c4e509c600aa51ec54d12690f6666e83d919be11ec69641718c9605c251cc0fb1de528d630182250bf10e561478360820708a41ca8102945b16fc50f405b80b6010464a4a258396173c5fa490b8742242a50cc4dd0a6d28361d586ea93ff0eac4ce49ed93da27fc45e8543116527fe2a2855114e927b64588a5f0a9629a23c1cd870f0526263288d6892cb1914197492f8b4217142cd41ff83fe081c2d38dd091d31a141ae80fb18511c363868ee116ee141246ec6770d0218ea46dc49d1722125a46ac0770895234e26d813a91572e0c33f8ba090ff15cc06b48658ae62faa3fbc7f70fe521262588656908715a480a452582b61492417c5cb209d20ae0848f3e9043057c083442183661082409cb091025205e1428291005507860f0808690271aa471b8bb8901313545fb47f785e234623efc7df196204440878a1a8fbf237443f811511591f4e34083431f711f4642a82be8f8706d4518466f8cee19bc33e868320dd1ee61d483a513e91ede340867710fa18ea0e7c1cf0b391e9e08f812f005503f61a180fc82df11940b74241819209023b5c5a11f911d1e012876a8043185c01044b38ada12ca043c215010d1bf62b986fc8df71b8437d44c58dc21d1a0ccc4c503310e0e02d838283bf1a940ef447d8b5e11f23d2c55f105510c63528430890f128c243405f80be3e523d0c55b176d1e662d18b62854b07e415242cd83e20b323cac4d50fa5089e1138e2a8f27037c679479189ba3c4a3c1ce07151d1e061a18b988ef31a1c798449b8ade126a3b5c01917c51d9e00c8782835b16ac0d647658682409a1f3c3dd07ce14223b1c0db16fd1d4626a87691eea0742395c04d1bfd08ae09d813f009e2fa20fbc247078d000e11580f703ee000a392c13502462f2a382c5ab0c8e12fc5f8465587e6153464145238b6204ac2b98bb2897712bc32b42fb8b76205a01dc03b146a148c51287050caa28fc01d8a350a4628942dd84bb141a1c9451e869d0e561fec38587f305f630e23a5c3f11ca51d261968f048e7f114c3cb845081d713245d580ea8cab38b451e42fb8fd20eb401d8a350bc60bec11a86550e630ca41e3472b8d661c9639f8a3c89771a1c01d8a35096217846ed87cd0976195436a47058a8e152451f8c13115503b611280ec8dfb04bc20685068bd30acc13e4523947a10bc0f189ec85f70cac51c403b807617dc51f41818d162dca0bfc6050c3d00ee01d85b50d0e1a6437e89ed02fe17b4112825305f61c140a38523144a379439281910a323f4c3988bc50f6e3c8c0c08a188a470bec382817f04a624bc11a89ed0d0e00ec2da85c3145a3d9439884cd1fa628644ff8d3d02120b4a17dc6fd115605fc12d8253007608942f489ed1086152c2a88a251432172469e84d50e720fec06087d307722b645dc417f8dfa22ac17d87050d6205fc0c68d2285f71bf4421803b0a460b3c4f686870b6a051c117872b0e62170c512816505f603d45e28a188e6324bc5168f651fa627fc79186648e5700ec11788430dfa148c16789ed09921c942e1815f145a133450c8eed0fa604ea392ca2502ca132c26780f514322f145164523807614fc3828523144a14fc382814705f61caa382c9ed0e0a28f4322885914711c164f6803b0b6a1c9237ec57900761bf451285cb0b921a6434385b510861b8412c82cf125e210c1e583cf075a0c9437583ab13110b3e37085ad059e2e5237ec7051432096417d81471b110bee3708543099600ec2da86fd05f51c9661c83ad1dde0dc238dc3fb0a051c162b7884309351a7e34f86b28ccb06cc33247038b5a37b230cc4cd1a32161c0848b0280771b8401d44bb947a191438d4483885e36ca03fc2930e4500ee3818a3f00fe14fc3928e570fe61c1451c803b141a3fec395403b8c321c9403f853f0e0628fc72b87f90dee195c18e8e5d00fe120c34985ab0e4a14fc3818a3f1cae1ddc343803b0d69120e2d58e730e4a186403f853f0e0628fc72b87f3090622ac4218a190e6224bc09f8181022200ec7918ba5173612ec38f47318c321c9403f853f0e0628fc72b87f90dee195c18e8e5c8e4b1c0c51f807f0a7e28f424188ab0c8a15842b68a39144a286400787e90e4a24bc2d68f0704a611045ee880b16e91cae2b68a188e0715dc03f46318d163d7203fc731147a120c4558747125e18c434c87490bfa07742fc870314721d2c395807f0a9628943a6c42f0d4a1354299407f945a22ac49786990e9228e43a5884316ae395c791807f0a063bb4027818f059a360474a839f097a396a03fc68309aa01fc512474b8d3224bc4558a19027e15440888b571cae2ea437c803b0fe6197c50687d71b891d262d485a1143228b42a884cd02221be2318c631147e19143828a388e8f16b4680473f8c8a1fa451c472b97d205e45b144838906096460c44838c321b442d485ad0b5628644978a0d04b21a2c1e7831d065226241d585d3090609fc1f883f30bbe28e230cc61904b2186425786008c33186450c85a916b900ee01d892f07561b4c32589888c3322ac25784e90d161cac2fc85fb0b5a168411a892f027e28b408882d313fe1cfc68a85bf144a28f421785351eca186239fc5510e6318bc51f472b8a7e22ac2bb8561147e2894395872504a6)) (q (ReplayFast.packedGroup 6 0x19ae1dc832720750e76353801f073a0ac45f2866b193e1c921cec153003e2c3c7e882b10d4e1a1c5f28c9f193232341ce8a2b13f62c0e26785bf17090e767e8868707520e742a588ed117e199626785bf0cc90e767e8839d075a2e341be8b0311d90e767e8869b1ff2051c1be88ed117e16fc0d9839c99331a9c1588be5193e3f441898e6d191a32644538a1513f6132c1d28bee9933329464c4cad86fa235a652c54b0a86235a64cc3a906fa2e4c46b4c8d92562e7e1be8878961f007c335c6a705620bec12c8be51fc615e403b867f0cf219ac162872b03512c1e1fd87a68627168435d86930ada2fac5e2822b01ee2c3c07c42fb86863cea0a9c153003e1a6434386e104a60f2c1e783ad07660ee41dd8329155a2fcc4e88f0707462c1a0dac579059d054e00f8b9517120c4c1dd832d0182039621681e2803f0bec0728b31003e28c47e881530369007e3538e05066e380c00f87f505621e741b98377086231c25b9c077025615cc64e42fb81ca0bec70283370d2a1a1c7018b690fea04243ce813717ca274457b8185173e2c4c3548b730746005c5564b7389be2dcc36a84cd1f422c942da86bb0b4e3a042cb4b9f91f61e3e67382f119490bee3c782fb141328dc421c37d11f50bee105878f173e039417d872591c60df451042fb97ca1c9415886a70d36210c4fd85bb03fe0e8c4c283290486205c1a189ad06ee0eb407a82fb180e12c411a8c1b1411210e4218b8d86fa22fa421c3a103fd1e3e5cf80e50d5a1e3c2a3815317191e3e1268153155a28dc03b83a103fe210c58946138d261aec803878e83ff16ec3438c8c82a70ac4353824d00ee3d8416283291fc619fc33c86810cd6184c00883770f1e3c6c0a9812703fd325609183d2973f03947e981ab07661d0419f8fd1146e2c942dc86b106fa3e8447d879b173e2f1c58947258a9a154c2a388d711c616c43928378971b408c3b48b128e4b1c945ff40e5993203947e88b3081cb32640728fd112d5039664c86b10d5a1a1c64a8b6908ba2ef413f8cad13a23f4c60f80f705960f5c0728e2715a23e842da85b9164a16942718b8c995b117414a8b690d2a0cfc35e86a705620ddc3b38463179620047884c958d620cfc3438fd1146e0ecc1be83a911f62e7c64a8b12994b16ec7d04c9992da2cf435382b117ca327c64c8aae993f0cdc7018f4107ad326601d868706fa23f419883a505621a9c03b8f61058a0ca413f86b51bd20d5c08a87750cfe19e4335878f0dfa2be264bc1090afd1e063c08ce0992b16ec646c6d51f410de6158837887af2f9c3fa411d977a0ce46e68287052a2dac34a86bd06be323460483d7024a047463b4c8d86be4032643c6d10a0512ee61c87f90b6a1bdc25d8f069907137c6044c8184b6384263bc3391b9a0a5439b8bbd18eb03dc09e4c7387e20424376465b8b66196a3f1c2230fc609722c6c4d50b521632404c5591011163669e85590b1931762e18a18989f16ac3014c4d865231263708dd4859f094c16784c4988f0a042bf447b865a0c9c0604479968a0c1223ac17b02e632221edc5b1178a141426d8bb687b30f640bd83db08f211d423d8c76976f2edc1024c43997605ec6994861845a14f205ac2c1016a0b1206ec0dd01450f4e43083d29883218479c4a3f90c228fa272c86109c905464308150952b218454a472b90c21caa474c86111d1205e43088168f4f21843d3481390c2204a3e9c8610fa51c964308724859f218416742e990c20ba2132c86104c905f6430817c86bf21841af4bcb90c22f2a604c86118110f5e43083d6884721842114c2990c230a25edc86117b52ee64308bb88d9f21843674bd790c22f5a5b2c86116c9036643080d8855721841554b8f90c22e3a192c861064930de4308f9e986321847b1425790c2095a616c8611d151e464308790985721846dd471f90c21c7a585c86116152d464308b5084f7218413d4b0990c22c22260c86109812f9e4308be6983b21846c04c1990c23a52041c861010530564308e329803218472d4bfb90c2310a5fac8611859126e430849a968b21845a249bf90c226fa3cec8610f39030643080c097e721846c5402b90c200aa4f2c8611b051f7679b87be8cb7218404d8c1b1d52203474682048cab19144f2461f87e6195432d865d0fba187a5f8cffb1e592fbe2a886308617192c04d830a97c71c2c7854bcf8b6a3c1a5e6c55f17892efe08e846390c2118a5dbced1040d2eae43090430056360c5d4c3ff0b6d2d7e430813316bd2e9607a8164802b00540b243db87b631d2430cf8910c12e8664c81891a452e6e1be803a973305ec0bb8ca69727132c0c04b918dc234aa5c4c6e11cb92e161d28664970316e430c4b7d899a18c25bbc5a3177d2dc604d864b06192dbe09b8d970dd92d662d48b5896db406c4c283ab1255291e1d183a5123507ce2b9813103e62fec3418b6d148d19be18b866e8a2705ac2894a478dfa3d8c1fd8a4696db0cec5fd4b638c8e10442d78eb2820b04147a34b5d881615c46f786c90d962fba5a4c5b10a152c8e33986750ae22df2477c8ef137a150c4d9401f804e007c701879d0fe928b643e8306817302e45168a28933b25f41d0899c8abb0214000407b80f61572581c1b3071d2bae1d9887c95bf1a243458afa882b15b42d4850a87a7360c284405987a601620a8c4151701) (q (ReplayFast.packedGroup 6 0xaae21782aa95cb15342a38ae49c73150c5364575887a15d271bc45108a610a420c4e3380360a147b949cf939e0b1a078cfd901e1354645a855114c1053e0a785b91e851f162b487c482f33eb40bc844e934b40846a84947928e245c1d289a4928f0eac1d1894699ab2a042a68a648a5b14b466a4e2b820608a40a2835c96df04dc5b7835d1c4f10341fd8b5093bb27741d183a112ed27764c683a713b93846352842f0ab613542c08bfe9bff04cc14a82871bfd162e31e8fad0b15381e1af85808dbb1a0c19e86dc826737341b0813316a127ee118822d0a69162e2cb86750b1526165f789fb074626126ffcb5116be0d72690c2491a4137ce73488ae92a715444a94def81760b746f6c3b716a925e61d583a512f137562b98be89b931ac43438dc7822a0ea435a8cdf1bd23fc20dfc6a5037d339e5228ce69b77404448e4db5874e0eac48e4db38d3629c22c6c5c30b19368e1be88b8952b2a541834d7f803e2a1a684cd7f1a11367e6608bc48a2716c43b4812b049a081c28982008b97172c2c64d978b7e0d726c0c1150001316662c841b099604544f1425181760edc12841cb89ca072c5594cd787560e9c48f4bef87420e9c4d1440188023ae241fc0f90279105e024804d040d052613280710589007e00f814917de102c797823f082e2164316883f144622a42a58a9b03fe28ca54dc40b153508fe14b823e97df0df45f749fd990e27f42814bef97de052400f88590c5a240254dc56d1e3a321c4fec4d909b635a24dac56d059d23063238b630246095a316c40b00ee15cc3c6860d09b2375a20bc6a909aa102c2ad87a12052375c78e86d10b621a0431684171a020dd20a4c01f1fb6052401d483f9a12261c1d583a3125a20fc4fe414986fa007c0a488c1074e0e8442c89b49183052454d8d8111b22b8c3358af119ae07fa0a4c14907420e9c00f8859118236441d483a7122e06d46bf4d918526362a0a4ca9b1b020524335890082932a6c6c0814919ae150c58641499b022a6c34c8b1902922cda6c5c3291c45362626585431b1231643028f689b131a1c7ff4a9b90b2007a4dac9b505262a6a6c1c3291711230644982931181356e35486471ab6095c0af8c5c900f210412b47dd900e3eb43ee4d81803e360414b8bef007536065f787f5007534264c383a3075627f400b892c953719242ef840f1a122a6a460c6490bbe103c68488c09aff0e9c1d083a9134a005c48b4bef803e2fbc6bc837d120135e630583789ad30a64144802a9a4727946914d5b880e12fc3828dcf0891352e12c81a89a572f746a584411a55353607d8ebe9a573ab436886c917ba34ac3014d4b9d5a1b443648bdd0c0610d47744c878b7a177c33f8c86847f16f411f860d0c1e16fa5f6c4c117da1132684c6491dbe31e4684867301f934b605880bf098d145e28b85bc9a5710dc7744d29989637cc26346ff8ac21bfa691c7a71ea134862e385fe905f13542ac882e9a031ce42ad85a31a0214da68ac54d0a862b02684cc1516ca18aa682c40b0ae618b2680c2310f9533d62b48d0899630eec6584cc38776330a54cca970a8e2a62679cfab12a52fb68108498882f03d409d804d082d2a567e583088c5b3c7c315867f0c1e2a5220bc5df0c5a105c5b24b1b88222fb45c1431f9a8235e46ab8d6b1ac62c6c18f4ca59d6200aa550caa10a9622fa2c7cca50b1e2b82678c879119a02144484ce79c6200fc2294ce399c62b8c2a588d899c715442a188e499bf0ea408a818099bb154c66dc54711c933666f38b1499af151c2a68ae2960f15cc5e28b0717d107a61d581e899ab23cc2a688d699a70fec58546d38b421b4a668cde506e11fbe3f7844c999f00640504ccd9dc612ac6604ccb83220dc2664c2450b4e070c72445d589ba1752663c73d027506ee2b78259037533162b981a2998709141e54cc189ae168c65fc1cf01ee167265bc8df06fa02e2659c6930d76135c3424519881a1464229474f8d2627945eb4041881a114c020850a8a3301042834517857211320a4c5bb0d0e1ae436b86eb1bc61ed4383820f03b6132c74d84d10a2e14640a48dc90e9d03c60788aee9963055c1b843678d060d9c29e4caf866e059407a835c8b7f04e42df4c9f8b5e326664685050a060ffc3d34c8d8b5e13644f287a70826142a048c091018118d633f86350a791cf639e85049143228444f854b141d22862a185511141184e26b8612803f191400f4bef82b615a403b830f00e6405412380c108563dec4df8fd6971b0fec015466397e6198c0604b6789962fba0eac0f703a9210e5f28c9e873b0cfc1d98f671fa5054e2d88683161210345b3401f82a6007c5c68843191a23ec64c85a90e722ffc1fd839d024a0f5a64cc8fb0ac20764354837d146e0cdc3fa820d1c062da468f828706be2744013815f01fa108c1d58c5d17722ab42da8b25075a1082646c153003e158403b825920292e360a9801f108625ac587c561059d210e10581528fbb170c7f447979002113a2dfc12500550e761be8a3682a70e74589815312d6007c343866b11f61e5c59284cf0b7e0df451b8b6913a20eac7cd86d7170a0eb438487dd15591e5e589866b11f6152c4218a3716d227441d5879715ee28ae26586308f2f380c2b6812517d20fec1eb466b84b215e403b81a702ae19ac5f98b7b1fae18043f784250f2d) (ReplayFast.packedGroup 6 0x37445ca430184ae1b0c370877b0d22103c2628c150c523afc78b803f01420c0416183470b2209d255cc6e10ef60064013874718b22f4405087031e0e15841a34989882e337c42281ff003e34241498f2f018a0ca4205845b030a0b0c22284430a2f193c4c4441799be211402085171572211420b4c5984a616b478b80f70405041636886c30d0a03e40824ab999be21140078ab898470e9c5d9c3a106fa221255cc1ff0082005c00f89dc8a2f337c4228a9b0a2d268e65a8d68922b018c2d9819e8f2704ac2d882008e671ccc4a283ab13451cce1d183a5122918465b58016847f192c3c941ff99be08fc0ff8579108a0b3c02041ff8e6608fc66f801f0d0e184402081ff14ca2a044f580770d6a1ebc55c8db314e2362460686d10212018a55cc23f003e07fc03b86110082337c2b48ab914b2191c12b811b19392ae600f81ff15021ccc532868719be1ad43d78cd5047e3d2411a8bb283ff007c3998cdf0c22010411f8ad3001e01dc4bc87e90d0e1ad43d781ff150629cc6068109033d07fe00f89c314be07fc5304733847e337c2918d051572010211fc01f0c222f7c3088041047e337c54d8416847f007c3088bdf0d0e007c11f861119be1fa445a8a6d18b237f42da8f49046a01044bc8c23196e210412b81410d923be43994c5993be30c61be88ae98472b4c66f48b5916a0df44f34611908a337a11fc01f047e18445efcda313d5184666f823f0a2f102c5ee804112f216c414483d3024635a4214860b13ca0fbc460861108ce3dac3648d290a2d1846305829d0a2f145c31e423f847e337a125c42f0d4a1eb45ef40238496008a031c24d00c51556308842907f2138c2aa4bdf8dba37341ae82951c0d230e4618dff171212fc21483f91fe52efe0578cc8833f093475b819f014205ac70986cb1e8d2ece03b8569175a069c733810902b2095c5ef86c907e20f3c2278453064e065a55cc57302621b445d948c7918e152c55c40618ad201dc5bd8fd70f8a01845b3cc31004a118a59ec57904b22e4403b812c93fb08c460b48c38b5a094c5c48b951bfe0ca41968027003a19340508b9d1ca2080a422c2971b9a20de340833b067a305471e44178b5a1fa41298b89082e3ab410c83011186080c07b8140882f2dd420b82ff85fe308a262cf070882131211fc40b047d20d62b68be917d6135c3b58d9f07f611aa3a6c55b0e991e4e147832916d6300c3db83068dff2efc5de448384b22e44096c169045a069a054c2950259010602080a9003e27aa054c041003e02a40078db509061e4c05486ff00822a6c00f891d12f220dc4fe46ff8c161a4437f85610d4a10bc0df88350f5a0ae460a8ead09c21b0c422868493fb278444c8b6713c520de2bc807713f902a641b804180820ea4054884b015201041d383a9003e316448b40a980820e9c1d4801f167a02a267cc579178502a632283a9003e24ea020c0410c8a39c43c9801f15362a1a020c6451ce21e4c2b684830b52010400f8cf9203a15b43498e090c16386c054806499f339c43c9856d090616a45e149fd84b2352c733814292f30a6410c41ad8dc209640d6491f92f2241c1d1891e8f2700ec3c98483003e27f467c840b1d0e368a4fec79319f2391c8198cf90f263dac36890290816120c00f8e8713fa14fc1be88b303fe22d267cc01f0f2619142418cf9080a3a1c1974cf98d62007c3c98645090624ec1be8d5106520cb40518a7f132e295c45b8085096215cc67c4d518c8a007c53f8a57116e12c42b9898898b301fc74547938f2600ea41bc645003e27a23c9c645106e0ea462c87931a1201fc4b54c59906e0ea4322801f0f263424745896a8f2720dc1d383a90c8a120c00f8793167b003c48448378906007c59e883714ca24f466a837d022a22e462c841b00ee15a481e48378906007c41b89c30c7e29b66a8854d0aa622c24e1c9c31c72298241bc483003e371c1f88a6d126a36ec31f8837126d29b66e383f10906007c1be8e890c7e29b2744ce89116129b659e801f14d9371e59e8483003e2f7413f8dc71d1a36ea6e3c37d0d0e371c4588e8d8c7e29b259ecb3d003e19142418793865e18fc3c94e8b85263d3c0628c358652215461a4e89822a106a743c57316f52c6e3238b1a9ce7279c2a689e08907120c66f8e731d0e40cc01d4e87803e3a1c5698a8c9d0f2a6c00f8a8314e63a162a381fe9ce7120c7398e851d0d261e49683ab130d3a1e00f8db59b6a25da742c01f1d030ea47ea4e73807639c666f8e7115a6007c5464e71803e337c49f801f14ce29cc2a18c5883b704540ed4dc98a9a150c50f4a6d94ce24fc34386d70e0e045462c81db0a9a29b262cc6870dae1c1c62c81151b8e0fc40ed827f17ba29c266fc645003e2a223c9ca63127639c466f8a6e89071e4c2418c4d003e25924aac95503b6257a241c4830f273cbc3c98f4e89071ac46e48e730c8a007c54384d50ab610bc3a68633090636842d18e109ce700ec322801f12da0ea453f81ff14dd120e21786a503be3ec4241863d1d56129c1178b7902aa205c7114dc98076191400f832f14c624ec7398dc899bf132c66f4e73865209fc7114e7194c6150c5374e698d3629ba733c1a901ea069a72ec01f0c8a298a72dc55b1769394e20284a09c9b1034026850a9c7f279438d813b00560fec1e9471b8ae614142b9871b0f4d)))) (q (q (ReplayFast.packedGroup 6 0x115e46b83d915750226045845708660adc0444a47991e1dc220fca47083e252a653c69919471fbc5ab4c9b84620ef2648d04906e5323e60b8e1489eb1a1c27a8e569903320429e44ab89563d342e7c5cf0181320e6e682c506760ad2640c1950a6531ee6e587b1078d31d628a8ba1056931c654a825d0f3d2e2e3d88dcb1c2911be5c5802708dd07866b68d431aca35cc68b81e119f931566f58c830055310e46f8d7c85a332ec0c48c430322351a094c129193909e661b86bd0d2a09e462a8ded05a1316616687be986f0ce46e98def05a130261638ab9139e14543708ba098073f4c1d98cd097fb119c0604bd1893229741ec88bc846f029c11b4bcb82ea0f3c152839306092e865b083c68b6f310c20b446d97d2140c2db846d0d96372c1e74b9d96a2365a5ccc5af093d2e0e15d8ef696cf0a8c3ed80cd19d1194e3298d54954f32e46ba8d3f1a5e2a9c82347718dbe0f3a027c04f107d17ce2f9877096cb32ac6548e7d191d031e0638e4a95bf2e645d04785851e02a40b6834b0672094439b81691d062b7c3c28700900336cc5ab4337866e310a096c12d07950836701820d18ea3f4a27ac7f305e21ddc27a88010d692d8605880bb04b91dce1bf87870eda32443b98c9a96931a5419c8a3e866f059c19b85e0961f33f46b282411ad92b7e65d87db19f92ae616385150791118e1e787e3079100be653802f18f50ffe3708c80843716bc0e485b70a0a0ffc092821b08c5145e28b8d6d0ca635ea526c5f11739219e6fd8f148f6302fc763478984621e2402e428d851a195a36ec0e9098d17866e6835d009a36aa25ac42f0d4a1b7429c8dcd06ba1384651420f9c0604244ba8b01008a132c07b8fd303022ada02cc1f31602132c43384f10f621eac17886ef0f6a1f340c08ab708ba09fc34e85bb180a18942f08f830bc6083c25a805883030e940c0484390860d823eec5610fb901260248e9881bf0d1c2fd4049882216bc3238df1159e01241e98d1b013a02cc06f84711bb9292e5f587dc9293135c4a483df0b39071e23281c70055079e0f38b5694871a6c2a38b569483290c5248a4b0c3e2902507cff514c527fe4f089e70c3e277a108c4b1206a3c2c32b82111cc1268e2d190289327372450785471425263668d8c8d170526262088b7692b3192c2608496868b0d1416b8951873e3d6c168494989ae2ff4771494387e204245a4487590e6150c43a487790ee151c43a4933913e1534452491988ca167248ac13502462d92009cea91856004a484c00f052619247e28306905f16a4814478d931e34644c942a1854225b23aac6770dba109c5a8431186220ad23a3c9e505ae1d52381c0bf186d086e341821a8dff0ce437f466f8b42348231ac6730c690d9e33b83668c3f153430f4477874e11da2e5c82f0b95196637087028b4b0e8c66b44fb89f635320ddc6e1037505be2d2816e8c1b009c3a344018c1a100231bc68715bd0e4e1c9866e88fb136423e41e78cb2079a022c3371a3d002e022800a81e703cc31b42ef8c8e0bba173c4dd05cd155e7738b6084cb338c2ab40b7816e09943c68b691c0a3f443f747b799e615342a389508bd704a448a426584ca1e3410585ea8f1b1edc3c680b71332230e1d18a4c9087013c3e4480190020e944ff480192860e8c486426584ca20020b3d0191eaa059a400c0b70f1a1edc40047ef8fde0eac1d18948900320041d583a3126520064c683a512111fbe4d383a512311ede3c683391c3a1edc46180168f6f02dc3c68fd1127e0eac4cc478d851e300c11f81330b0310a47f6423f96d60ca4601828f047e16022f5c6a7066e0ac4701837306ee048463842a18082253c5f889588337300c1ca8b6b051e0ca4150887d0cde0afc0cd83c6828b330423580bd028a33322c8c3230581160e02784188b030b243db88551c5102de42280b689df067c78e406380ee018a0ffc69903fd139e35d84dd181113162df8be706c1086e19d85bf04362d4205bc265016d105e6b287871ab10c0619b86a705620dcc1bb822d195d02de05b8041082e1a6405483490852009c03b841d0d2a1a1c36a8b570fc214fc227845107e20c0433b86a51b9a120c13f8dbf01e1105e05b8416886b18143408eff0c41105e02086ad0ef214fc12589ec86932d445b34301895e10d432b87ad063a388c7f68c2884cb1a9c158884283ff01045ab40b78392010405b82770a7e1de205bc1c900821a645ab853f03fe37341ae82870b7e0fec05b41ff9c4e0cec05b850683931a0c26d84d908c5067e20683fb0b7e279437340b7824a04e45f485bf13ca2f2c21483ef053a112203cc42f0d4a13542c08bb48083337c422804100f201dc0a481b5016d05261498329059102de03c8cdf108a0104126807703fe007c00b8d090fd225e4569819f0236095c3648e13079e0f2c70c8e4e80f3337c4228041131216b4370807918fa19e43964079882e1ab466f884500822624587801f15361aac12985ad1572095c2c1830100f207240a48289069202da0a4c6e10ef616f4132867f0c1a01c43c681490fde3c1a0a4c5eb1f6a218a05bc69105120a643138a3e80f3337c422804113122a6c20b8b0f003e1b8435686ab157216b4129858306021dec26280b709de095c361807902921a4414c89a316ea200427344c599be211402089890b5a2a6c1298ab90b06) (ReplayFast.packedGroup 6 0x34452380c1100a119c2ce40d1848a2f841188e14806b016c0448b6f032615f46fa8671051e0a5c1938c3f0dbe059c3ce832d057a1a5401a83d080d729c4540878f14c900d602d8b6f0afa37d46dc8e2d0d5a0adc15e834b048a3854114814f01fe10c41ee843b07021ba43808457054601ac06880351ae9115e3b98caa886337d46dc86730ce219d471686df0d5a0adc14a834b086216cc1fc8641040610de24583ee886303fc17f87c887a3305c0608c21078b10940cb864c8327016c044879d02420cb419382bd084e09840c9844f08a20fe426380bd094e2c9a130c5d517fa1e420c9c05b01120adc3ce826103250bae5968b390b722b02130cdf7086232ba0c9c05b01121e7414a842702420c9c15e8359052e0a3c34a841d032602f43d881d7032e0bfc130864d1841098636583c50405065e1fc84c10899064e02d8df7056e10c41968327057a0c7434a80c1048a064c56f89008327107429f84270a4e0f8422684af07a2395c5a1408980b60cb419382bd02120a1c14b828f052a029c1308be7173a1d9c07d80f701120bac0c987bf090a0eb41df871f032e12a421684ad096e12343178df5086e1a5c24c814f01fe23d427a88e3180a115a246c57d01ce22e20c9c2eb011209842468e2d1716064a246c05b187e0bac1308be7051e0a5c3b38287052a2e7415b82bd069615f408086390b6d0bae02d826117ce03dc193832d011210ac0608485187e10bc6fb828f052e1d9c1438295173a0adc15e834b05d6105c246436f86de2a2a246cca90b6d0bae02d826117ce03dc193832d011210ac0608485085e0a1c14a8b9d052e37dc1ac828f0d2a0baa0e5c28f086a1bbc0e54485876e1efa175c2bd04fe0bac20bca8706df191454742eb8a7e18dc20e851b0c0a072c377862105071ccc3bc8a8a83971fe435b8e57083d022602d826117ce03dc14782970ece0a1c14a8b9d064e0af4084827f0d2a0dbc317844f08a20fc420c8485091a1304247808903960a0c3f287bf0466174425a8ca905d50dbe02d8261050e0a545ce828f082e15f436f836f01da0f2c63b878886df016c143829504c22e741478c7706dd13d63448893141a21ea1b7c05b050e0a541308b9d082e15f471686ad0a7e2f9c07b80fb051e0a5c3b382bd021209fc1a58b8b108611341f8836f096e212c27a82350c9e1d7a425c84b0e66106c57c484b8fde36fa421c4af06de12dc27a82350ebf053c421873314fe1d7c53148438d12251c6178a8089eb30fc05382b7057a13d446f87c987021ba43808b670ee62d9227ac14f01fd105e29f805b04c20a3c14b8287052a2e7415b81090ace18f420b83f118ee09fc175441780b60adc31e82bd089a0c745a184af00820fa672b83d197a61fe2175c2eb07a2107c20d8afe87a30bdc20d8e5c85ef212c1d28aac85d713d420f841b1b7e2bea130c05b057a0d6414a8695004e04f40e483fb04c218bc227842705d5098602d832705ee016c14a8027027a156c2b8832703920fec34a8359057a0bac22684fd0a7e0a5c14782610d7a2d546f6828309821932175c42920420fa435580890d09098615b863d047f32bc647405b84c20d846e6845d00b60b0411f8b71026628b211fc2c11b9a0cec3fa823f18e904ce3648bca80b7098434a83611b9a19f433b868106761fd4099805b0d0611741e8841705820bac2d38581056a145405d80bf078e1764402859885d7117413082c11b2a0f445b78dcd0cee37d420b87f502660d8408482eb0d2a0d846e6867d0cee1a0419d858100b5105e6e686771bea1fd4130869506c219f4340833b0266016c038833d0d06109c3aa853f05823fb415a851501760f1c0b182350a7a16d420b863980822a4220bc7bb16850f466e6867704c20d84340833b0fea04cc038868308ba118c3e486cb1c4e140c21f82c10c7231d2179cd33082e05dc6a3426195762dbc6e681330d2a0d8433e86770d020cec3fa805b15ea1174193832905b60aec1e88df50d0604241a5884302ce15f408082eb0b4e09840208a75117a29a43c78a8484c335646998d53082e09840bb8d771a8e408465c42eb995e04042be8d651aa62d0c40082eb05e5210e55d8b6f1b9a04cc34a83610cfa19dc340833b0fea016c57a8329064e0aec0388df50d06042422e84270eaa14fc22283ef118602d42ea8caf108532e6402859c996b131c2244abb8fea04cc0388abb1b9a0d8434a867d0cee1a0419d805b15ea11746fa8cb51686337459b4cb5995e32d45a14caf80822d0a5c1ccaf16852c463228a8695eb10a45c1413382660b22179cdb3131e1be426582f313752b0659c8ab513b20e8c6f147bb8d32376454141339b9a1fd419387bb0266160464148c388c2119c237484396861a6472b8b570fe60bc4461878c8f770c9c3fa87bb190520de24c83d91686152c2a98ac08f77373433b8df50fea32e41938dcb17f60d841c2823508ba0ca441b8cbb108618dc3dd857d0202114c25780b7083e30bc588896911f228ac57a47bb8cee1a0c3dd4cb98fea0c9c6418cb902ce32ec2be8cc981ce02dc45e4cbb8fea0c9c6418dcd06760cf42c084c499731fd41938c831b9a1a047a94cb5865232be3f78800995306145a14c8f8fde1de45a14abb9b9a0d843fa87550ab61f2246bc1fb0ea5007600e86810cee1a0c731853d1db2175c2d384651e8d)) (q (ReplayFast.packedGroup 6 0xf5c614879684d7049401a806b0602016c147853f09fe15c413583d1006a01ac02d8359052a0a3c04483bb077205941bb82b907ae07041f2819684d715c427c84fd09fe14fc092803500d60c0402d828f07a209aa1f6c94716ad02c615e83bf01610f4634b8279063f328c5a1426b80b60a3c14a80a5006a01ac18083590d2a02241dd8e2b02ca064c1bb82b7057210cc13580b104f3007c5a1426b9b960f0c3f381919a521132058c5d115be237c67f8cbd1a921ef46a24089992206441ba406b806a016c1ac82970d2a1aa403580450bc20ddc1ba82b705720ac42198cd8810f007c15189d880d700d402d8295050e156c26a806b1b96021c1dd80890846168c2eb408780b60d643548087050e05340444087856e342a035c125050e01ac1e786cb011101ae14a8287057a00ac02ec55b07f6109c227403580b60a3c02e80170162016c147828700ba2d7c035803506b20a5434a80870d76169c0e184e5032620141e387710f121aac73f8862810f02c40b3805d026e048402d828f050e2d7c0ec806b006a0d6434a85d104f218bc08086ab010e0fe413583d10a2a37440168e7f063e07e40a78d6b19f61b946b1431f8ba2053c18f43d187920f443608e7e810f1a5402d8287052e017401a806b051e04dc058816704f218bc08081210696021c28a8de11ba20344016864d11ae0f3c07386cb007e080a043c137020207641e381f103f20b840438d671aba1b9467b40878202174436c8d631ad635040438cfa87a316cc0ba83c703f2127a13cc0b100ba04dc02d828716be01ac01a81090a7e15f436f8df50ee22ae41e486750ce61a5c11a8445087e0eb41f7845504f2053c6034279963e2bc40a785848163016c147805d002e01ac05883d10c5e2d0a058c05d024209e42ea816300b60a54147828716be109c09b806b006a0a5c34a83ed0a6a06142d380410b6a17540588c61100a10c2058c5b50b4e1aec23285930c9a115c1de8753016233aa22bc041078e08d43dd43ed8b4e0a54147828706be04dc5af82970a7e01041f68c6110c620142da843196660f1a1f6c53f0082395c3f9846507061de41eecaaf0746274a1c1c04115ae3fec57e427980d60e0c3178b4300ba04dc02d829700d609fc536810904f10e0e035838307a3159c5a143838a7e016c02e813700d6042414b827f04f10a0e22282c684f3010414141cb9bb229fa035c05b00ba0a3c00b805b00ba1e740ef8035051e01ac2d384e3038615540c981f1078e1e241de83190b15064e631859880d701745b78e2d00b61e740ef83d080bb00d402d8359050e0a5c14a8695032609e409e80f700ba0e0c355806b1bce28fa035c05b050e0a3c61b806a838301542608237093101ae0c985d104f2017402d8359006a0a5409e80f707061aac14b8637020215f4084869508c61b0441f806b15ba35ac32881cb151501ae080857d00b60a1c63a8167052e0a3c1a5806b0fc6378458882f280d7016c080857d050e31d4147834b078e2d8461e80d100d607021c1c05b050e1b7c3b883c908c62ae46e58383073d017602d829504f204f407b8193006a0d6414783dd0e6e31ec23186cb0e3203b402e83c687bb09e40c98e2d07a304042be80350ba202dc56e8d6b0ca235f217bc42d089109e60c9803500b60d64143828f0392049426283fb05ee0f44317850317d21aac365827908c50f4617b85711686064c17b85710d5613f429f812500b60a1c26281c9006a0d6414783d119660fb40208cc10b2e0abc2da8b3287a309e41c0c041194d0bde71682dd816e2a42157c3c716aa2d8416e41b798b20f1a0c9c03500b60a3c0c981b718ed0a8e4b9890315fe2cb41d58b7c8507395c3f987d705e21a6453286f91a32197c3108b24836f016c14a828706be049426283fb0ab602242138be90d960f3c6e58dc31df5064e02d8295050e00d41ac8297051e1a541a584630d821b2c36f8089027a178431b8027032612d463a81b7144a1c642da8c0900ea09741e383ad1bc2185407c8697050601040fd428399520bca0fdc41f0dd5070614b8637051e072c14141b7827a009c23186df0d961b2463d8c0900ea3b940db81c108862b3a0e0c47111b506de2638ca90a2d064e01a84630dbe016c14b82870d96022431b83590bc20a5409e86c106be0a3c13f86950a7e06dc0c987190b6a148441f81c1181201d412e83c7075a07ec151841f0f061ae2151c2f720262a1a0fdc2970c6e0a3c0e587331f521baa0e0c03508c61b7c02d82870d96022414a813d0d2a0a3c14b83590bc2064c38c85b50d82148441f86050a3e03dc1af859d18f606dc29f80270c6e09fc23580b7083e1ad436b87290e16070416382af077a13041e3844d046a0fc42f1862314fd070636586c91dca111c22284a083270d7c63d84630dbe06dc29f86c10bae070421f853d0d4a064a0e0cc09058e18d462a41b7817602bc0e08ed70d4a10bc29e81b704620f1a0e0c53f058e10fc31e8193882e323a044c125098a0fec39c403580b60a3c0448017006903fe0e08484806b016c044879d16de0adc1968327057a0a5c1478695069630fc0c98167006a18bc08080090b6e03fc07388bd0c8a22da0e1c4e30b4e070c48c8bbe81ff09140fd87e5078a0302068c5d111be358c3c38d56806b064c02d80890f3a2dbc19683270afa37d433a80350b4e) (q (ReplayFast.packedGroup 6 0x1a546e687f508ba1a0c33e86770d020cec2778035107e01c416486951b9a1a040018683067611743fa84ef0cee19f401a883f00e2013c6fa831d064e00dc0b3805b01220efc60b80e7046217ec25788bd016e010413283e881230c9c37083cb04922fcc22940878aa2231a02dc7f50006117434a8dcd0d021a0c19d84ef0cee19f401a883f00e20c9c01b8047009e016c60b8c830fea059c0018dcd0cee37d43708fed087619bc6e78069816e2f4202dc7f50006117434a8dcd0d021a0c19d84ef0cee19f401a883f00e20c9c02783ff0dc20f2c2fa8249018211342168c82806f1fd42b0824b190500d61ff8b89065200763708b951712094c2d68831182e08a411882031c9e124c2ff400d8ac21d52001c00306ba19dc6fa833d00b60a3c701829516a21a0433e8683177a0a1c34a834b003a059c01a8de10f621e242c08515001a2dbc2be8101010e0b1c03a8037087a145a01bc03710c60f7c2328cb4806f374403483c3006e16cc6948516806f37447a38bb70ea60fe421b400d806a000c5de8e0300b60a3c1ae829516a20a1c6f085810a2a00743c481670cee37d4341834b0fc6040c00683e5096e00dc23186cb07ce030c080863905e500de15e80a7016204640208902801b000c1ae803502062ef470187e300b60a3c14a8b51050e37842c08515003a1e240b386771bea1a0c1a5809108c61b2c2cc80c30a0a0404068800d1dca00dc17980410546246a061c57d05060f4a048c05b052a000c7018bbd06ba2d4401a87b10b021f8c00e81670cee37d415e848d08fa389c035cc4b089900d60018e03003a059c1ae86771bea0cf402d828f052a2d443418bbd050e0d2c01a81d916de15f4080858100d60f9421282e1010e0f1c0a68245049e03042ec831b0b2e0ae40eb800d11be35c46b18d3101e63502043c327065a0adc15e80c1001a070c068406b8afa021c1e3814d048a093c170806b017e0c6c15c873f089e0fe4696406b820215f4060809101422edc23385970f52145a01ac0031c0600740b3835d0cee37d419e805b051e0a545a88683177a0a1c1a5803505b601ac2c082b5010e0f1c0a68f9701da14142cc810101a200347728caf03c1021e15e800d117101ae0018bbd00b60a3c00e835d0cee37d414a8b510d0614fc2be847d1c4e1424365814d07960cb415e8dcb098e1134214823e803b000c1ae833d00b60a3c701829516a219dc3418bbd052e1d54213806b01861ec40438125182e058c141801c824b19dc341823110c1030e02d8287051e0a5c14a80031c060d745de8b51067a1d5403586771bea14fc21386810d0609fc0618125017602fc1938163078e007429e823507e216d46578b430d32395c3f987d70c4a072a092c0c31bea156c31b853f056a086c19682bd04c204945db86cb079606dc11a804105d506de0db8b428437109c1e38283048a093c73188c3018106de72b87f30fae1a64213827f057a04945db85b316ae11bc73183f10c4a0f72092c42705fe0fe473184870899030e2138fb080d719dc340806b1bea109c0208fb106dd01ae33b868100d5021e3878319193614f2035cdf50a7e109c7d88c8e806b0c9c5d04003806a016c001812100d60ecc3a080ff036e0adc608406b806a01ac043801f060202267478b42810f00d47478003026e01ac2be8121010e19cc044408780b600d4001813700d60c04747857d0202021c14782871bc22d0c02d8297051e000c01a83011d1e04dc2be83bb077204841eb80910c9a059405283ad02020d6414a82870d2a0d2c06185a7147e1d4c1b582f281230fe426084492042109404884988187053c61c408782420a3c143834b1ae6021c16d8d9501763042043cd65010e1d843bf82a71a8607d44028de5161e0adc17940879da61c846d6837f1ab20ae4168406b806a3a3c105827900d6016c1438295006a000c043820b075a3a3c09b80c30cfe108c2da8ca918722d0a061c05b010e0a1c14a8035014a0d64061406b806a082c74782790a7e016c1438295006a021c105828f1d1e0d6414b80a500d6030e34a8150814b00b415e841c810f00d435480030242016c1ac8373056e0ae41e486c10862016c01a86a906b20dcc15b83c90d820ac41ba86950a7e147401a8e8f00b60a5c147827900d72d0c34c86b316ae1fcc3eb843507b9000e01a8e8f00b60d6414786950006011410685e101ee03ec03583010afa040406183bb010e1b4436586c5014a0f441bb40a5856e0ae41e78dcb0be61cfa043c05b051e00d4001820d06b2178402280f701f601ac06183bb1d1e04042be83010326021c05283770d2e0c7a052c5d100b60ae405240c39d1e04042be830100b60dc415b82b9078e0534076859904f2029619b8c42800700d402d8295050e04940528fd307660f5c0e483fb018610fc28180030845030e01a83b300b60a3c143855b18060adc15740a584d6086c135862f024a00d4035830100b60a541478287014a022433a8671086610fc1dd8de11c560db41b584570a0209e42d185d10d961b44317805b0d2a0d2c058846d079e1cec2f980c300ea20dc46f8aa70ca61e1c3b98d5f1a4a411c69d4457971a140a21fc12500b60f5c1fd85030d9605341e582b7199510ce01a806b024a09ac02d828f01120c0431783d08113016c1ac8089077605941bb82b7057210cc218c2870d2a) (ReplayFast.packedGroup 6 0xa403b8037003a01040278399075a0154022404f90b609cc1634045814e2cec2dd8b1c803b00740018c1316860074001800d1a3a2dac30886ff08ba09fc03b8e2d0852011429f844f07e2013c02ac9db075625d2027cdbf1681011600e80370006003468e8b6b0c221bfc22e8bbd067207cc084802900ee1e140ce804f075a2c040228b35180a2c5a027c39910b60f1a022cb3b12ea016458e401d806e000c0068d1d16d602a430886ff08ba094401383390e6e07440f980290d0e1ab405b86ab169200743db80f111de36f421a401d800607cc006861116d6347422e80a90dfe2ef4128802706721cdc0e88037016e1a6435680290d562d2408486b30fe61f5c178843512aa00744004037800600342b5811d195e000c2b5800d023a2dac05486110dfe11745de8251004e0ce439b81d1006e01145a1403788ca0fe401b8055076a30ca022c003001a047434c81f31a3a2dac30880350d661fcc1c18b57054200761d589d2801b000c0068e8f003a02a41a48be516850076001800d16d238140f980b7003e0112006c00d06520a3c048804e801b01ac001884501520d2403b800d025200740b781f30c5e02c4061806b000601dc02783271905013e035800301520d24014801d09ca01dc0068129004e0afc28a804e8187000c054834900d6211403b800d025200740b781f30c5e0244058c27f1686010434c8ca30fde01045078dbf15ae0fcc57e4091800602a41a4842700d601dc0068129003a05bc01484e506c2373433b85330a72024428a89fd057d02461c28c69078e0b9c193832d095501ae00180a9069201dc0068129003a05bc01484e5004e21140f9858103be38dc1ae8c5102f2073c25b86cb100a04b200ec003001a18bc0f980770252007414782dd15220104022c699006a328a00ec00d000602a41a4802900ee0d846e68581008a145415f83c1077e007409640459b9a0d8400180a9069200a40228329033604cc5ad82a5078d0116001807701520d240068dcd0b0219dc34183610c5e07cc4228129008a105c5c180351685011603b8427190214e46d087c4806b2cdc2a68afc801b000c0548349005201dc2b4800d09ca00d414780b102de01143c48e2b0f6212dc2cc83e507be1b2c0c84045800615ec01a828f0ad202c429f8381008a2d0a027c3c7029a07dc7cb8192808b013c0014035800602a41a48029001a139403b83611b9a23ac022816f033a01dc3d183c70d9632fc1f283df08ce01aa006c0030af607cc42286370ad214fc006828f016202441c083ad006902c605480770bd50246001800d051e15ec29f823f00060034027c0a90692013c2c0835c809f000c0548349085206741e382b70c79003600185690ba202a41a4802900ee373400680458b021454162400d800623ac1b081d51b9a02a41a48077001a02fc2128fed190500de1fc81c0806b107c56e80a6803b19dc34184270ad2320429c89fd18cd00360ce8195078e08cc23d400380061a5400e83951c060d841ae8bbd050e0a5433e8677001a013c5a88df50b0200d45a180410d320994651401d80060ffc3708695006e0a1c1478359003a011409082cf172a2e241298b5f0ac20ecc1dd83b9056e0af40b280c117e60ddc2128e5f0ce211340cb85c510621e2c6e88852808b0074747803706b20a5c147828700060ffc3708695046e034406180450c6e178402d83ad07760ee40608bf3012216ac0738c4f17620efc2da817d0b9212b401681e30932379c4748697016207ea073c01d0186000c01b8e8f050e0344147853f0ac2039c1078b1c81cf007c6534091803a030c02280030dc200dc1ac85e100b60ee41dd8bf307fe03047478297050e034414781af01221124215842d168602c613280b08123000c01b801d052e0a3c32686e106b2030c2f0805b01220f3c0168a4c812300dc14b80c300061b8400e83590bc2016c2b08301008a06bc1dc83bb17e60ffc060828f046e3a3c15e83bf089a12a4048890081a3013c10640c3800600dc143804e8163007c34c83ec80b70f2415b8370803b00dc14b828f050e000c1ff869500b60b3c5ca8b890b5a2d7c2bb8327057a007407f871f078a0e1a00ec01d0c72107202dc003006e0a1c027828f18ee000c370803700b60af41e483cf04460ef4778828f050e013c14b85f7052a04f434a80b11bce03e4355856101a22d0c061890081a312fc32685f28187145c2a88afc8163000c2fb82dc814f130c375405b806e000c143804f051e31dc02d409195be0f64568405b806e0a540018287009e04f407b828f0dc20d6402d83c9079e37841118ddf06320b1a02dc037052a000c143804f027a0d642f08297064e016c04880a7064e1b844fe83cb0bde1ffc5fd40a7804e1b84053824917e6114c2fc85ab0831029e07389008123000c2fb832707fe01a41248cc880d303045f9842d08a1016e01b829500060a1c027829700b615842fb8b430bee1aac09e86951bce010420e80f880b700dc14a8003050e013c09e828f0dc208dc1ac85e100b61ec41df8c17046201a42d0871880d3000c2fb82b7004e0a1c02782970dc23c9c2ff85ab08d206bc034405b8ac214fc143804f052e17dc31b8327051e04241ff86e1079609242f685f50be2030438c842d089a0fc405b841f08362b9c4ad8aed0cca2a72027c5a9033e07245d140378006))))) (q (q (q (ReplayFast.packedGroup 6 0x102c1348007000601040e181030a7e02aa01cc5b10dc2094c2b6813c8023135c5bb88050325001e004812d000e192479780c51dbe0ad413a8010800f00e4004812d000601040f083b907660eec003832d029203041738bf31e0e17141764007825a07841d98e2f0072002400180410d5a0b245c4803f000e225c05541e180122e540018039008205260c280ab8d0e395c6848810807300240968003008206d412680771c46052434c80150a7e02ac7338c5f0d92095a00ac2eb16ad002609680030d5a002400a83b30072182c5ee840b18f20b6c0ff8263025a00e400a83b30006182c63c82db03fe14fc0558242807304b400a83b30006010401c840b02063cbc0f04039825a00541d980090006010401c82210652061406e4221807204b400a83b300060104055832903c314fc06e4039801200e47118184807304b400a80030082088432482b5060d005601c81e104ce00e4205812d000601043438e570fe63cbc0e6801484cf00e42b98102807304b442c803884c735e40804039801200d401c812d00060104131832901ba120405b426386320b240ba8fbb0621096e01d8249875225c201cc12d0006010403b8149058a3fbc06e401d828606a200ac2db0da90026004853f0206002429f812d002a0ecc020801d0c161a9c6958c7919ce0efc12c8e2f000e35e43f5401d8012007400a8039025a002429f80ab877e01dc0d38369058900e6096801507661b8401c8649060e30ec3078287015500e6001812d001214fc00a8c49027e0ecc02086171c5e339c003904b00023444686803904c50056004853f020604b412d8b911d5a1b0c30586a70d2234ac6bc8249002a3fe212dc0091722007657e8551120100260e1801d0652002200ec01d0ac215e4096800300821a6405b82db16ad0076096800300820074110c3b301bb0b6c3bc401d80120374096800300822e4400e82df05c10076370833f183e216c139802506e22b1c1108758801304b434880090af2099c32482f5060e00746ce825b07723b7212dc6e1079a022c12485f104b63b12133c003025a099c1d982db03fd0c6616481751eb10026370812d0632192417a8307061a2154004872d050e0534055860f18750c66001804118920c461608ce704e60b82180c2bb034d05166cf8bc517d20f7c0a242ff84923f7214bc4d70b460a5a17ac6e11f6d0bce26b85b1040616740be8ee285db3744153cccf054d0bae00b869900760e9c12842e784a616b472441cd8d7a0cfc1d981cd016e19cc73240b7867e0ecc60f8273016d0b8609f8d651aa633f468b82ed20950b7637085a90bfe180c2ac834685b7247c2d283a912150b461a085e8802321f463c8edf18760042161c4d50abe1aa40ad87ca856b0ee41d98edc855f0ecc61d42a784a61c72151c14f1d210a5e2ab8192852b093480a428f848a3f72043c8c7010e150c4644287861a1d8c1e7412d825a09e61948908825b04b4001804104f20a1c0f0801713ba1de2143c279025a005c00189dd00821a1c35b86f7050e14fc4e18a6d049a01dc0d382c9058a056418e832d0eba195c21584af1fad0a1e13c812d002e000c4ee81fe84f30104001812d059e14fc4cc803b074e1de213ac40f07fa30b2135c329005909a62d880ab122a3dba128c9b7139a269c1d08eda849725ec1d189f080cf019c4c1423f810a260a11bce67208108ce4c083ab124d08b63dc8924841b248c7a589f283971b842fe83c70462176a096c12d0c923ca4062800f186904b610681cb025a270c5698cd484370724494420f83aa15440fbc1f707520e9c486412d83f6083429f8ce70396000c356812d06fa083c43688b1027e37cc6c0420f84b201dc5d68e6715a600dc00d8142825b14fc37089ed04b201dc096420d83f63a040ff41fb800600ea0fbc97d0756248a0f1c11503cd07060e089208397072c0f0c53f020507560ea83a9074e21a20eac881075621aa0e7c913074e24a20e4c3ab0391072e00180411cae072c3bc90310075072e3f98bbb075200ea0e4c3a91305070e205856d190d07061d583a912f50076370801c836f152478a419f802a379482f80bd08d6166a0cec0af04d1066e1f08178832f1a6c34f419589821282092c1251c1506461c48a450c0502466e980911b0905e6137880282df41442a9895282cf1a1c35a8b570f5e197434d84f114bd058e54b8655152505760208a8914ce2a0c30f8a5a826721dc2a98132827b2fcc30141338a962572024c989009104a67d38af2824b04942a9854711150496447854b137904862d984e508ca2acc4318a7903ea1ea46d7411d97262c7208cc1d302ba340a081c40b190d03fe58b8afb181a2cd2079c2f51351039e33a86e681a300ac1af80f50a6d00ce56780470066027424b80b31e69030e0988e0281771acc3f982f116322b5c7d98afc816f33441cd40b18066125a054ca990a86153454f40a784ea0b12048c0bb1ef901ae19282c280c32cbc0b44059976e028405781d6809f19d433983ee808b39ac183403785920c44162401d8d761b4a006c6891f49000e0018077001a15e41ff8259172231240d38327045a007480a80690cd50076001800d18922e44193857900ee09640d3822d0152120c5f98060801b000c03b800d16d61bfc014801d009e307a00ec00303e6003468e8c130c6e18445b586ff0672) (ReplayFast.packedGroup 6 0x3842004c02f006e020c19481e104e601dc15f824914b20a84004424983f609240178083065209cc03b82bf03a200dc34386d70e1612c45468fdf05522c1c16182a3029e0eb428742a19fbe0aa458382c284e707840e885531201074604183291c4607440fd802f01060ca4121834e83a300bc59b416f86523ef416482c102ea21541828aeb08b5029e1be88f48107078401b8693000600bc0fd80a705b608641d483a70aa6151c487886909aa01dc37e8eb1122e1a946c6805d0105029e0fd802f03c20df40b78547014e074413980870562296a139c237050226aa11bc6870d6a00346f4866106ae2964415800883a322bc464820b119d029e0b786870daa1f8415080a6833f135435487a502b609a437e842704e62ee2053c02f03f6078429f837d0d5a240467380a71106082c09240a78502029c0068133033e21b20b7c1fb005e07440b78a55045a2b320e8c02f12d207ec34381d1046e265411689ca846f0a0411b85d283a30df4343834f111e0a042e981d111e90a864248237863a388a106c18d030e07ba0f0c64503c200bc0fd83a912d2253c1d483a71cae1fec38587f90dee1fcc3938b4d206a212441985e51c810786322877883330a04805416f86fa232a01bc041000e05bc01b802f0d5a03c4507820b204500de32280370652083201bc16f000600bc01b81f70a9a086201bc02f006e07ec0b7820d063a06640f08a51157a08b6158808683331a1c35b86f70dde0664424896913660a042e9420d9c4600da0f0cd150a9a29541058acc833315341f98dc50a863a9430289bd132a0de44e5416f83f61de41d480070d320a8201bc02f000e00dc00f81fb02de06641d48b9e833314b43bc416f83f600bc3568199075205bc1be88710caa21ca0ccc6ad005e00dc00f87790202082c0c240f9803e1de201bc1fb005e000c003832f06fa29b44588655115d00be01b802f01a309643708ac700ee15e40d38b910e1e021e03b82c4806f00bc00f87f50dc200dc1948b4f07fe0f3c12183ad07660ee41dd8199097a021c01d837d0076065c37080a31b4e2d62051cce30ef101f634380d1114208b472b87f305e2083403e81e0810f12f43708b4f065215842e4842b0bf214d4368870f0fa23ca201bc02f0fea021c1be80370146001c34380f911c621e447d86a71fa20c4c45f8147960623b207cc02f0fea021c1be81d5006e028c00f86870ef21ad429f8de90e52051c434888b11261a9c7e880f9110a2c0c446414785023a9400683f10cc2400c20a4087814600bc3fa8087016e0b6a043c02f0fea007c01b8147010e22041bf889d10d61db40428e7511520ac467787fd19d9021e01787f5003e028c34386d70ef21bcc2a5818d030e28144928ff712fd00de0518007005e007c3fa803706fa075404381c18b1e1de2043c02f0fea007c00380a3006e0df43fa81d5003e1a1c3bc80870fd621d414085d30382074618e8242806f228401b80d191421de2051c007005e007c3fa8069027e03445b68e6d03a20df4678800107fe028a0e8ca15114e15443bc40d1805e1fd403481d103ee083c0ea865501a1074601787f500d2050c1be820b003e1a1c0e0c6b50e52236446783f31d4a224a0a1c01f0d0e1de436b86b50de61ca40a1889d113e3714454819f8c0a0de20a1c551031a061c4be8a031fee248a068c37d038101a62b685a90dc21aa440485cb0f2a2e9c1fd813b004a03d406888130b92198a017c003005e001c03489650dc206ec37d84a700ee2cf416282c90b962de2034c02f000e259412c81430af22cf403b8bad046e3632017c02f0936067a017c003005e1b840cf8c4d04b2074416d8e1307960ed41db80770af201a20e8c19f0d0e1de429f82590006388c03b831d1a96399c5ea9041095e2dea0cfcac903f50666600847882ff067c79240a785020214676403783ee2db432a81c0805f00bc626800317bd00be0cc8693005e14fc0bf82590df601dc0d380610a6214ac01b841d014d06461be854b13c505fe00182d1032222e207cc6930d762f145f4822b07e205fc07c41918d0e06341be8187123a25dc7e789de805f06642d486e10ada064416e816d04b21bec03b81a700c2399c0ac88090b1a07440178d4319fa1ef46a342dd80061de4168c1d506fa36d20ccc0030332050c45c822f86fa15444f041998286000c00386990331050e001825900ee15e40a14199865e1de40ea81f706fa2fc44ef41439a96399c0d381432082006c0cc8061045e14bc2258bf3064e159481d419984b201dc0d38d4b0dc218040cc85fd097a31a43f68c4880cf366403342b58ab2292a159c5a312910a1e26c8ba884eb2c8c5ae427389aa3402134c2e90f49099e2a28a2a8427011c5d5407b842601ea131c3a5084108861a087d280170fec0054219839225a20f0c9211e9627c20e1c98312f6187c4be41b787e20f4a0cfc3a9074225120cbc3a9074221ba0a4ca0b07e6285a0a3ce31148a0e2463f80a316ee0b72096c8cd129a06dc561410596da1b52055c147032d0166354815f09c21f2a004cac50a8e2b32003c12d00060024003860b17ba086475686a718f202ac00b80591c5e0b441fe86911612041460a413d849a0f3a02cc6d10d921b0c1fe86a70c161a4462f8bd7161213ec082804b00b23054273819f05660dea055c6a704a634aa003c009000e)) (q (ReplayFast.packedGroup 6 0x812116c6a705620bec5f2881704590c8e1568323058d0c961568590844b1f643d284ad0abe0b0c77a822515d20ae480a408d86423abc046412b964204aa0dbc27f050a0a440db8624863f0fec40b42bf99ea030211bcfd11876058a0e8cdd1024200aa0b1c2b10d4e0f1c7fc89ad20890526004827f1e46402a050c003030a395c3f980a1142e05245e040ef80ee15a414a40a186fa1de41a980a111b102a6001801f0152074450540a987660eb400f80a90d321acc3f88d870fe61a24168816306662aaa054c3b300ee007c29f80a9034e0e8407782bf04fe08da18cc31903f502ee194864b07fe1b842b080ba86330ca4325801f063214fc0c283ff0dc202ee2d584bf169e0f3c2fc8a350772172405d43198d12395c3f9877702fa1ad217cc699003e1ab408081e58d661fcc3bc803b02fb0d440be41979466288c50b892d0b760794606417d85e21f5c310832b0cbe0ea41a984f112ad02ee0be8b451b6d028e2b080c10d9e172421584231eda1a0c0a8407d8006007c05d8c4d0dc22d3c1d9807d06fa065c05140bb8d32007c35682f9020202ea17cc699001209fc001801f046e02ec3db83a9132508de001900b132608dc6df83f315e2290c57142e9875a0b6665b8c3884fb00941a082a919c1036666980d8825701dc6b0857305b210341fd867f0d06136c5858817055209f415f8747188a04aa16ec27711a6035a124c4051baa092212dc68904b61ad2160c00904a30a441428251054f279438d425186521b44365814d1c260ecc61d8a948493192c2d7840500ee15cc43f8503050e047c33f8683191a205c15482bf05f22b3a095c57302560f6a0b5c5b3012e10220aec26d053d04a61428291192a205a00ac0030029018e5728128802b191410e80151b06018a0acc2871615018e19a821d049a0564095876900c61e4a0acc1590c2e05720b3c2c10d65056600a821d00f3093403c40a18d32395c5ab86f90fe60d4432f8c0a80f316cc04d820306520c643984015843a01e4167856d002a028403c815913be0874167853f0d322fc44f04159843a0b3c29f837d06b6220a03cc21d002a02840ac85b1116a059c2a9824911060e9c140807882cf056445a821d03b2395c3fc87fb0dee1c2c0b389df1e1616d42dd89eb0e9a278a0b3c37d1862208c40f821082b322d44ff837d1862187c45840a1843a06d410e80150a260282093c6b5205e0032050c21d002a093430b801702ce1fcc72b853f138601dc5d681a71cce049c0ac83250d9605ac1e38327065a02820b5c9c3043a005c38782ab19a9059e16e82a680c705ac6624015866a0054590821c802b087400a82cf0a7e2e2418e8b95075a12ec72b4015843a00541268334802b0cd410e8167078e018c128869913860052031c21d0b660ba4084806285d3059c1e38327063e14fc4e18077034e0564260833882cf087400b816705d20cdc19d833d043a005c70783bc867b16cc1148231040612242cd433b8782305c336823117c10cde10e8167002e0fc419b84910676395c18f87f30fae00ec1aa86248677270c19cc63f19a90c7e72b87f3063e00ea174c5b30d9212541748324866f16cc7618203023637420b3c335043a16cc0b3806283af3e4c0eb4063975a018a0b3c167066909462ea8e7b08f5059e084816704a2363466a42eb8a9a2a0a128c21d002e1a6472b87f3007611dc12841679386042410e82eb02cd0c9672a83ca863f0bc423b878c863716cc24a901e827b0ca409e4319872238d2189c0c109823c3a188c6710ccd06e609381b885eb24cc2a8855314250bb64fc89f3170227da174c22904050b76344861714820b461d086d485831fec38587f90dee1fcc3938b4d04210a9e0e18ffd06560ba40e1824b1ffa19544f942499e32384445440a180ee15a45d681a7024e056405082030182089c215884f04c2128c2c1844a845f0b9c15381d6843b1914117824905ba1f1c10e854714e5087610e8a8284e70a143d3421d8dc208bc1248273054107b635f87170e2206cc5c282d3071a07b410e80c6845f0b04124800305a208bc0d688ba85a30b0400182d1189a0cd2168c2490ef206b416842e993f215344f942e19cae1fcc16fc2db06550b0600182dd1ce60b041d48a3d12710b76001869916ae00ec1d4893e85831a645418edb14cd0a8e2d78573193109ce2028272854312fc2d5840516b215b478e84150c060fac751849884e71b846c78f1c846708cc1d48233074e244203cc69916ae36fc521853f0aa60fc44598079117109a62dd8f0a8493000c322893f001209fc01d83a906fa402c6df88bb07e22a346c68a73167a07862a38a8283a328cc30f8a1680c3096437d856f00ee018202ec69309aa017475886a504de1bf4015419f9cce3bca082c2a9157d021e134880881071fdc72b403786fa2332004c041001100be4b383a9146100260048003000e00bc01d83a912d900be0038009010600bc5658699006e2d5c52185531586295c0cf88cc810700bc00380090106021c19487791c460742043c0830d3200bc003800900061a1c0828b570fc207447118087063a0ac44248a7e83a3000c011820b065d020e34c802f000e002401b800316ae020c5988547150e067c58940838f86154c47d400983c21ac404183291c4600240f081d10a8e154c0418329006e090c7de88b30da2) (q (ReplayFast.packedGroup 6 0x47c26b85a30e7a2fa414b8d9f19620aa461540959eca069c16681a4811b185c002802d0086007c72b87f3011a025416f877901333f444c34095803e395c3f9879b012a3f4c0d5807b0ef20ea410c8233178e243a04ac01f05c10236021808d0075024e803815c811b135c2d1801f1cae1fcc002808d011e3f444eb408f803e0372037c689024d010e0da8b73049a0014047853f01261aa40ad8043061e0a540d1807300de0c5408d835f077600ac13087ca812714fc126801f0d1223bc4c98077074e0a040d48109024d023e077801f1cae1fcc3cd82f10fae09345b9816d000a1de40478093012a026405c81c3130216cc30c409986a20d4c72c4095935e23844ce89b1099e0cfc27540938ba2007c72b87f30f360bc434c824d02da01ec7fe837f01721db461c877d075a0ec462f82090bca08543658dd91a720bb45148a1302962caa047c01f0ef2395c3f887b50fe61a640ec80050e5e019c047899d17820fd4049837f12fe1dbc79e85bb1c86134408b409387420d4c79e899e811f01ec01d40658f2a34f409d8025053e0192046c7d708ee402475240878fae11dc6398ea480f70e9c0cc404386820412016c7c70ed2030c354801f010e00243098224802329dc0044005800600443708005003e0ca41ff832b169e2e24016864b00123f2c1578043027e21446898d11000209043b08ecf1da636b468782b906d2322468384750fb5010e00f80110dc22d3c1d683b3005a192c1948b89029214fc004829104fe0eec1dc832b13ca2fdc1f88bf30c4a2d643ea85b5101d00b600886e1169e0eec1dc83ff0182039400883291712001400f8043027e1b845a7832b07fe0abc54a802d0b562d2c1ea8bae80870ca437083cf17122d3c19586930b522fe41578311083a1d5c1838043057201ea008c329002101963e380088023019414780110d4e00141958f6104860ac47e88043011a1b24368864b02ea0c0c3a483b901822f946e08b090c1a0ddc11382fa811b0234172820b0562007c3568163020215f46378c6d1ada356476a8ed30ec20c8406980c91a8e33f40fe8752811b090c7b0832b001716c45f2800b02510196008820b0022090c13f800500ca1ab40b181010152404a032c011000a3d8403286c902ea0f3c1dd8b9680cb090c7b0804305620cac35389e500f60194155842f0ab6057c319407b93ca21542d78f8b080a0f4c1a18f4080cb0cac11b830880230ca4008806516e20a3c002801f06560b2405085b100f61b240ba83cf055e0c1404a825f00160f4a03dc307061a02544f2800b0dda07e40fa83c71fa630ea032c32900220024325830d01320c1c002832b064a019418c80a480cb16bc4f28e3f080a3b0407b8fd305c500461948065051e076400282e5003e1ab430b82850522004423985b3013638d403d8b75049e02341578b4f0d821b1c66c81410026205c102808f088e0c8c260408f89be004c354870301823e7421183f91da2164c406408d820215f46b68cfd0192023203dc291050a0a3c0ac809b0b66192c013c4051d520654223832280230014032828f003e185c05086930b62009c36186c902ea0f3c1d683b300221aa426a855b174e140c0f882b30f960d940cd40118b620a44142809307f60364008853f05b1009e032801f000a02841488285004e156c06c4027803e001403280a101260a4414289e5051e09fc01383c707660ee406c853f1cae0fec3f987d70c42181403d80c11876023a03dc42507de119c1744027851e009c0b285b10d26007c04f8371055a01ea049c5b105220a1440b8b0b024605f203dc28f003e009c0b28371057201ec1fd86ec80f7093c15281f105e632dc2e88cff197a34d4554874280cb0ca4002828500ca01ec09f80a501263f741e383cf07660ee436580cf014e0302067c2911cf6074c06788171612036e2708820819f11841fc89588127192c1488285019e2d3c0a686c10d8e036c04980e9094212741ef8bdb02be2ee206dcdcb16c21aa46d281bd06ea2ee41b8842706cd033e14283b30776029c12e40a5800a0be203dc0650f8e01940028291050a01ec1e383b3014a029e61d8c24814b0f1c1dc83ad1fba00144f2801f0b5e192c13b84050a7e0c4c16c407b85220a144f285af0d26192c00f8b611b9603b404f807b012603a4729407b803e31040de859906e232dc15c8cbd1ade351469a80cf02f601ea04fc0a50ea501960028291050a007c30b806501421b0c36486cd0da205d41e783bb04ba03844f282c706d60d8c342817908b20f8c1e94065800a007c050800505220a1400f89e5014e1aa404f83c7079e0eb405286cb00ca1f543778d870ff2395c29f86af084616d436d40658d260a4413f8621036e1814032409f8522027c5b086a90d260a441428617061206c409e833f202e0ecc07e8459029a30a41e940a7800a007c0538e570eee096a053cf1906fa336c053409f81b6027a0bec53f1b2606da09ecb6105c50016626800481530ecc7914005865240e4002407d85e21a2435a817d032d00161948fdf00ee388c19182c1000a1aa40ad85691e7e03bc0398a39057d00161948e23058201dc1638323003e10747ef807d015204f41268fbf01361b1c60d836b06c62fb408d800481531a6400f806303c901f619482c100fa09340548fbe858304ac12482c086570aa45a942fb81ea) (ReplayFast.packedGroup 6 0x2d0c05287c70d4e16c413e80a1012e3e442028be50dda027c01540a58d261aec26b87650f8e1014052404b800a012c5a1407386120c3413682ae80971a9c158804b0776030c1b9404b810e02c410582b10d4e16c413e8be5018601c40398b0b13ca012c5d2832905061bb2058c5b1041602c2064c6cb029a2e1c1e540c397ca054a025c5b1044e05945d284db00961bb205cc561011901ee370807a81630ac43ba867f1eee37940c940a78006029a054c087136a1b8415a883507662d3c05b409789b613dc27c83d3012e2eda03dcb8919860c9c03d847a814f15641678068814b2ddc26b85a31f22048c015846502421e642ce8adb06361ea424c40a1850e2c2c20981350a1501c615886a7003201c42068ce1058a1a0c7c0409f868603d4039409981a2067c0d440958b4217147e3892e812713cc7e084cb12c5021e0028e8f00862d0a037c06f13160e8c500406f874e0e844d4406580ee000c18780ef1e7e14942b4824704aa014c02c80c1208210ac7bd89bf0895010e03b82b11ec232c4072847a807b09340dc40118b5e02c45cc400d944e0e3c51740058006021c00280650022010c29f82cf041e1a24049800d06fa06340c3855112fa248c50886d705a61bcc4f98c2703d1003602180870a7e0b3c03280110126001410786e10d1200341bf886b1146227c450876d099a050c3be85ab097e17e42da8e9100622e14321400d8086021c29f82cf00ca00440498005041e1abc00f86890dae1ad4383800d111a412c44484cd00de13cc1a6861b0e69003601e801f05022054037800d09da18141bc88d88127021c29f80650086004404688a106fa01940438011008614fc04688a1000a0b3c107803c811b168416786e10d52170c70b84dd18ba17f40ee876b103206f415689c6807b14fc00f86ad0fd621d4140881500de003401e84ed0216181c3048265104e209433486e305621d14239808519ce39e46774087810e0df40fd4087811a0044002801f010d023602186e1000a007c1298b89172a1d245638327075a0eec060807b045e01f613d807c80f717145f98f0680cb0044021800500f614fc16786170dc20a84032853f0b520024726829f004a09f409d80e681070b3c2d484d7178a1cf4046407d979e30e203dcb9b002200140e6801f1cae1fcc00880050d121b54611807c8087000c0218011000a1ab403d82f5112e0e9c14086ad0202007c006860506f2061203dc011000a007c03d80930ef2026416d407b80f600ea03ec88111360e8c3bc407b80860044002801f06fa01f403d8889111a1de41a9808280fb0044002801f0e5e01ec5d9877880870044002868900fa010c04a8f19013e086c49488a50dae1bcc3e3820d047e281a04fc553041622a204ac04300fa004400286ad06fa075404a81250416224a04ac37d0a7e1a4c00f8281102a01bc00683f1021218142838bb50cea19ec3418781012a0ac447a409585623372021c07d00860044002801f0126021c04f80951302241c34c85b90472376204fc21b0ef1025603e801f000a0044049877905b60eac7e8892c81270df4043c1d50ef101f60088005010e024c03e8011000a40da049c087007614fc00f83a7050220544a1806e810f0044002801f010e00ec3bc80171765021e00280170022010c0498087003e395c3fd870b0fe600143bc8ffd00ce226c4fb883910762f242dc823b0bca38ec61c4087803e395c3f887b50fe61a641be87c7010e32dc33a867b0cfe1a0c61c8c8b075a0ac407588e48127010c002801f012a395c3fc87fb0dee1c2c04f89831302024c4bd409f83b20044002801f06fa223c40e881b0422221a04ac005002e010c00f800500f6395c3bc87fb00ce0e8c125870b13ee024e2dc8f0a811b08ac012829f17d60022039c2b11fd5010e0218011000a01cc81b807d9102154c4c14073808614fc5f483f1003e205401d40438022001400f8043039a0372021c011000a010c5cd88948087007c72b87f309ae021c01d40118006010c008849b04b21b84049807d0a7e01cc2d583cf00120af4046407384b21b842fe8bc3094e01cc0ad830f202a032c18a40938086004424d82590dc2168403e853f0bfa2f0c2e285c708f640ec1dc827b0196023e004808d833e352a03ec011000a010c3708259158e023a039c2590396176c6588157060100b6140806e8023010c008802d0a7e01f403186a902b60c3c0398f3f0a4a01dc12387cb00b2030451c904108560024260844a80fb14fc03180538d52056c1878a1900e617342e7402d8022010c00f8005005a144406e402d803e395c3fd870b0fe61ddc00280dd1fa201f2008c043000a185c016808d0a7e024c00883b31fa63d9404a837105520ae464f80088023185c002802d0086023404985d10a7e05b434482db0022027c05c837f00ee1ae436b8e910eda02543e086f300a625a450f89f9160628a2029c547143a27d441e8925036616241d78ca1168e014c06681ea802317440088969138a268458189bc802314fc0b6854701c6243c4cf89bb04c601dc0d98b85075e025465084c900a609dc0088ce4813f14fc00f8689050236fc037800d07e20424302865f0a0e19d40508969013e2c7c5558b031619028629f85070cea151c04f8aa3029e2c145c28960813f0ac431d40938a7e185c04f8c1f01262194004409f978a)))) (q (q (ReplayFast.packedGroup 6 0x94c661874900f62b1c1174001806a010c05c800d0062016401a804300020024370801f0d5a016c16d806680b300d4006803100862a6c000c00914ee007c0028b6d0d3201f404b813f1cda00045ab855119e1010e0068031001200d4021869105320a2402c86a9014e0e7409f856100ca1b0c3148627162a05446b48683021a3d3421140658d52095c11084e10232019202cc00d0062002401a80430dc2007c356805b05b60164033c8590d3209945ab4059806a00340188a9b0087002453b86e1003e00145b68779008601a404b813f1cda1544678800080871a1c002872500b62a842a5814710f100c601a806700f6010c018803500ce01ec02c804380ce00d405c800516da00343928083012e39b42c784cb008618c40544083801a019c01a807d8ada020a033c0350dc2019c3bd8067006a016401a803100cf019c00680350dc2007c002869900fa094c1678ac70a7e26145ab407d800a13a400f86870bba2db4736808d0ef21c942a886a9114e20a4416887911da0e7426688bf066207b2033c0350b561b84006801f00fa1a4432383870132094c5c48067198620c404983110cfa0ddc15d841c813300d403e803100fa016401a407d801a00d4370801f000a025c04c82cf17122e54661853f064e0eb403e4099800a02340538724812f32b450a408d800a2db4370801f0a1a0a840e040658686036a021cb9311c500c62b08d5a801b00d40218563001a35e45a1400d806a010c0338563001a17740028bd9147625bc0328afb0ac2032c0468ab1165206cc266811510ba217c01881811a4e0b4c2e0818d018d019e370825317121d246618ac7064e11ec03d85c9045e09ec78340658936029a02cc7e900b1010e061804280b73f4c1d98de500b5016625f87050c8e101c4d28da8808700d40218259036a15e403b849b0131010e7478005162e28ec01a800d11fe3f8457d85a9012d00d601a8053008601640328859013d00d602c804300ce019442c8035013d019e03381c9002e073a01ac0c910b200d407c404380b200140328a3106fa23cc00280431661022634c85bb1e7a3a846ec40598112019400f80b50d5221640298fe700b200ec34c837d18463b6c46c405980a61aa434887c709aa102c81489a30f42156c00387b30d8a063c39580af0776016205ac08910b200ec032837d0112007c05a83a7019a1a643bc8edb15c618b466e40cd803e290a05ac9c10d32007c34385470b761acc61c8dd91bb61fcc2f280d50ef20b441d4823c81130194044805304160014504408980ca007c00280890086274451b83a714862c4a044c0650076007c002837d1122238c1d38a4280cb01947478b3a80cb02d474780cd1af20222029c5690a4a01941238053058503361058005167d02d605a80c39d1e030a064c5730c5a040c70d8be512f2182c144874e818721645a140b59d1e00145ec8a3b000a02d40218b3e816b00144ea83a7162e16ec47f85491bfa2b54025896f0b6602d405bcfe115f502d60028097812e2cfa054c37d12550296052860f0de9029620087a716c5027e47a837d146500de01b8ad4812b16cc1fb4093844e2e9410040878d162bf2040cc57205500e6265869d0b7600e2037c4551b35012e1d48f5e807300e40c181771c3e303201cc4cb0bc6303c3e781730d4500b62dd869d1f5e2134375400d98ae01bc1d98b95205624c2002c003007600341d08e8f000a027c55b400d80961b8400180050d123a3c006825317122e542d68ac718b60c741d686b90d7e3b24389802d02123c5c1008081035600ec1aa8f8501e500b6001803b0dc2094c5638c5b0d122e2435c8ec90d6a37a436b8707059e14fc1938cc3005a26a41408fe500722a72016c6e119862e24193874901822e541d682cf0a7e094c62d8f850afe06ac1408095139226d468c89b8801b3a3c02586e1010e000c0028689005a2d3c1d683b301261f7c05386b901523b244ba80a5140200340d98a2e814b043c46288f103663e12049c00500963a3c01686e1169e0ecc62d8235075a000c34486d70d6a1ae43798de91d922adc01d83290afe0e2c13f82cb060a02040f7824312e500b6747808700060014482803b005a043c4ba402d800a000c0438e8f016e1a2435a8de9018602d4016809304160292016c02d13b5030e7478005010e012c00180b7014e00ec2d48617012e030a016c02d007502de7f386a9016d024e34486b51bd21b5c38380c9012618742bf88c51296099c55240cb8d521584046839c819322b44988267144d030e34486b51bd22764140857f156902c62d9809b0cb620340588205017e075a058c5a71c6a026c5b8880d04da081414881c68097012c0438003000a3a3c5a180b116022414089803a816b286c54e8c47137102c6058820b020102c6105811d16010296002808880973a3c002804b013f3f445a1404b810e0014025809f000a2d0a04fc0a50f8e01c635385af000609f420280711c7e027c1e940a5814a2d0a057c55b09aa1aa405880af017a05842638539084e14645dc40b18ab6135400180c900b2331c5ff40a584160ac435380a50776117a052c6a704fa02941948f61046e01d463840a585621a9c30b809701920ee431d863d11ba3ddc2168ce10ece02d204bcbe50d4e09f4158800300e22794015829f013e0b1428284450a11012e00280870096) (ReplayFast.packedGroup 6 0xb600189e68017000c036800b1bea1a84716800113d629c403e88f714c9002e0058021004f000c00cc001002a0cba005c00300da000400c800b004e38b46fa862f04ea37dc339853f088216f431580350da2192411a823910162dd449e4027803201b400780010096000401c806c80170064036800f000200b4013803b00b21a341be827913360e9c25886d70de61c2c005803f010a083403d400b800201d42a48031001629d203ac4b1000230bc6fe82350b6a16e43cf880714f90166007806d003200b4000804b93de001c1498977009627741d58017007d012e00089ef0aa607fa01dc00100da00b400c831d004e00ec4f78553000e12c415b89eb037e278c2dd8041051900ee000806d005a00e61be8a90805b18bc29f8df50ce637dc13a8e2d003201b4000802d006a06240bb81830072000453284b10002277c03e8a528073321480c8c92806b000401a8a650072278c1d38c7d132100d600080350d161a344f040358daa3ebc3e6903514a500b6317853f1bea19cc6fb82750dbe38b40078001088a18ac2de8649057a05d43cf80750446097400b89dd010e00b453940278002277c1be8a5c8033009c2d780190c8e01b40078001080e1c8c315827f0ce637d401f8031006a01fc01d837d008227844bb83ab03cd009e00c864700da000420387230c5609fc3398df5007e016403f8027173600ee000808113de315c13840278472191c203862b0fd210045b18b1b0f8e03dc019853f1dc616d40138db300823762013c9ef0d1a012a00cc03b00da191c2d9808911820df4040805900da0df4000807d003216d42dc884114fa37dc535401980da153c2d980590032191c807837d0d1a009c200808d0f561c1c6c380990d2e37d43f480828133000436d83ad185a277436b408d9d3a0fc431586790c161a3c5a1407d8a9e16ec34e8efd00fa0bc40bb8c5280fb02b477e400f801e01b600088ba80cf000444c400f801e17dc010c0011521003e03380210bee00fc000821d06fa01f400189e9027e00d4007806d0fd225dc4ef8a770ab901f6001837d0042000410e8a9b13d1019e001800100ce0df44f540678bee020a01fc00112820df4001891c806b044408789e080432e545c486e100421d246c1847b046208a478384bf05cd008605f80bd17e617dc0008b9517123c1c4fe8f07095a02cc37080031b06008432c856d04a616b417381c5006a11343c5807d1e2d00d601f806680431af4000808d004200d45454097959e02747d18010812b00045304093872e30ea047c13f027603ec281408d8d220252044c6df062237d2041c001151d004e32584c102d6004a040c00114d101f627f8ebe80f708e42f340738036062a038c08118ae24c2017c329052600ba036c60b0eb6001a018c03114da29a42a78a8480d31b2410b4067840e080c07b902480cb000400a405f84da000c14f405b8d1a0ea435b40598c8e095a029c281000627ba021c56d01ad00de25f8e52806329b445e402786520a4c5b8400b8b6240a2000c00300010016324860f0516167a000c001004e360c005802700021b8419482ff07fe0f241dc8031000a00dc0048fcb050a0a4473780a2806f000405d800a806301fc01840058016009c0008c4d014e158c3ef83290dc20f241d983cf046a3194002896f15620b4c05d87dd1651009e0008027006e00f6149801e806f002c0298027000a00d65cd88fc804f000400580350c920a4c35482571dbe0c9401340359d1e00145a0402f96e2001a00fc723000d002e000801f1b22002a00fc00b0002313401b802f0016000411680051626001401a8a31166a2bbc00f80f100d900d60028077006a03c42a08afa806b001459f8af7003e00d2017c00b000204ac017800b000201dc1948251059100de7b8800a805f002c0008c4d0002002c017800b000209241168f7100ee001401b8b1715c228844af801f01e20ea40f14037800a00dc0788b3e806f1a740028b3f003e1acc3f982f115fa00d451881db12cd00d626580890b7602aa017c5b30136192c194824d1f7e00f47948c1b04060ecc142811b03a1002e000802f001617dc00080050dc20ca45a78b8905fe0eb41dc83b317e605fc01b8e6d006a2c5c51d80b711fd00de0bf86e116b216d47488b40806319243708329018a2d3c1ff8e33055d002e000800b005f0a4c32482571dbe31f41928673004f031407e82e2801700bc00080051d1e009c021800b006e008c0188b1680170ca414786a717ca3d84121816304fa205c03a83b9001606bc060857d0aea0bda01bc005006e007c59f4043946223cc1be8b34806f2cfc3928e57146e16ec3fd8be3006d009e194828f0c96026c2d98e3516e201cc13683c7049e009c05080430202145a021ce350972130402f832305aa0dc42218ba50161009e2d9809b0c96009c2be40318a7e152470088fe805f00040188e8f005e0a4c007816e805f00145ec802f166a2c5c4b78a3b11fe16ec2a4804a805f001400f80230e4a395c3fd870b0ef200bc134812c8063000400280311d1e040403f8e6d006a2cd458b896f11fe219c07f4035800a007c3928f3d012d00c6000800500fe3a3c0388b3f003e008c3928e570ff61c2c59888fb1e2a25aa006c5a90ade348c4f284030a05000601a8001001a126c12c81b5035a15e403b808e800300d437080310002)) (q (ReplayFast.packedGroup 6 0x25dc02c869907563b6a009c001002207640058077003e0a64144800d07520bac0ff40118002004403d80651276007c144829900ee00344b4803d123a3a04009400d84b215e4006801c80270004032893b003e01dc0ff86b10a9a151c20e8935127a017449b4011800201940098027036a29fc008806d0002019401381b516e6283c34c8847008202240b3807914ad004e00880010d0e00bc00f800b04fe06d403b801713ba1ad40ff80131bd214fc0258c971939004e0008b73049a007c0ff853f0046153402f81df14c90046036800100ca27a4033802f0a4606d400b805913c201044ee9004800f0964126821d000e0094002800903e6003e0288a86800f093410e8a7f0006093410e8235141e298c49d89e9001e001c1d48d7f03cd001e2a6863f095e179c0208f210f9d001647b8003000a00b40084005800e001401340118c8e001400a84050b5e140c06b80750cfe39da003c049000b006400a80130116021c00087c710fe04c408480050c8e192c16d800705b62f6436b86bf0e121c540088035007d004602c893114023e1c513400780ca001c0208062800b000400c800500ca005443f81310f8e0294022400590fe04c400089ef01160054202887f025e00140088455002604c416d85af0ae6140c26480870d1a366c00c808b0f8e2b72002c4050546001443f8131002a004c00087c71522019434c8007008201aa00cc02900360062014c6c90c960a8200dc4bf0b5e33e200cc0430b5e00dc023856d002a000c16e4015802a01b401c4015918204dc2028d6100320122009c08b002a006c0148137002500a620280570b5e11f40194013802a006c01880150b5e101400d808b005204d409182ef002e00ec04180128077015c7ce830b1a6e0c22014c40500ae16bc0148033959e00c604d8016803712cc00ac08b080a00542b6804300a63c74143864b02e20d1426d804d042500563e380150c8e192c00d8065000e01043bc800316d9006e00a864b0c8e022c3e3800115ba00c401d8b410d120154019853f0036035a019c6d50f9a2cec70689408037005432380310116101432585af0a061a0c0348951003601cc027845c8063022c3e38add0002130c00a864b0c8e021c20285af0ae621fc09781310a060a1c5ec807109921b5c35c87091b0e161c0d58c19075a1b6a00ac03101161f1c00a8add00062f640198048809b04e42d785bf068a025a019c5af080a022c043857310fe04bc1518503068a1324038806f002100c604587c7002a17440188033080a3cba019c7e90b5e1f1c316803316c500563e3869900ca1a1c045800700821acc3bb80150006009c43f82a3068a2db435a4015802a000c02640158ae60052026c5af005a0132022c93b14fe29bc02289e8811700b45f54015931a0052044c041002e2fbc3bc4087800229ea041c2451ef1018603081bb101212bc3a5407d9826002a029c0530085003e0078a6280f701b4436401d9cce0072035c17f16ad018e7348b5680bf35a403b8e66805b01b401640518d4a363421787ad00a1013e17e805e809301b401d4031869600c201cc02d01ad00ce20886470bbe3ae44608401007200ca022c3a900fd00ae0058025804a1ce43e3855b1cb63754015811f0d96135480086fd0ed2362c62d881715b2109c027853880570a7429d88d4804b1f1c3b48025000200242ad862f1521009601283fb09aa1bf40158b8f04da31ac153402b80c60fec26a86fd0ab61a4c022826f00561e9c0aa8049034901163b4855b00f60c7c0aa811f1e661c340e98857043e10e40d040258ed2156c3e38001004a27ec03580450f62020a022c3fb0ab600944fd806b00fa04c42ad83fb09aa1bf43b487c70f4e0b5c1a280450d92021c56c8c5a810f14d42e68e130e3d01f626a86fd0ed21f1c0008bff0da201141c88393062e0ef416b8e45005501ae01283fb00d601f442b8155102d01f65e68d3d0ab627ec2eb84a71fad01ae1fd8272804b009421c83fb050a135437e8ca4804b00043e38769085601f404183fb09aa1bf460e8025054e1e9c01586d102aa041c0498044804b10ac3e384d50dfa0fec60e84391f5a018c349802505ae0e7c3a8852900d5020e7108c1716fe2fd4182407d8872156c03e40638f8e1aec362873909a609ac0454049887211147e6400f93d2045449d4007800e020c0074023810e001e031800103c2001a00ac5af050e01242088647025e2fa404b4007801e14fc00a800708160a24316829913ca182c6eb401580020054537400f80820224032800f0006008c78c808d0a7e001c35683a707520494099828b05360362046cf1900023e640c88a4311650226356800f0201021e29f82ce8107000459e4081932e00544cd407f9d0a290a03ec2471e05013620880491156013403a407b89ae09dc0a24075811e142a003c8ab000d01b60b6800a80d31a0c04840598002279a029c4050f8e12fc78e856d054201a426b8e251d46037a025c001149100fe2bf8001149d00d601a899a805b15cc2b8802d0077000445e402d8ada15c42b9802d0ae600ec01f88d10fd2240201fc0651a9d00ee29f84b10ab615cc0208ddb0b76239a01cc4d70b322ddc8038f8e806b014c5454031800600044f7402d800223e41a780031149002e007800100da002c0168031150900b6000837d005900c6007800b0b29) (q (ReplayFast.packedGroup 3 0x1453190411b1a35fc76d40098002002c013807700220764032800d008a15a40038e6703520024779802b001d0036000806500161ab401380770022076434381ad04b231342bc8b3d14ae00247338bad01020184779400b8002002c03b800d000a102c2b98e87089e1294009882f1679004e03b8d2d033a312c36e89cf15a605a2006c001001601dc00f8299051200f400881d90d0e004c0fb898f13c2003404a805b0daa1b5c03f86f10f9a1bcc52f8569003a08d400a8a51010a12c423f8df903d636c422a85b503563c24043401580021fa45324013808200440ec800b00ee007c14c8289001a004c0088001007a) (ReplayFast.packedGroup 1 0xfa0084001801100ca000400589e907521a64013807703b2003453f80450ad2001c0d48e670012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35285 : (runProg 6 (evenMask 217) (s35285,get4 s35285 0) p35285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h54 h55 h56 h63 h64 h69 h84 h94 h96 h100 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35285 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z701 u94 94),Z5338,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1744,Z6360,Z1744,Z1744⟩,Z2505⟩,⟨⟨Z247,Z4768,Z247,Z247⟩,⟨Z882,(R (R Z5489 u27 27) u51 51),Z882,Z882⟩,⟨(R (R Z1949 u46 46) u54 54),Z6733,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4894 u51 51) u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1118,(R (R Z5784 u53 53) u117 117),Z1118,Z1118⟩,⟨Z2180,Z7037,Z2180,Z2180⟩,Z3355⟩,⟨⟨Z557,Z5200,Z557,Z557⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z6068,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,Z2310,Z3610⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3990 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z736 71),Z5384,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1790 u36 36) u39 39) u51 51),Z6468,(R (R (R Z1790 u36 36) u39 39) u51 51),(R (R (R Z1790 u36 36) u39 39) u51 51)⟩,(R Z2582 u54 54)⟩,⟨⟨(R Z296 u69 69),Z4790,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z938 u20 20) u23 23) u27 27),Z5553,(R (R (R Z938 u20 20) u23 23) u27 27),(R (R (R Z938 u20 20) u23 23) u27 27)⟩,⟨Z1976,Z6776,Z1976,Z1976⟩,(R u121 Z3047 121)⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R Z5819 u53 53) u117 117),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2221,Z7199,Z2221,Z2221⟩,Z3415⟩,⟨⟨Z594,Z5228,Z594,Z594⟩,⟨(R u62 Z1507 62),Z6144,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u126 Z2377 126),Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4297 u53 53) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z783 u32 32),(R Z5420 u27 27),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u100 Z1855 100),Z6580,(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R (R Z2664 u116 116) u119 119)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4821 u51 51),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5718,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u100 Z2069 100),Z6885,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u126 Z3195 126)⟩,⟨⟨Z490,(R Z4964 u27 27),Z490,Z490⟩,⟨(R u121 Z1276 121),(R (R Z5858 u53 53) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z7392,Z2243,Z2243⟩,Z3491⟩,⟨⟨Z628,(R (R Z5281 u53 53) u117 117),Z628,Z628⟩,⟨(R u96 Z1641 96),Z6208,(R u96 Z1641 96),(R u96 Z1641 96)⟩,(R u63 Z2417 63),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4694 u51 51) u53 53) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z814 1),(R Z5466 u27 27),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1898,Z6660,Z1898,Z1898⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z365 71),Z4869,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5755,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 Z2125 121),Z6912,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z538,(R Z5024 u51 51),Z538,Z538⟩,⟨(R (R Z1340 u92 92) u94 94),Z5988,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u100 Z2273 100),Z7679,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3547⟩,⟨⟨Z657,(R Z5317 u27 27),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2475 u46 46) u64 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3877,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z705,Z5367,Z705,Z705⟩,⟨(R u100 Z1751 100),Z6392,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2516 57)⟩,⟨⟨Z269,Z4774,Z269,Z269⟩,⟨(R u84 Z894 84),(R (R (R Z5495 u27 27) u53 53) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,(R Z6746 u116 116),Z1957,Z1957⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z440,(R Z4922 u27 27),Z440,Z440⟩,⟨(R Z1126 u94 94),Z5794,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z7064,Z2187,Z2187⟩,Z3373⟩,⟨⟨(R u28 Z563 28),(R (R Z5204 u53 53) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1464,Z6084,Z1464,Z1464⟩,(R (R Z2319 u46 46) u61 61),Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4025,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z745 71),Z5390,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1794 100),Z6484,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2605⟩,⟨⟨(R u7 Z304 7),(R Z4794 u51 51),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z945 84),(R (R Z5562 u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),Z6811,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3060 121)⟩,⟨⟨Z478,Z4945,Z478,Z478⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5826,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2226,Z7266,Z2226,Z2226⟩,Z3427⟩,⟨⟨(R Z598 u92 92),Z5233,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1519 62),Z6154,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u126 Z2386 126),Z3694⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4350 u27 27) u51 51),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z794 96),(R Z5424 u27 27),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6596 u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z337 7),Z4850,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R Z5728 u53 53) u117 117),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z514 u27 27),(R (R Z4975 u53 53) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1282,Z5890,Z1282,Z1282⟩,⟨Z2249,(R Z7486 u116 116),Z2249,Z2249⟩,Z3503⟩,⟨⟨Z635,Z5290,Z635,Z635⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6224,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,Z2432,Z3756⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4734,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z830 1),(R Z5471 u27 27),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1919 u69 69),(R Z6684 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z369 71),Z4874,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1079,Z5761,Z1079,Z1079⟩,⟨Z2136,Z6943,Z2136,Z2136⟩,Z3320⟩,⟨⟨Z544,(R (R Z5038 u53 53) u117 117),Z544,Z544⟩,⟨Z1384,Z6016,Z1384,Z1384⟩,⟨(R u100 Z2277 100),Z7723,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3566⟩,⟨⟨(R Z675 u46 46),(R Z5321 u27 27),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1701 65),Z6304,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2484,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z714 7),Z5374,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z6424,Z1755,Z1755⟩,(R u121 Z2547 121)⟩,⟨⟨Z288,Z4778,Z288,Z288⟩,⟨(R u84 Z902 84),(R (R (R Z5504 u27 27) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1963,Z6752,Z1963,Z1963⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z453,Z4929,Z453,Z453⟩,⟨(R u71 Z1161 71),Z5800,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2196,(R Z7116 u116 116),Z2196,Z2196⟩,Z3382⟩,⟨⟨Z573,(R Z5213 u27 27),Z573,Z573⟩,⟨(R Z1472 u61 61),Z6112,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2334,Z3647⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4034 u53 53) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z751 71),Z5397,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1805,Z6508,Z1805,Z1805⟩,Z2611⟩,⟨⟨(R u71 Z321 71),(R Z4803 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z952 84),Z5575,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u56 Z2044 56),Z6865,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u28 Z3091 28)⟩,⟨⟨Z482,Z4950,Z482,Z482⟩,⟨(R u57 Z1242 57),(R Z5838 u51 51),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2234,Z7287,Z2234,Z2234⟩,Z3446⟩,⟨⟨Z606,Z5269,Z606,Z606⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),Z6172,(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,(R u126 Z2393 126),Z3712⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4407 u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z799,(R Z5454 u27 27),Z799,Z799⟩,⟨(R (R u100 Z1869 100) u116 116),Z6620,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u56 (R u55 Z2885 55) 56)⟩,⟨⟨(R u7 Z341 7),(R (R Z4855 u53 53) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1047 u23 23) u53 53),(R Z5738 u51 51),(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u57 Z2099 57),Z6894,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z519 u27 27),Z5012,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1299 28),Z5956,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2258,Z7558,Z2258,Z2258⟩,Z3519⟩,⟨⟨(R Z647 u69 69),(R Z5298 u51 51),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1659,Z6248,Z1659,Z1659⟩,(R Z2448 u127 127),Z3762⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4740,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z847 65),(R (R Z5476 u27 27) u51 51),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6704 u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u1 Z392 1),Z4881,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1097,(R Z5769 u51 51),Z1097,Z1097⟩,⟨(R Z2159 u46 46),(R Z6980 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3325⟩,⟨⟨Z548,(R (R (R Z5047 u51 51) u53 53) u117 117),Z548,Z548⟩,⟨(R Z1388 u92 92),Z6032,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u100 Z2282 100),Z7791,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3583⟩,⟨⟨Z679,Z5329,Z679,Z679⟩,⟨Z1712,Z6324,Z1712,Z1712⟩,Z2493,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z722 7),(R (R Z5378 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1763,Z6440,Z1763,Z1763⟩,Z2563⟩,⟨⟨Z292,(R Z4784 u27 27),Z292,Z292⟩,⟨(R u84 Z906 84),Z5544,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1972,(R Z6762 u116 116),Z1972,Z1972⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z462,(R (R Z4933 u53 53) u117 117),Z462,Z462⟩,⟨(R u71 Z1172 71),(R (R (R Z5807 u51 51) u53 53) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z7179,Z2212,Z2212⟩,Z3388⟩,⟨⟨Z579,(R (R (R Z5218 u27 27) u53 53) u117 117),Z579,Z579⟩,⟨(R Z1495 u94 94),Z6128,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2344,Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4257,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,(R (R Z5404 u53 53) u117 117),Z771,Z771⟩,⟨(R u100 Z1848 100),Z6524,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R Z2660 u116 116) u119 119)⟩,⟨⟨(R u71 Z329 71),(R (R Z4808 u27 27) u51 51),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z999 84),Z5708,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z2057 100),Z6875,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z486,(R Z4959 u27 27),Z486,Z486⟩,⟨(R u121 Z1268 121),(R Z5845 u51 51),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2239,Z7304,Z2239,Z2239⟩,Z3469⟩,⟨⟨Z620,Z5275,Z620,Z620⟩,⟨(R u96 Z1584 96),Z6188,(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R u63 Z2404 63),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4634 u53 53) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u96 Z803 96),(R (R Z5459 u27 27) u51 51),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1893 u39 39),Z6640,(R Z1893 u39 39),(R Z1893 u39 39)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u71 Z361 71),(R Z4863 u51 51),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1060,(R Z5745 u51 51),Z1060,Z1060⟩,⟨(R u121 Z2117 121),Z6898,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u63 (R u55 Z3231 55) 63)⟩,⟨⟨Z526,(R (R Z5017 u53 53) u117 117),Z526,Z526⟩,⟨Z1322,Z5972,Z1322,Z1322⟩,⟨Z2269,(R Z7628 u116 116),Z2269,Z2269⟩,Z3531⟩,⟨⟨Z652,(R Z5305 u51 51),Z652,Z652⟩,⟨(R u1 Z1677 1),Z6268,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R Z2452 u127 127),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4745,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),(R Z5482 u27 27),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6726,Z1931,Z1931⟩,(R u121 Z2958 121)⟩,⟨⟨(R u65 Z421 65),Z4887,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1105,(R (R Z5775 u53 53) u117 117),Z1105,Z1105⟩,⟨Z2166,Z7027,Z2166,Z2166⟩,Z3337⟩,⟨⟨Z553,Z5194,Z553,Z553⟩,⟨(R Z1392 u92 92),Z6048,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u100 Z2286 100),Z7837,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3591⟩,⟨⟨Z689,Z5333,Z689,Z689⟩,⟨(R u100 Z1739 100),Z6340,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2501,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z702 u94 94),Z5363,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1746,Z6368,Z1746,Z1746⟩,Z2506⟩,⟨⟨Z263,(R Z4769 u27 27),Z263,Z263⟩,⟨(R Z887 u20 20),(R (R (R Z5490 u27 27) u53 53) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6741,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z430 65),(R Z4896 u51 51),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1121,Z5790,Z1121,Z1121⟩,⟨Z2183,Z7038,Z2183,Z2183⟩,Z3357⟩,⟨⟨(R u28 Z558 28),Z5201,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1447,Z6072,Z1447,Z1447⟩,Z2313,Z3611⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3991 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z739 71),(R Z5385 u51 51),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1791 u39 39) u51 51),Z6472,(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,(R Z2585 u54 54)⟩,⟨⟨(R Z297 u69 69),Z4791,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z940 u20 20) u23 23) u51 51),(R Z5554 u51 51),(R (R (R Z940 u20 20) u23 23) u51 51),(R (R (R Z940 u20 20) u23 23) u51 51)⟩,⟨(R u71 Z2007 71),Z6789,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3048 121)⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R u84 Z1209 84),Z5821,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2222,(R Z7200 u116 116),Z2222,Z2222⟩,Z3422⟩,⟨⟨(R Z595 u92 92),Z5229,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1509 62),Z6148,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2380 126),Z3677⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4298 u53 53) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z784 u32 32),(R Z5421 u27 27),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u100 Z1857 100),Z6584,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2665 u119 119)⟩,⟨⟨Z334,(R (R Z4822 u53 53) u117 117),Z334,Z334⟩,⟨(R (R u84 Z1019 84) u116 116),Z5719,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2071,Z6886,Z2071,Z2071⟩,(R u126 Z3197 126)⟩,⟨⟨Z491,Z4969,Z491,Z491⟩,⟨(R u121 Z1277 121),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z7393 u116 116),Z2245,Z2245⟩,Z3498⟩,⟨⟨Z629,Z5283,Z629,Z629⟩,⟨(R u96 Z1642 96),Z6212,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2428,Z3735⟩⟩,⟨⟨⟨Z141,(R (R Z4713 u53 53) u117 117),Z141,Z141⟩,⟨(R u1 Z817 1),(R Z5467 u27 27),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1899,Z6664,Z1899,Z1899⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z366 71),Z4870,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5756 u51 51),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 Z2126 121),Z6928,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z540,(R (R Z5025 u53 53) u117 117),Z540,Z540⟩,⟨Z1378,Z5996,Z1378,Z1378⟩,⟨Z2274,Z7682,Z2274,Z2274⟩,Z3550⟩,⟨⟨Z663,(R Z5318 u27 27),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z6288 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2477 u46 46) u64 64),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z707 7),(R Z5368 u51 51),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1752 100),Z6404,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2535 121)⟩,⟨⟨Z270,Z4775,Z270,Z270⟩,⟨Z897,(R Z5497 u27 27),Z897,Z897⟩,⟨Z1960,Z6748,Z1960,Z1960⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z446,Z4923,Z446,Z446⟩,⟨(R Z1127 u94 94),Z5796,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z7078,Z2188,Z2188⟩,Z3375⟩,⟨⟨Z564,Z5206,Z564,Z564⟩,⟨(R Z1469 u61 61),Z6092,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R (R Z2320 u46 46) u61 61),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4026,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z746 71),Z5391,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1796 100),(R Z6488 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2607 u116 116)⟩,⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R (R Z4795 u53 53) u117 117),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨(R u84 Z947 84),(R Z5567 u51 51),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),Z6815,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3069 u127 127)⟩,⟨⟨Z479,Z4946,Z479,Z479⟩,⟨(R u96 Z1222 96),(R (R (R Z5828 u51 51) u53 53) u117 117),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2228,Z7267,Z2228,Z2228⟩,Z3428⟩,⟨⟨Z599,(R Z5263 u51 51),Z599,Z599⟩,⟨(R u62 Z1520 62),Z6158,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2388 126),Z3707⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4362 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,(R Z5425 u27 27),Z795,Z795⟩,⟨(R u100 Z1866 100),Z6604,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z338 7),Z4852,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1023,Z5732,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z6890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z515,Z4977,Z515,Z515⟩,⟨Z1288,Z5898,Z1288,Z1288⟩,⟨Z2252,(R Z7510 u116 116),Z2252,Z2252⟩,Z3505⟩,⟨⟨Z638,(R Z5293 u51 51),Z638,Z638⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6236,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,Z2434,Z3758⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4735,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z840 65),(R Z5473 u27 27),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6692,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z370 71),Z4876,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1081,(R (R Z5764 u53 53) u117 117),Z1081,Z1081⟩,⟨Z2145,Z6956,Z2145,Z2145⟩,Z3322⟩,⟨⟨Z545,(R Z5042 u51 51),Z545,Z545⟩,⟨Z1385,Z6020,Z1385,Z1385⟩,⟨Z2278,Z7727,Z2278,Z2278⟩,Z3570⟩,⟨⟨(R Z676 u46 46),(R (R Z5322 u27 27) u51 51),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1703 65),Z6308,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2485,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z716 7),Z5375,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,Z6428,Z1756,Z1756⟩,(R u121 Z2548 121)⟩,⟨⟨Z289,(R Z4779 u51 51),Z289,Z289⟩,⟨(R u84 Z903 84),Z5533,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1966,Z6759,Z1966,Z1966⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z456,Z4930,Z456,Z456⟩,⟨(R u71 Z1163 71),(R Z5802 u51 51),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z7126 u116 116),Z2198,Z2198⟩,Z3384⟩,⟨⟨Z574,(R Z5214 u27 27),Z574,Z574⟩,⟨Z1484,Z6116,Z1484,Z1484⟩,Z2336,Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4105 u53 53) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z754,(R Z5398 u51 51),Z754,Z754⟩,⟨Z1817,Z6512,Z1817,Z1817⟩,(R Z2612 u116 116)⟩,⟨⟨(R u71 Z322 71),(R Z4804 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z958,(R (R (R Z5577 u51 51) u53 53) u117 117),Z958,Z958⟩,⟨(R u56 Z2046 56),(R Z6867 u116 116),(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z3092 u64 64)⟩,⟨⟨Z483,(R Z4952 u27 27),Z483,Z483⟩,⟨(R u57 Z1253 57),(R (R Z5839 u53 53) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2236,(R Z7288 u116 116),Z2236,Z2236⟩,Z3447⟩,⟨⟨Z609,Z5270,Z609,Z609⟩,⟨(R u96 Z1580 96),Z6176,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u126 Z2394 126),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4574 u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z800 96),(R Z5455 u27 27),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6624 u116 116),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u56 (R u55 Z2888 55) 56)⟩,⟨⟨(R u7 Z342 7),Z4859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1049 u23 23) u53 53),(R (R Z5739 u53 53) u117 117),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u57 Z2102 57),Z6895,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z522,Z5014,Z522,Z522⟩,⟨(R u28 Z1300 28),Z5960,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2261,(R Z7562 u116 116),Z2261,Z2261⟩,Z3521⟩,⟨⟨(R Z649 u69 69),(R (R Z5299 u53 53) u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u1 Z1663 1),Z6252,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2449,Z3763⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4741,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z849 65),(R (R (R Z5477 u27 27) u53 53) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6713,Z1924,Z1924⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z398 1),Z4883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1101 u54 54),(R (R Z5770 u53 53) u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2161 u46 46),Z6987,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3326⟩,⟨⟨(R u28 Z549 28),(R Z5049 u51 51),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1389 u92 92),Z6036,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u100 Z2283 100),(R Z7792 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3585⟩,⟨⟨Z680,Z5330,Z680,Z680⟩,⟨Z1729,Z6328,Z1729,Z1729⟩,Z2495,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3981,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z723 7),Z5380,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1765,(R Z6444 u116 116),Z1765,Z1765⟩,Z2570⟩,⟨⟨Z293,Z4785,Z293,Z293⟩,⟨Z909,(R Z5546 u51 51),Z909,Z909⟩,⟨Z1973,Z6767,Z1973,Z1973⟩,(R u57 Z3021 57)⟩,⟨⟨Z467,Z4935,Z467,Z467⟩,⟨(R Z1177 u119 119),(R Z5809 u51 51),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2217,Z7184,Z2217,Z2217⟩,Z3390⟩,⟨⟨Z583,(R Z5220 u27 27),Z583,Z583⟩,⟨(R Z1496 u94 94),Z6134,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2345,Z3668⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4259,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z776,Z5406,Z776,Z776⟩,⟨(R u100 Z1849 100),(R Z6528 u116 116),(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R (R Z2661 u116 116) u119 119)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4809 u27 27) u53 53) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1002 84),Z5711,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2058,(R Z6879 u116 116),Z2058,Z2058⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z487,(R Z4960 u27 27),Z487,Z487⟩,⟨(R u121 Z1270 121),(R (R Z5848 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2240,Z7340,Z2240,Z2240⟩,Z3470⟩,⟨⟨Z621,Z5277,Z621,Z621⟩,⟨(R u96 Z1585 96),Z6192,(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u63 Z2407 63),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4642,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u96 Z804 96),(R (R (R Z5460 u27 27) u53 53) u117 117),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1894 u39 39) u53 53),Z6644,(R (R Z1894 u39 39) u53 53),(R (R Z1894 u39 39) u53 53)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4864 u53 53) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1070 u69 69),(R (R Z5748 u53 53) u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u121 Z2119 121),(R Z6899 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z529,Z5019,Z529,Z529⟩,⟨(R (R Z1336 u92 92) u94 94),Z5976,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u100 Z2270 100),(R Z7641 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3534⟩,⟨⟨Z653,(R (R Z5308 u53 53) u117 117),Z653,Z653⟩,⟨(R u1 Z1678 1),Z6272,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2453 u127 127),Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4746 u51 51),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),(R (R (R Z5484 u27 27) u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z6729 u116 116),Z1937,Z1937⟩,(R u121 Z2959 121)⟩,⟨⟨(R u65 Z422 65),(R Z4889 u51 51),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1108,Z5777,Z1108,Z1108⟩,⟨Z2171,Z7031,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R u28 Z554 28),Z5197,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1393,Z6052,Z1393,Z1393⟩,⟨(R u100 Z2288 100),(R Z7844 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3596⟩,⟨⟨Z691,Z5334,Z691,Z691⟩,⟨(R u100 Z1740 100),(R Z6344 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2502,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z703 u94 94),Z5364,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1749 100),Z6376,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2507⟩,⟨⟨Z267,Z4770,Z267,Z267⟩,⟨(R u84 Z891 84),(R Z5492 u27 27),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1951,Z6743,Z1951,Z1951⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4899 u53 53) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1123 u94 94),(R Z5791 u51 51),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z7049,Z2185,Z2185⟩,Z3359⟩,⟨⟨(R u28 Z560 28),Z5202,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1455,Z6076,Z1455,Z1455⟩,(R (R Z2316 u46 46) u61 61),Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z740 71),(R (R Z5386 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1792 100),Z6476,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2586 u54 54)⟩,⟨⟨(R Z298 u69 69),Z4792,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R (R Z942 u20 20) u23 23) u27 27) u51 51),Z5557,(R (R (R (R Z942 u20 20) u23 23) u27 27) u51 51),(R (R (R (R Z942 u20 20) u23 23) u27 27) u51 51)⟩,⟨(R u71 Z2010 71),Z6790,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3058 121)⟩,⟨⟨Z476,Z4943,Z476,Z476⟩,⟨(R u96 Z1210 96),(R Z5823 u51 51),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2223,Z7235,Z2223,Z2223⟩,Z3424⟩,⟨⟨(R Z596 u92 92),(R Z5230 u51 51),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),Z6150,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2382 126),Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4299 u53 53) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z787 96),(R Z5422 u27 27),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1859 100),Z6588,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u56 Z2677 56)⟩,⟨⟨(R u7 Z335 7),Z4824,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5720 u51 51),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u100 Z2074 100),Z6887,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u126 Z3198 126)⟩,⟨⟨Z492,Z4973,Z492,Z492⟩,⟨(R u121 Z1279 121),Z5878,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z7395 u116 116),Z2246,Z2246⟩,Z3500⟩,⟨⟨Z631,Z5285,Z631,Z631⟩,⟨(R u96 Z1652 96),Z6216,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2429,Z3737⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4714 u53 53) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z823 1),(R (R Z5468 u27 27) u51 51),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6676,Z1902,Z1902⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z367 71),(R Z4871 u51 51),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1076,(R (R Z5757 u53 53) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2128 121),Z6929,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z541,(R (R Z5032 u53 53) u117 117),Z541,Z541⟩,⟨Z1379,Z6008,Z1379,Z1379⟩,⟨Z2275,(R Z7683 u116 116),Z2275,Z2275⟩,Z3563⟩,⟨⟨Z664,(R Z5319 u27 27),Z664,Z664⟩,⟨(R u65 Z1698 65),Z6296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2478 u46 46) u64 64),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z710 7),(R (R Z5369 u53 53) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1753 100),Z6408,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2541 121)⟩,⟨⟨Z271,Z4776,Z271,Z271⟩,⟨Z899,(R (R (R (R Z5499 u27 27) u51 51) u53 53) u117 117),Z899,Z899⟩,⟨Z1961,Z6749,Z1961,Z1961⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z450,Z4927,Z450,Z450⟩,⟨(R Z1128 u94 94),(R Z5797 u51 51),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,(R Z7093 u116 116),Z2189,Z2189⟩,Z3376⟩,⟨⟨(R u28 Z565 28),(R Z5208 u27 27),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1470 u61 61),Z6104,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2325,Z3644⟩⟩,⟨⟨⟨Z35,Z4027,Z35,Z35⟩,⟨(R u71 Z748 71),(R (R Z5393 u53 53) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1797 100),Z6500,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R Z2608 u116 116)⟩,⟨⟨(R u71 Z319 71),Z4797,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z948 84),(R Z5572 u51 51),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2021 71),Z6857,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3071⟩,⟨⟨Z480,(R Z4947 u51 51),Z480,Z480⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5830 u51 51),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2232,Z7278,Z2232,Z2232⟩,Z3443⟩,⟨⟨Z602,(R (R Z5264 u53 53) u117 117),Z602,Z602⟩,⟨Z1553,Z6160,Z1553,Z1553⟩,(R u126 Z2390 126),Z3708⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4405 u53 53) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z796 96),(R (R (R Z5427 u27 27) u53 53) u117 117),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6612,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R (R Z2821 u117 117) u120 120)⟩,⟨⟨(R u7 Z339 7),Z4853,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1044 u23 23),(R Z5733 u51 51),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z517 u27 27),Z5006,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u28 Z1290 28),Z5918,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2254,(R Z7520 u116 116),Z2254,Z2254⟩,Z3506⟩,⟨⟨Z644,(R (R Z5294 u53 53) u117 117),Z644,Z644⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6240,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,Z2438,Z3759⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4736 u27 27),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z843 65),(R Z5474 u27 27),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6694 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2952 121)⟩,⟨⟨Z387,Z4877,Z387,Z387⟩,⟨Z1082,Z5766,Z1082,Z1082⟩,⟨Z2151,(R Z6957 u116 116),Z2151,Z2151⟩,Z3323⟩,⟨⟨Z546,(R (R Z5043 u53 53) u117 117),Z546,Z546⟩,⟨Z1386,(R Z6024 u116 116),Z1386,Z1386⟩,⟨(R u100 Z2279 100),(R Z7728 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3581⟩,⟨⟨(R Z677 u46 46),(R (R (R Z5323 u27 27) u53 53) u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1704 65),Z6316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2487,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z719 7),Z5376,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,Z6432,Z1757,Z1757⟩,(R Z2556 u117 117)⟩,⟨⟨Z290,(R (R Z4780 u53 53) u117 117),Z290,Z290⟩,⟨(R u84 Z904 84),(R (R Z5538 u53 53) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1969,Z6760,Z1969,Z1969⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R u71 Z1167 71),(R (R Z5803 u53 53) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,Z7167,Z2207,Z2207⟩,Z3385⟩,⟨⟨Z576,(R Z5215 u27 27),Z576,Z576⟩,⟨Z1485,Z6120,Z1485,Z1485⟩,Z2339,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4106 u53 53) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z758,(R (R Z5399 u53 53) u117 117),Z758,Z758⟩,⟨(R u100 Z1845 100),Z6516,(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2655⟩,⟨⟨(R u71 Z327 71),(R Z4806 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z969,(R Z5579 u51 51),Z969,Z969⟩,⟨(R u56 Z2050 56),Z6869,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R Z3118 u116 116)⟩,⟨⟨Z484,(R Z4956 u27 27),Z484,Z484⟩,⟨(R u57 Z1254 57),Z5841,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2237,(R Z7290 u116 116),Z2237,Z2237⟩,Z3456⟩,⟨⟨Z615,(R Z5272 u51 51),Z615,Z615⟩,⟨(R u96 Z1581 96),Z6180,(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2401,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4630 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u96 Z801 96),(R Z5457 u27 27),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1871,Z6632,Z1871,Z1871⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z343 7),Z4861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1051,Z5741,Z1051,Z1051⟩,⟨(R u121 Z2112 121),Z6896,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 (R u55 Z3228 55) 63)⟩,⟨⟨Z523,Z5015,Z523,Z523⟩,⟨(R u28 Z1302 28),Z5964,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2264 u36 36),Z7585,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3524⟩,⟨⟨(R Z650 u69 69),Z5301,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u1 Z1666 1),Z6260,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2450 u127 127),Z3775⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4742,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z851 65),(R Z5479 u27 27),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6723,Z1925,Z1925⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z415 65),(R Z4884 u51 51),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1102 u54 54),Z5772,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R Z2162 u46 46),(R Z6990 u116 116),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3328⟩,⟨⟨Z551,(R (R Z5052 u53 53) u117 117),Z551,Z551⟩,⟨(R Z1390 u92 92),Z6040,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2284,Z7809,Z2284,Z2284⟩,Z3586⟩,⟨⟨Z683,Z5331,Z683,Z683⟩,⟨Z1732,Z6332,Z1732,Z1732⟩,Z2498,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3983,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z725 7),Z5382,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6452,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2576⟩,⟨⟨(R Z294 u69 69),Z4788,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z910,Z5549,Z910,Z910⟩,⟨Z1974,Z6772,Z1974,Z1974⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z469,(R Z4937 u27 27),Z469,Z469⟩,⟨Z1182,(R (R Z5812 u53 53) u117 117),Z1182,Z1182⟩,⟨Z2219,Z7185,Z2219,Z2219⟩,Z3412⟩,⟨⟨Z585,Z5225,Z585,Z585⟩,⟨(R Z1497 u94 94),Z6136,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2346,Z3670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4277,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z779 u32 32),(R (R (R Z5408 u51 51) u53 53) u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1851 100),Z6572,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2662 u116 116) u119 119)⟩,⟨⟨(R u71 Z331 71),(R Z4811 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R Z5712 u51 51),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u100 Z2061 100),(R Z6881 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z488,(R (R Z4961 u27 27) u51 51),Z488,Z488⟩,⟨(R u121 Z1271 121),(R (R (R Z5853 u51 51) u53 53) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2241,Z7367,Z2241,Z2241⟩,Z3471⟩,⟨⟨Z623,Z5278,Z623,Z623⟩,⟨(R Z1605 u127 127),Z6200,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u63 Z2411 63),Z3727⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4685,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z806,(R Z5462 u27 27),Z806,Z806⟩,⟨(R (R Z1895 u39 39) u53 53),(R Z6648 u116 116),(R (R Z1895 u39 39) u53 53),(R (R Z1895 u39 39) u53 53)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5753,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2121 121),Z6909,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z531,Z5022,Z531,Z531⟩,⟨(R (R Z1337 u92 92) u94 94),Z5980,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2271,Z7656,Z2271,Z2271⟩,Z3545⟩,⟨⟨Z654,(R Z5313 u27 27),Z654,Z654⟩,⟨(R u65 Z1689 65),Z6276,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2454,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4747 u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,(R Z5486 u27 27),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),Z6731,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z4890 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1109,(R (R (R Z5779 u51 51) u53 53) u117 117),Z1109,Z1109⟩,⟨Z2175,(R Z7032 u116 116),Z2175,Z2175⟩,Z3352⟩,⟨⟨Z555,Z5198,Z555,Z555⟩,⟨(R u28 Z1410 28),Z6056,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2291,(R Z7849 u116 116),Z2291,Z2291⟩,Z3606⟩,⟨⟨Z693,(R Z5335 u51 51),Z693,Z693⟩,⟨(R u100 Z1741 100),Z6352,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2503,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3876,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z704 u94 94),Z5366,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1750 100),Z6380,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2515 57)⟩,⟨⟨Z268,Z4773,Z268,Z268⟩,⟨(R u84 Z892 84),(R (R Z5494 u27 27) u51 51),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1954,Z6744,Z1954,Z1954⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z436,Z4921,Z436,Z436⟩,⟨(R Z1124 u94 94),(R (R Z5792 u53 53) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z7051 u116 116),Z2186,Z2186⟩,Z3372⟩,⟨⟨(R u28 Z562 28),(R Z5203 u51 51),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,Z6080,Z1461,Z1461⟩,(R (R Z2318 u46 46) u61 61),Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4011,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z742 71),Z5388,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1793 100),Z6480,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2593⟩,⟨⟨(R u7 Z303 7),Z4793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z943 u23 23) u27 27) u51 51),(R Z5561 u51 51),(R (R (R Z943 u23 23) u27 27) u51 51),(R (R (R Z943 u23 23) u27 27) u51 51)⟩,⟨(R u71 Z2012 71),(R Z6791 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z477,Z4944,Z477,Z477⟩,⟨(R u96 (R u84 Z1213 84) 96),(R (R Z5824 u53 53) u117 117),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2225,Z7262,Z2225,Z2225⟩,Z3425⟩,⟨⟨(R Z597 u92 92),(R (R Z5231 u53 53) u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1518 62),Z6152,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u126 Z2384 126),Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4345 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z790 96),(R Z5423 u27 27),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1862 100),Z6592,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z336 7),Z4849,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R Z5721 u53 53) u117 117),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R Z2080 u120 120),Z6888,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3200 126)⟩,⟨⟨Z493,(R Z4974 u51 51),Z493,Z493⟩,⟨(R u121 Z1280 121),Z5886,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2248,(R Z7484 u116 116),Z2248,Z2248⟩,Z3501⟩,⟨⟨Z632,(R (R Z5288 u53 53) u117 117),Z632,Z632⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z6220,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2431,Z3739⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4715 u53 53) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z828 1),(R (R (R Z5469 u27 27) u53 53) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,Z6680,Z1908,Z1908⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4872 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1077,Z5759,Z1077,Z1077⟩,⟨Z2131,Z6942,Z2131,Z2131⟩,Z3319⟩,⟨⟨Z543,Z5036,Z543,Z543⟩,⟨Z1381,Z6012,Z1381,Z1381⟩,⟨(R u100 Z2276 100),Z7701,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3564⟩,⟨⟨Z666,(R Z5320 u27 27),Z666,Z666⟩,⟨(R u65 Z1700 65),Z6300,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2480 u46 46) u64 64),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z713 7),Z5373,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1754 100),Z6416,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2542 121)⟩,⟨⟨Z287,Z4777,Z287,Z287⟩,⟨(R u84 Z901 84),(R (R Z5501 u27 27) u51 51),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1962,Z6751,Z1962,Z1962⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z452,Z4928,Z452,Z452⟩,⟨(R u71 Z1158 71),(R (R Z5798 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2194,(R Z7105 u116 116),Z2194,Z2194⟩,Z3378⟩,⟨⟨(R u28 Z566 28),(R Z5212 u27 27),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1471 u61 61),Z6108,(R Z1471 u61 61),(R Z1471 u61 61)⟩,Z2332,Z3645⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4030 u51 51),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z749 71),Z5395,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1799 100),Z6504,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u71 Z320 71),(R Z4802 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z950 84),(R (R Z5573 u53 53) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,(R u28 Z3081 28)⟩,⟨⟨Z481,(R (R Z4948 u53 53) u117 117),Z481,Z481⟩,⟨Z1235,(R (R Z5833 u53 53) u117 117),Z1235,Z1235⟩,⟨Z2233,Z7284,Z2233,Z2233⟩,Z3445⟩,⟨⟨Z605,Z5268,Z605,Z605⟩,⟨(R u63 Z1569 63),(R Z6162 u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u126 Z2391 126),Z3710⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4406 u53 53) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z798 96),(R Z5429 u27 27),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6616,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u56 (R u55 Z2884 55) 56)⟩,⟨⟨(R u7 Z340 7),(R Z4854 u51 51),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1046 u23 23) u53 53),(R (R Z5734 u53 53) u117 117),(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z518 u27 27),(R (R Z5008 u53 53) u117 117),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u28 Z1291 28),Z5942,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2255,Z7541,Z2255,Z2255⟩,Z3517⟩,⟨⟨(R Z646 u69 69),Z5296,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6244,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,Z2440,Z3760⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4737,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z845 65),(R Z5475 u27 27),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6696 u116 116),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4879 u53 53) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1088,Z5768,Z1088,Z1088⟩,⟨(R Z2157 u46 46),(R Z6969 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3324⟩,⟨⟨Z547,Z5045,Z547,Z547⟩,⟨Z1387,Z6030,Z1387,Z1387⟩,⟨Z2281,(R Z7730 u116 116),Z2281,Z2281⟩,Z3582⟩,⟨⟨(R Z678 u46 46),(R Z5325 u27 27),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1706,Z6320,Z1706,Z1706⟩,Z2489,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z720 7),(R Z5377 u51 51),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,Z6436,Z1758,Z1758⟩,Z2560⟩,⟨⟨Z291,Z4782,Z291,Z291⟩,⟨(R u84 Z905 84),Z5542,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1971,Z6761,Z1971,Z1971⟩,Z3018⟩,⟨⟨Z461,(R Z4932 u51 51),Z461,Z461⟩,⟨(R u71 Z1169 71),Z5805,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2210,(R Z7168 u116 116),Z2210,Z2210⟩,Z3386⟩,⟨⟨Z577,(R Z5216 u27 27),Z577,Z577⟩,⟨Z1487,Z6124,Z1487,Z1487⟩,Z2342,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4238 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z765,(R Z5403 u51 51),Z765,Z765⟩,⟨(R u100 Z1846 100),Z6520,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2659⟩,⟨⟨(R u71 Z328 71),(R Z4807 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R (R Z5582 u53 53) u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z2052 u36 36) u39 39),Z6870,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z485,(R Z4957 u27 27),Z485,Z485⟩,⟨(R u121 Z1265 121),(R (R (R Z5843 u51 51) u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2238,Z7303,Z2238,Z2238⟩,Z3458⟩,⟨⟨Z618,(R (R Z5273 u53 53) u117 117),Z618,Z618⟩,⟨(R u96 Z1582 96),Z6184,(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2402,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4633 u53 53) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,(R Z5458 u27 27),Z802,Z802⟩,⟨Z1876,Z6636,Z1876,Z1876⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1054,(R (R (R Z5743 u51 51) u53 53) u117 117),Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z6897,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 (R u55 Z3229 55) 63)⟩,⟨⟨Z525,(R Z5016 u51 51),Z525,Z525⟩,⟨Z1313,Z5968,Z1313,Z1313⟩,⟨(R Z2268 u36 36),Z7627,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3527⟩,⟨⟨(R Z651 u69 69),(R (R (R Z5303 u51 51) u53 53) u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u1 Z1672 1),Z6264,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2451 u127 127),Z3776⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4744,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z853 65),(R Z5481 u27 27),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6725,Z1928,Z1928⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4885 u53 53) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1103,(R Z5774 u51 51),Z1103,Z1103⟩,⟨Z2164,Z7005,Z2164,Z2164⟩,Z3335⟩,⟨⟨(R u28 Z552 28),(R Z5193 u27 27),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1391 u92 92),Z6044,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u100 Z2285 100),(R Z7828 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3589⟩,⟨⟨Z685,Z5332,Z685,Z685⟩,⟨(R Z1734 u36 36),Z6336,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2500,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3989 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z733 71),Z5383,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),Z6460,(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,(R Z2581 u54 54)⟩,⟨⟨(R Z295 u69 69),Z4789,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z915,Z5552,Z915,Z915⟩,⟨Z1975,Z6775,Z1975,Z1975⟩,(R u121 Z3046 121)⟩,⟨⟨Z470,Z4938,Z470,Z470⟩,⟨(R u56 Z1198 56),(R Z5818 u51 51),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2220,Z7198,Z2220,Z2220⟩,Z3413⟩,⟨⟨(R Z593 u92 92),Z5226,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1498 u94 94),Z6140,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2347,Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4294 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z780,(R (R Z5413 u53 53) u117 117),Z780,Z780⟩,⟨(R u100 Z1853 100),Z6576,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z332 71),Z4820,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5713 u53 53) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u100 Z2067 100),Z6884,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z489,(R (R (R Z4962 u27 27) u53 53) u117 117),Z489,Z489⟩,⟨(R u121 Z1274 121),(R Z5855 u51 51),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,Z7389,Z2242,Z2242⟩,Z3472⟩,⟨⟨Z625,(R Z5280 u51 51),Z625,Z625⟩,⟨(R u96 Z1640 96),Z6204,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u63 Z2413 63),Z3732⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4687,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z811,(R Z5464 u27 27),Z811,Z811⟩,⟨(R (R Z1897 u39 39) u53 53),Z6656,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z364 71),Z4868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5754,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 Z2123 121),Z6911,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z535,Z5023,Z535,Z535⟩,⟨(R Z1339 u94 94),Z5984,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2272,Z7664,Z2272,Z2272⟩,Z3546⟩,⟨⟨Z655,(R Z5316 u27 27),Z655,Z655⟩,⟨(R u65 Z1692 65),Z6280,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2463,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4749,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,(R Z5488 u27 27),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),Z6732,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z427 65),Z4892,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1114,(R Z5781 u51 51),Z1114,Z1114⟩,⟨Z2177,(R Z7034 u116 116),Z2177,Z2177⟩,Z3353⟩,⟨⟨(R u28 Z556 28),Z5199,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),Z6060,(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,Z2295,Z3609⟩,⟨⟨(R Z699 u94 94),(R (R Z5336 u53 53) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1743,Z6356,Z1743,Z1743⟩,Z2504,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35285 ok35285)
